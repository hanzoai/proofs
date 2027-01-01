//! Fast reproducible microbenchmark test (`cargo test --release -- --nocapture`).

use std::hint::black_box;
use std::time::Instant;

use hanzo_witness_abi::{
    compose_witnesses, verify_translation, verify_witness, ArtifactId, AssumptionId, Axiom,
    AxiomPolicy, AxiomProfile, ClaimId, CommitId, ComposerIdentity, DegeneracyGate, Digest,
    FoundationId, InstitutionTranslation, SemanticsId, Signature, VerifierId, Witness, WitnessId,
    WitnessRegistry,
};

const KEY_ID: &str = "bench-key-p0";
const SECRET: &[u8] = b"hanzo-witness-abi-bench-secret-key-v1";
const COMMIT: &str = "d2c1310d00000000000000000000000000000001";

fn make_signed(
    claim: &str,
    foundation: FoundationId,
    assumptions: &[&str],
    cert: &str,
    deps: &[&str],
    digest: Digest,
) -> Witness {
    let mut w = Witness {
        claim: ClaimId(claim.into()),
        foundation,
        assumptions: assumptions
            .iter()
            .map(|a| AssumptionId((*a).into()))
            .collect(),
        certificate: ArtifactId(cert.into()),
        dependencies: deps.iter().map(|d| WitnessId((*d).into())).collect(),
        verifier: VerifierId(format!("{}@pinned", foundation.as_str())),
        semantics: SemanticsId("hip-1519-v1".into()),
        source_commit: CommitId(COMMIT.into()),
        artifact_digest: digest,
        signature: Signature::new(Signature::ALGO_HMAC_SHA256, KEY_ID, Vec::new()),
    };
    w.sign_hmac(KEY_ID, SECRET);
    w
}

fn measure<F: FnMut()>(label: &str, iters: u64, mut f: F) -> f64 {
    for _ in 0..(iters / 10).max(5) {
        f();
    }
    let start = Instant::now();
    for _ in 0..iters {
        f();
    }
    let ns_per_op = (start.elapsed().as_nanos() as f64) / (iters as f64);
    println!(
        "[bench] {:<42} {:>7} iters | {:>9.1} ns/op | {:>10.0} ops/s",
        label,
        iters,
        ns_per_op,
        1e9_f64 / ns_per_op
    );
    ns_per_op
}

#[test]
fn microbenchmark_witness_abi_operations() {
    let mut reg = WitnessRegistry::new();
    reg.register_hmac_key(KEY_ID, SECRET.to_vec());

    let prop = Digest::of_bytes(b"AWAY-001:certified-lineage-safety");
    let d_lean = reg.register_artifact(ArtifactId("a:lean".into()), vec![0x42u8; 4096]);
    let d_tr_f = reg.register_artifact(ArtifactId("a:tr_f".into()), vec![0x55u8; 1024]);
    let d_z3 = reg.register_artifact(ArtifactId("a:z3".into()), vec![0x77u8; 4096]);
    let d_tr_g = reg.register_artifact(ArtifactId("a:tr_g".into()), vec![0x99u8; 1024]);
    let d_cvc5 = reg.register_artifact(ArtifactId("a:cvc5".into()), vec![0xaau8; 4096]);

    let w_lean = make_signed("c:lean", FoundationId::Lean4, &["assump:k0"], "a:lean", &[], d_lean);
    let id_lean = WitnessId("w:lean".into());
    let w_tr_f = make_signed(
        "c:tr_f",
        FoundationId::Lean4,
        &["assump:enc"],
        "a:tr_f",
        &["w:lean"],
        d_tr_f,
    );
    let id_tr_f = WitnessId("w:tr_f".into());
    let w_z3 = make_signed(
        "c:z3",
        FoundationId::Z3,
        &["assump:k0", "assump:enc"],
        "a:z3",
        &["w:tr_f"],
        d_z3,
    );
    let id_z3 = WitnessId("w:z3".into());
    let w_tr_g = make_signed(
        "c:tr_g",
        FoundationId::Z3,
        &["assump:alethe"],
        "a:tr_g",
        &["w:z3"],
        d_tr_g,
    );
    let id_tr_g = WitnessId("w:tr_g".into());
    let w_cvc5 = make_signed(
        "c:cvc5",
        FoundationId::Cvc5,
        &["assump:k0", "assump:enc", "assump:alethe"],
        "a:cvc5",
        &["w:tr_g"],
        d_cvc5,
    );
    let id_cvc5 = WitnessId("w:cvc5".into());

    let lean_ax = AxiomProfile::from_axioms([Axiom::PropExt, Axiom::QuotSound]);
    let z3_ax = FoundationId::Z3.default_axiom_profile();
    let cvc5_ax = FoundationId::Cvc5.default_axiom_profile();

    reg.register_witness(id_lean.clone(), w_lean, lean_ax.clone(), prop);
    reg.register_witness(id_tr_f.clone(), w_tr_f, lean_ax.clone(), prop);
    reg.register_witness(id_z3.clone(), w_z3, z3_ax.clone(), prop);
    reg.register_witness(id_tr_g.clone(), w_tr_g, z3_ax.clone(), prop);
    reg.register_witness(id_cvc5.clone(), w_cvc5, cvc5_ax.clone(), prop);

    let f = InstitutionTranslation {
        source_foundation: FoundationId::Lean4,
        target_foundation: FoundationId::Z3,
        source_claim: ClaimId("c:lean".into()),
        target_claim: ClaimId("c:z3".into()),
        proposition_hash: prop,
        source_witness: id_lean.clone(),
        target_witness: id_z3.clone(),
        translation_witness: id_tr_f,
        preserved_assumptions: vec![AssumptionId("assump:k0".into())],
        effective_axioms: lean_ax.union(&z3_ax),
        translation_map_digest: d_tr_f,
    };
    let g = InstitutionTranslation {
        source_foundation: FoundationId::Z3,
        target_foundation: FoundationId::Cvc5,
        source_claim: ClaimId("c:z3".into()),
        target_claim: ClaimId("c:cvc5".into()),
        proposition_hash: prop,
        source_witness: id_z3,
        target_witness: id_cvc5,
        translation_witness: id_tr_g,
        preserved_assumptions: vec![
            AssumptionId("assump:k0".into()),
            AssumptionId("assump:enc".into()),
        ],
        effective_axioms: z3_ax.union(&cvc5_ax),
        translation_map_digest: d_tr_g,
    };
    let policy = AxiomPolicy::allowing([
        Axiom::PropExt,
        Axiom::QuotSound,
        Axiom::ClassicalLogic,
        Axiom::BoundedSmtDecision,
        Axiom::AletheProofCertificate,
    ]);
    let composer = ComposerIdentity {
        verifier: VerifierId("composer@0.1".into()),
        commit: CommitId(COMMIT.into()),
        key_id: KEY_ID,
        secret: SECRET,
    };
    let gate = DegeneracyGate {
        min_norm_sq: 100,
        max_quant_error_micro: 500,
        min_scale_micro: 100,
    };

    let t1 = measure("1. Witness create + HMAC-SHA256 sign", 5_000, || {
        black_box(make_signed("c:lean", FoundationId::Lean4, &["assump:k0"], "a:lean", &[], d_lean));
    });
    let t2 = measure("2. verify_witness (4KiB SHA-256 + sig)", 2_000, || {
        black_box(verify_witness(&reg, &id_lean, &policy).unwrap());
    });
    let t3 = measure("3. verify_translation (Lean4 -> Z3)", 1_000, || {
        black_box(verify_translation(&reg, &f, &policy).unwrap());
    });
    let t4 = measure("4. compose_witnesses (w_g * w_f)", 500, || {
        black_box(compose_witnesses(&reg, &f, &g, &policy, &composer).unwrap());
    });
    let t5 = measure("5. DegeneracyGate PTQ1_0 quantize + admit", 200_000, || {
        let (t, err) = DegeneracyGate::quantize_ptq1_0(black_box(780), black_box(1_000)).unwrap();
        gate.admit(black_box(1_000), black_box(1_000), err).unwrap();
        black_box((t, err));
    });

    assert!(t1 > 0.0 && t2 > 0.0 && t3 > 0.0 && t4 > 0.0 && t5 > 0.0);
}
