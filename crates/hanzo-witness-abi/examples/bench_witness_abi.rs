//! Reproducible pure-Rust microbenchmark for `hanzo-witness-abi` (HIP-1519).
//!
//! Run with:
//!   cargo run --release --manifest-path crates/hanzo-witness-abi/Cargo.toml --example bench_witness_abi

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

fn bench<F: FnMut()>(name: &str, iters: u64, mut f: F) {
    // Warmup
    for _ in 0..(iters / 10).max(10) {
        f();
    }
    let start = Instant::now();
    for _ in 0..iters {
        f();
    }
    let elapsed = start.elapsed();
    let ns_per_op = (elapsed.as_nanos() as f64) / (iters as f64);
    let ops_per_sec = 1e9_f64 / ns_per_op;
    println!(
        "{:<42} {:>8} iters | {:>10.1} ns/op | {:>11.0} ops/s",
        name, iters, ns_per_op, ops_per_sec
    );
}

struct BenchWitness<'a> {
    claim: &'a str,
    foundation: FoundationId,
    assumptions: &'a [&'a str],
    cert: &'a str,
    deps: &'a [&'a str],
    verifier: &'a str,
    semantics: &'a str,
    digest: Digest,
}

fn signed_witness(spec: &BenchWitness<'_>) -> Witness {
    let mut w = Witness {
        claim: ClaimId(spec.claim.into()),
        foundation: spec.foundation,
        assumptions: spec
            .assumptions
            .iter()
            .map(|a| AssumptionId((*a).into()))
            .collect(),
        certificate: ArtifactId(spec.cert.into()),
        dependencies: spec.deps.iter().map(|d| WitnessId((*d).into())).collect(),
        verifier: VerifierId(spec.verifier.into()),
        semantics: SemanticsId(spec.semantics.into()),
        source_commit: CommitId(COMMIT.into()),
        artifact_digest: spec.digest,
        signature: Signature::new(Signature::ALGO_HMAC_SHA256, KEY_ID, Vec::new()),
    };
    w.sign_hmac(KEY_ID, SECRET);
    w
}

fn main() {
    let mut reg = WitnessRegistry::new();
    reg.register_hmac_key(KEY_ID, SECRET.to_vec());

    let prop = Digest::of_bytes(b"AWAY-001:certified-lineage-safety");
    let d_lean = reg.register_artifact(ArtifactId("a:lean".into()), vec![0x42u8; 4096]);
    let d_tr_f = reg.register_artifact(ArtifactId("a:tr_f".into()), vec![0x55u8; 1024]);
    let d_z3 = reg.register_artifact(ArtifactId("a:z3".into()), vec![0x77u8; 4096]);
    let d_tr_g = reg.register_artifact(ArtifactId("a:tr_g".into()), vec![0x99u8; 1024]);
    let d_cvc5 = reg.register_artifact(ArtifactId("a:cvc5".into()), vec![0xaau8; 4096]);

    let lean_spec = BenchWitness {
        claim: "c:lean",
        foundation: FoundationId::Lean4,
        assumptions: &["assump:k0_root"],
        cert: "a:lean",
        deps: &[],
        verifier: "lean4@4.14.0",
        semantics: "lean4:propext",
        digest: d_lean,
    };
    let w_lean = signed_witness(&lean_spec);
    let id_lean = WitnessId("w:lean".into());

    let w_tr_f = signed_witness(&BenchWitness {
        claim: "c:tr_f",
        foundation: FoundationId::Lean4,
        assumptions: &["assump:finite_enc"],
        cert: "a:tr_f",
        deps: &["w:lean"],
        verifier: "translator@0.1",
        semantics: "inst:lean4->z3",
        digest: d_tr_f,
    });
    let id_tr_f = WitnessId("w:tr_f".into());

    let w_z3 = signed_witness(&BenchWitness {
        claim: "c:z3",
        foundation: FoundationId::Z3,
        assumptions: &["assump:k0_root", "assump:finite_enc"],
        cert: "a:z3",
        deps: &["w:tr_f"],
        verifier: "z3@5.5.0",
        semantics: "smt:all",
        digest: d_z3,
    });
    let id_z3 = WitnessId("w:z3".into());

    let w_tr_g = signed_witness(&BenchWitness {
        claim: "c:tr_g",
        foundation: FoundationId::Z3,
        assumptions: &["assump:alethe"],
        cert: "a:tr_g",
        deps: &["w:z3"],
        verifier: "translator@0.1",
        semantics: "inst:z3->cvc5",
        digest: d_tr_g,
    });
    let id_tr_g = WitnessId("w:tr_g".into());

    let w_cvc5 = signed_witness(&BenchWitness {
        claim: "c:cvc5",
        foundation: FoundationId::Cvc5,
        assumptions: &["assump:k0_root", "assump:finite_enc", "assump:alethe"],
        cert: "a:cvc5",
        deps: &["w:tr_g"],
        verifier: "cvc5@1.2.1",
        semantics: "smt:alethe",
        digest: d_cvc5,
    });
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
        preserved_assumptions: vec![AssumptionId("assump:k0_root".into())],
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
            AssumptionId("assump:k0_root".into()),
            AssumptionId("assump:finite_enc".into()),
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

    let gate = DegeneracyGate {
        min_norm_sq: 100,
        max_quant_error_micro: 500,
        min_scale_micro: 100,
    };

    println!("=== hanzo-witness-abi Pure-Rust Release Benchmark (4 KiB artifacts) ===");
    bench("1. Witness create + HMAC-SHA256 sign", 50_000, || {
        let w = signed_witness(&lean_spec);
        black_box(w);
    });

    bench("2. verify_witness (SHA-256 + sig + DAG)", 20_000, || {
        let ok = verify_witness(&reg, &id_lean, &policy).unwrap();
        black_box(ok);
    });

    bench("3. verify_translation (Lean4 -> Z3)", 10_000, || {
        let ok = verify_translation(&reg, &f, &policy).unwrap();
        black_box(ok);
    });

    let composer = ComposerIdentity {
        verifier: VerifierId("composer@0.1".into()),
        commit: CommitId(COMMIT.into()),
        key_id: KEY_ID,
        secret: SECRET,
    };

    bench("4. compose_witnesses (w_g * w_f)", 5_000, || {
        let comp = compose_witnesses(&reg, &f, &g, &policy, &composer).unwrap();
        black_box(comp);
    });

    bench("5. DegeneracyGate PTQ1_0 quantize + admit", 2_000_000, || {
        let (t, err) = DegeneracyGate::quantize_ptq1_0(black_box(780), black_box(1_000)).unwrap();
        gate.admit(black_box(1_000), black_box(1_000), err).unwrap();
        black_box((t, err));
    });
}
