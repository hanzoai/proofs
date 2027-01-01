//! Extensive non-vacuity and negative-control test suite for `hanzo-witness-abi`.
//!
//! Confirms both:
//! - Valid witness registrations, Goguen-Burstall institution translations, and
//!   checked witness compositions `(g, w_g) o (f, w_f) = (g o f, w_g * w_f)` succeed;
//! - Every tampered, axiom-escalating, axiom-conflicting, assumption-dropping,
//!   claim-drifting, or missing-dependency certificate is deterministically REJECTED.

use hanzo_witness_abi::{
    compose_witnesses, verify_translation, verify_witness, ArtifactId, AssumptionId, Axiom,
    AxiomPolicy, AxiomProfile, ClaimId, CommitId, ComposerIdentity, DegeneracyGate, Digest,
    FoundationId, InstitutionTranslation, PriorityTier, SemanticsId, Signature, VerifierId,
    Witness, WitnessError, WitnessId, WitnessRegistry,
};

const TEST_KEY_ID: &str = "verifier-key-p0";
const TEST_SECRET: &[u8] = b"hanzo-clean-room-ci-signing-key-v1";
const TEST_COMMIT: &str = "d2c1310d00000000000000000000000000000001";

struct Fixture {
    registry: WitnessRegistry,
    policy: AxiomPolicy,
    prop_hash: Digest,
    f_lean_to_z3: InstitutionTranslation,
    g_z3_to_cvc5: InstitutionTranslation,
}

struct WitnessInput<'a> {
    claim: &'a str,
    foundation: FoundationId,
    assumptions: &'a [&'a str],
    cert_id: &'a str,
    deps: &'a [&'a str],
    verifier: &'a str,
    semantics: &'a str,
    digest: Digest,
}

fn make_signed_witness(input: WitnessInput<'_>) -> Witness {
    let mut w = Witness {
        claim: ClaimId(input.claim.into()),
        foundation: input.foundation,
        assumptions: input
            .assumptions
            .iter()
            .map(|s| AssumptionId((*s).into()))
            .collect(),
        certificate: ArtifactId(input.cert_id.into()),
        dependencies: input.deps.iter().map(|s| WitnessId((*s).into())).collect(),
        verifier: VerifierId(input.verifier.into()),
        semantics: SemanticsId(input.semantics.into()),
        source_commit: CommitId(TEST_COMMIT.into()),
        artifact_digest: input.digest,
        signature: Signature::new(Signature::ALGO_HMAC_SHA256, TEST_KEY_ID, Vec::new()),
    };
    w.sign_hmac(TEST_KEY_ID, TEST_SECRET);
    w
}

/// Builds a valid 3-stage pipeline:
/// `Lean4 (w_lean)` --[f, w_tr_f]--> `Z3 (w_z3)` --[g, w_tr_g]--> `Cvc5 (w_cvc5)`.
fn build_valid_fixture() -> Fixture {
    let mut registry = WitnessRegistry::new();
    registry.register_hmac_key(TEST_KEY_ID, TEST_SECRET.to_vec());

    let prop_hash = Digest::of_bytes(b"AWAY-001:certified-lineage-safety-preservation");

    let d_lean = registry.register_artifact(
        ArtifactId("art:lean:certified_evolution".into()),
        b"lean4-olean-verified-bytes".to_vec(),
    );
    let d_tr_f = registry.register_artifact(
        ArtifactId("art:map:lean-to-z3".into()),
        b"institution-comorphism:lean4->z3:v1".to_vec(),
    );
    let d_z3 = registry.register_artifact(
        ArtifactId("art:z3:certified_evolution".into()),
        b"z3-5.5.0-unsat-transcript".to_vec(),
    );
    let d_tr_g = registry.register_artifact(
        ArtifactId("art:map:z3-to-cvc5".into()),
        b"institution-comorphism:z3->cvc5:alethe-v1".to_vec(),
    );
    let d_cvc5 = registry.register_artifact(
        ArtifactId("art:cvc5:alethe-proof".into()),
        b"(assume h1 ...)(step t1 ... :rule resolution)".to_vec(),
    );

    let w_lean = make_signed_witness(WitnessInput {
        claim: "claim:lean:lineage_preserves",
        foundation: FoundationId::Lean4,
        assumptions: &["assump:k0_root_pinned", "assump:finite_lineage"],
        cert_id: "art:lean:certified_evolution",
        deps: &[],
        verifier: "lean4@4.14.0",
        semantics: "lean4:propext-quot",
        digest: d_lean,
    });
    let id_lean = WitnessId("wit:lean:001".into());

    let w_tr_f = make_signed_witness(WitnessInput {
        claim: "claim:tr:lean_to_z3",
        foundation: FoundationId::Lean4,
        assumptions: &["assump:finite_domain_encoding"],
        cert_id: "art:map:lean-to-z3",
        deps: &["wit:lean:001"],
        verifier: "hanzo-translator@0.1.0",
        semantics: "institution:lean4->z3",
        digest: d_tr_f,
    });
    let id_tr_f = WitnessId("wit:tr:lean_to_z3".into());

    let w_z3 = make_signed_witness(WitnessInput {
        claim: "claim:z3:lineage_preserves",
        foundation: FoundationId::Z3,
        assumptions: &[
            "assump:k0_root_pinned",
            "assump:finite_lineage",
            "assump:finite_domain_encoding",
        ],
        cert_id: "art:z3:certified_evolution",
        deps: &["wit:tr:lean_to_z3"],
        verifier: "z3@5.5.0",
        semantics: "smtlib2:all",
        digest: d_z3,
    });
    let id_z3 = WitnessId("wit:z3:001".into());

    let w_tr_g = make_signed_witness(WitnessInput {
        claim: "claim:tr:z3_to_cvc5",
        foundation: FoundationId::Z3,
        assumptions: &["assump:alethe_checker_pinned"],
        cert_id: "art:map:z3-to-cvc5",
        deps: &["wit:z3:001"],
        verifier: "hanzo-translator@0.1.0",
        semantics: "institution:z3->cvc5",
        digest: d_tr_g,
    });
    let id_tr_g = WitnessId("wit:tr:z3_to_cvc5".into());

    let w_cvc5 = make_signed_witness(WitnessInput {
        claim: "claim:cvc5:lineage_preserves",
        foundation: FoundationId::Cvc5,
        assumptions: &[
            "assump:k0_root_pinned",
            "assump:finite_lineage",
            "assump:finite_domain_encoding",
            "assump:alethe_checker_pinned",
        ],
        cert_id: "art:cvc5:alethe-proof",
        deps: &["wit:tr:z3_to_cvc5"],
        verifier: "cvc5@1.2.1",
        semantics: "smtlib2:alethe",
        digest: d_cvc5,
    });
    let id_cvc5 = WitnessId("wit:cvc5:001".into());

    let lean_ax = AxiomProfile::from_axioms([Axiom::PropExt, Axiom::QuotSound]);
    let z3_ax = FoundationId::Z3.default_axiom_profile();
    let cvc5_ax = FoundationId::Cvc5.default_axiom_profile();

    registry.register_witness(id_lean.clone(), w_lean, lean_ax.clone(), prop_hash);
    registry.register_witness(id_tr_f.clone(), w_tr_f, lean_ax.clone(), prop_hash);
    registry.register_witness(id_z3.clone(), w_z3, z3_ax.clone(), prop_hash);
    registry.register_witness(id_tr_g.clone(), w_tr_g, z3_ax.clone(), prop_hash);
    registry.register_witness(id_cvc5.clone(), w_cvc5, cvc5_ax.clone(), prop_hash);

    let f_lean_to_z3 = InstitutionTranslation {
        source_foundation: FoundationId::Lean4,
        target_foundation: FoundationId::Z3,
        source_claim: ClaimId("claim:lean:lineage_preserves".into()),
        target_claim: ClaimId("claim:z3:lineage_preserves".into()),
        proposition_hash: prop_hash,
        source_witness: id_lean,
        target_witness: id_z3.clone(),
        translation_witness: id_tr_f,
        preserved_assumptions: vec![
            AssumptionId("assump:k0_root_pinned".into()),
            AssumptionId("assump:finite_lineage".into()),
        ],
        effective_axioms: lean_ax.union(&z3_ax),
        translation_map_digest: d_tr_f,
    };

    let g_z3_to_cvc5 = InstitutionTranslation {
        source_foundation: FoundationId::Z3,
        target_foundation: FoundationId::Cvc5,
        source_claim: ClaimId("claim:z3:lineage_preserves".into()),
        target_claim: ClaimId("claim:cvc5:lineage_preserves".into()),
        proposition_hash: prop_hash,
        source_witness: id_z3,
        target_witness: id_cvc5,
        translation_witness: id_tr_g,
        preserved_assumptions: vec![
            AssumptionId("assump:k0_root_pinned".into()),
            AssumptionId("assump:finite_lineage".into()),
            AssumptionId("assump:finite_domain_encoding".into()),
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

    Fixture {
        registry,
        policy,
        prop_hash,
        f_lean_to_z3,
        g_z3_to_cvc5,
    }
}

#[test]
fn all_16_foundations_have_tiers_institutions_and_nonempty_axioms() {
    assert_eq!(FoundationId::ALL.len(), 16);

    let p0: Vec<_> = FoundationId::ALL
        .iter()
        .copied()
        .filter(|f| f.tier() == PriorityTier::P0)
        .collect();
    let p1: Vec<_> = FoundationId::ALL
        .iter()
        .copied()
        .filter(|f| f.tier() == PriorityTier::P1)
        .collect();
    let p2: Vec<_> = FoundationId::ALL
        .iter()
        .copied()
        .filter(|f| f.tier() == PriorityTier::P2)
        .collect();
    let research: Vec<_> = FoundationId::ALL
        .iter()
        .copied()
        .filter(|f| f.tier() == PriorityTier::Research)
        .collect();

    assert_eq!(
        p0,
        vec![
            FoundationId::Lean4,
            FoundationId::CubicalAgda,
            FoundationId::Z3,
            FoundationId::Cvc5,
            FoundationId::Kani,
            FoundationId::Verus,
        ]
    );
    assert_eq!(
        p1,
        vec![
            FoundationId::Rocq,
            FoundationId::IsabelleHOL,
            FoundationId::TlaPlus,
            FoundationId::Apalache,
            FoundationId::FStar,
            FoundationId::GappaFlocq,
        ]
    );
    assert_eq!(p2, vec![FoundationId::Dafny, FoundationId::Metamath]);
    assert_eq!(
        research,
        vec![FoundationId::DeduktiLambdapi, FoundationId::Maude]
    );

    for f in FoundationId::ALL {
        let inst = f.institution();
        assert_eq!(inst.foundation, f);
        assert!(!inst.sign_domain.is_empty());
        assert!(!inst.sen_grammar.is_empty());
        assert!(!inst.mod_class.is_empty());
        assert!(!inst.satisfaction_relation.is_empty());
        assert!(!inst.default_axioms.is_empty());
        assert!(inst.default_axioms.find_conflict().is_none());
    }
}

#[test]
fn non_vacuous_valid_translation_and_checked_composition_succeed() {
    let mut fx = build_valid_fixture();

    let f_axioms = verify_translation(&fx.registry, &fx.f_lean_to_z3, &fx.policy)
        .expect("valid Lean4 -> Z3 translation must pass");
    assert!(f_axioms.contains(Axiom::PropExt));
    assert!(f_axioms.contains(Axiom::BoundedSmtDecision));

    let g_axioms = verify_translation(&fx.registry, &fx.g_z3_to_cvc5, &fx.policy)
        .expect("valid Z3 -> cvc5 translation must pass");
    assert!(g_axioms.contains(Axiom::AletheProofCertificate));

    let composer = ComposerIdentity {
        verifier: VerifierId("hanzo-composer@0.1.0".into()),
        commit: CommitId(TEST_COMMIT.into()),
        key_id: TEST_KEY_ID,
        secret: TEST_SECRET,
    };
    let composed = compose_witnesses(
        &fx.registry,
        &fx.f_lean_to_z3,
        &fx.g_z3_to_cvc5,
        &fx.policy,
        &composer,
    )
    .expect("checked composition (g, w_g) o (f, w_f) must succeed");

    assert_eq!(composed.translation.source_foundation, FoundationId::Lean4);
    assert_eq!(composed.translation.target_foundation, FoundationId::Cvc5);
    assert_eq!(composed.translation.proposition_hash, fx.prop_hash);
    assert_eq!(composed.translation.preserved_assumptions.len(), 4);
    assert_eq!(
        composed.composed_witness.dependencies,
        vec![
            fx.f_lean_to_z3.source_witness.clone(),
            fx.f_lean_to_z3.translation_witness.clone(),
            fx.g_z3_to_cvc5.translation_witness.clone(),
        ]
    );

    // Register composed witness & artifact and re-verify the composed translation itself!
    fx.registry.register_artifact(
        composed.composed_witness.certificate.clone(),
        composed.composed_artifact_bytes.clone(),
    );
    fx.registry.register_witness(
        composed.composed_witness_id.clone(),
        composed.composed_witness.clone(),
        composed.combined_axioms.clone(),
        fx.prop_hash,
    );

    let rechecked = verify_translation(&fx.registry, &composed.translation, &fx.policy)
        .expect("composed translation must re-verify end-to-end");
    assert!(rechecked.contains(Axiom::PropExt));
    assert!(rechecked.contains(Axiom::BoundedSmtDecision));
    assert!(rechecked.contains(Axiom::AletheProofCertificate));
}

#[test]
fn neg_ctrl_silent_axiom_escalation_classical_choice_into_constructive_rejected() {
    let fx = build_valid_fixture();
    let strict_policy = AxiomPolicy::strict_constructive();

    // Even when a translation introduces ClassicalChoice or Univalence into a strict constructive
    // policy, verify_translation MUST fail closed with AxiomEscalation.
    let mut escalating = fx.f_lean_to_z3.clone();
    escalating.effective_axioms.insert(Axiom::ClassicalChoice);

    let err = verify_translation(&fx.registry, &escalating, &strict_policy)
        .expect_err("silent ClassicalChoice escalation must be rejected");
    assert!(matches!(err, WitnessError::AxiomEscalation { .. }));

    // Also test under the fixture's own policy when ClassicalChoice is slipped in:
    let err2 = verify_translation(&fx.registry, &escalating, &fx.policy)
        .expect_err("unpermitted ClassicalChoice must fail closed");
    assert!(matches!(
        err2,
        WitnessError::AxiomEscalation { disallowed } if disallowed.contains(&Axiom::ClassicalChoice)
    ));

    // Slipping Univalence into the same policy must also fail closed:
    let mut univalent = fx.f_lean_to_z3.clone();
    univalent.effective_axioms.insert(Axiom::Univalence);
    let err3 = verify_translation(&fx.registry, &univalent, &fx.policy)
        .expect_err("unpermitted Univalence must fail closed");
    assert!(matches!(
        err3,
        WitnessError::AxiomEscalation { disallowed } if disallowed.contains(&Axiom::Univalence)
    ));

    // Untrusted external CAS oracle is ALWAYS rejected even if added to allowed_axioms:
    let mut oracle_policy = fx.policy.clone();
    oracle_policy
        .allowed_axioms
        .insert(Axiom::UntrustedExternalOracle);
    let mut oracle_tr = fx.f_lean_to_z3.clone();
    oracle_tr
        .effective_axioms
        .insert(Axiom::UntrustedExternalOracle);
    let err4 = verify_translation(&fx.registry, &oracle_tr, &oracle_policy)
        .expect_err("untrusted external oracle must always be rejected");
    assert!(matches!(err4, WitnessError::AxiomEscalation { .. }));

    // Keep mut binding clean by confirming registry stayed intact
    assert!(fx.registry.get_witness(&fx.f_lean_to_z3.source_witness).is_some());
}

#[test]
fn neg_ctrl_incompatible_univalence_plus_axiom_k_conflict_rejected() {
    let fx = build_valid_fixture();
    let permissive = AxiomPolicy::allowing([
        Axiom::PropExt,
        Axiom::QuotSound,
        Axiom::ClassicalLogic,
        Axiom::BoundedSmtDecision,
        Axiom::Univalence,
        Axiom::AxiomK,
    ]);

    let mut conflicting = fx.f_lean_to_z3.clone();
    conflicting.effective_axioms.insert(Axiom::Univalence);
    conflicting.effective_axioms.insert(Axiom::AxiomK);

    let err = verify_translation(&fx.registry, &conflicting, &permissive)
        .expect_err("Univalence + AxiomK must fail closed with AxiomConflict");
    assert_eq!(
        err,
        WitnessError::AxiomConflict {
            left: Axiom::Univalence,
            right: Axiom::AxiomK
        }
    );
}

#[test]
fn neg_ctrl_dropped_assumption_in_target_or_translation_rejected() {
    let mut fx = build_valid_fixture();

    // Case 1: Translation drops a source assumption from `preserved_assumptions`.
    let mut dropped_in_tr = fx.f_lean_to_z3.clone();
    dropped_in_tr.preserved_assumptions.pop();
    let err1 = verify_translation(&fx.registry, &dropped_in_tr, &fx.policy)
        .expect_err("dropped assumption in preserved_assumptions must fail closed");
    assert!(matches!(
        err1,
        WitnessError::DroppedAssumptions { dropped }
        if dropped == vec![AssumptionId("assump:finite_lineage".into())]
    ));

    // Case 2: Target witness drops a source assumption (re-signed legitimately, still rejected!).
    let tgt_id = fx.f_lean_to_z3.target_witness.clone();
    let tgt_w = fx.registry.get_witness_mut(&tgt_id).unwrap();
    tgt_w
        .assumptions
        .retain(|a| a.0 != "assump:k0_root_pinned");
    tgt_w.sign_hmac(TEST_KEY_ID, TEST_SECRET);

    let err2 = verify_translation(&fx.registry, &fx.f_lean_to_z3, &fx.policy)
        .expect_err("dropped assumption in target witness must fail closed");
    assert!(matches!(
        err2,
        WitnessError::DroppedAssumptions { dropped }
        if dropped.contains(&AssumptionId("assump:k0_root_pinned".into()))
    ));
}

#[test]
fn neg_ctrl_proposition_and_claim_hash_drift_rejected() {
    let fx = build_valid_fixture();

    // Case 1: Proposition hash drift.
    let mut drifted_prop = fx.f_lean_to_z3.clone();
    drifted_prop.proposition_hash = Digest::of_bytes(b"AWAY-999:weakened-claim");
    let err1 = verify_translation(&fx.registry, &drifted_prop, &fx.policy)
        .expect_err("proposition hash drift must fail closed");
    assert!(matches!(err1, WitnessError::PropositionHashDrift { .. }));

    // Case 2: Target claim ID drift.
    let mut drifted_claim = fx.f_lean_to_z3.clone();
    drifted_claim.target_claim = ClaimId("claim:z3:unrelated_trivial_lemma".into());
    let err2 = verify_translation(&fx.registry, &drifted_claim, &fx.policy)
        .expect_err("claim ID drift must fail closed");
    assert!(matches!(err2, WitnessError::ClaimHashDrift { .. }));
}

#[test]
fn neg_ctrl_tampered_artifact_digest_and_invalid_signature_rejected() {
    // Case 1: Tampered artifact payload bytes (digest mismatch).
    let mut fx1 = build_valid_fixture();
    fx1.registry.register_artifact(
        ArtifactId("art:z3:certified_evolution".into()),
        b"TAMPERED-z3-transcript".to_vec(),
    );
    let err1 = verify_translation(&fx1.registry, &fx1.f_lean_to_z3, &fx1.policy)
        .expect_err("tampered artifact digest must fail closed");
    assert!(matches!(err1, WitnessError::ArtifactDigestMismatch { .. }));

    // Case 2: Flipped byte in witness signature.
    let mut fx2 = build_valid_fixture();
    let tr_id = fx2.f_lean_to_z3.translation_witness.clone();
    let tr_w = fx2.registry.get_witness_mut(&tr_id).unwrap();
    tr_w.signature.bytes[0] ^= 0xff;
    let err2 = verify_translation(&fx2.registry, &fx2.f_lean_to_z3, &fx2.policy)
        .expect_err("tampered signature must fail closed");
    assert_eq!(
        err2,
        WitnessError::InvalidSignature {
            witness: tr_id
        }
    );

    // Case 3: Unknown / untrusted signing key ID.
    let mut fx3 = build_valid_fixture();
    let src_id = fx3.f_lean_to_z3.source_witness.clone();
    let src_w = fx3.registry.get_witness_mut(&src_id).unwrap();
    src_w.sign_hmac("rogue-untrusted-key", b"rogue-secret");
    let err3 = verify_translation(&fx3.registry, &fx3.f_lean_to_z3, &fx3.policy)
        .expect_err("unknown verifier key must fail closed");
    assert!(matches!(err3, WitnessError::UnknownVerifierKey { .. }));
}

#[test]
fn neg_ctrl_missing_translation_witness_missing_dep_and_cycle_rejected() {
    let mut fx = build_valid_fixture();

    // Case 1: Missing translation_witness.
    let mut missing_tr = fx.f_lean_to_z3.clone();
    missing_tr.translation_witness = WitnessId("wit:tr:does_not_exist".into());
    let err1 = verify_translation(&fx.registry, &missing_tr, &fx.policy)
        .expect_err("missing translation_witness must fail closed");
    assert_eq!(
        err1,
        WitnessError::MissingWitness(WitnessId("wit:tr:does_not_exist".into()))
    );

    // Case 2: Missing dependency inside a witness.
    let src_id = fx.f_lean_to_z3.source_witness.clone();
    let src_w = fx.registry.get_witness_mut(&src_id).unwrap();
    src_w
        .dependencies
        .push(WitnessId("wit:missing_lemma".into()));
    src_w.sign_hmac(TEST_KEY_ID, TEST_SECRET);
    let err2 = verify_translation(&fx.registry, &fx.f_lean_to_z3, &fx.policy)
        .expect_err("missing dependency witness must fail closed");
    assert!(matches!(err2, WitnessError::MissingDependency { .. }));

    // Case 3: Dependency cycle detected and rejected fail-closed.
    let mut fx_cyc = build_valid_fixture();
    let w_a_id = WitnessId("wit:cycle:a".into());
    let w_b_id = WitnessId("wit:cycle:b".into());
    let d_a = fx_cyc
        .registry
        .register_artifact(ArtifactId("art:cyc:a".into()), b"cyc-a".to_vec());
    let d_b = fx_cyc
        .registry
        .register_artifact(ArtifactId("art:cyc:b".into()), b"cyc-b".to_vec());
    let w_a = make_signed_witness(WitnessInput {
        claim: "c:a",
        foundation: FoundationId::Z3,
        assumptions: &[],
        cert_id: "art:cyc:a",
        deps: &["wit:cycle:b"],
        verifier: "z3@5.5.0",
        semantics: "smt",
        digest: d_a,
    });
    let w_b = make_signed_witness(WitnessInput {
        claim: "c:b",
        foundation: FoundationId::Z3,
        assumptions: &[],
        cert_id: "art:cyc:b",
        deps: &["wit:cycle:a"],
        verifier: "z3@5.5.0",
        semantics: "smt",
        digest: d_b,
    });
    fx_cyc.registry.register_witness(
        w_a_id.clone(),
        w_a,
        FoundationId::Z3.default_axiom_profile(),
        fx_cyc.prop_hash,
    );
    fx_cyc.registry.register_witness(
        w_b_id,
        w_b,
        FoundationId::Z3.default_axiom_profile(),
        fx_cyc.prop_hash,
    );
    let err3 = verify_witness(&fx_cyc.registry, &w_a_id, &fx_cyc.policy)
        .expect_err("cyclic witness dependencies must fail closed");
    assert_eq!(err3, WitnessError::DependencyCycle(w_a_id));
}

#[test]
fn neg_ctrl_composition_domain_codomain_mismatch_rejected() {
    let fx = build_valid_fixture();

    let composer = ComposerIdentity {
        verifier: VerifierId("hanzo-composer@0.1.0".into()),
        commit: CommitId(TEST_COMMIT.into()),
        key_id: TEST_KEY_ID,
        secret: TEST_SECRET,
    };

    // Foundation mismatch: f ends in Z3, g altered to start in Kani.
    let mut bad_g = fx.g_z3_to_cvc5.clone();
    bad_g.source_foundation = FoundationId::Kani;
    let err1 = compose_witnesses(
        &fx.registry,
        &fx.f_lean_to_z3,
        &bad_g,
        &fx.policy,
        &composer,
    )
    .expect_err("foundation codomain/domain mismatch must fail closed");
    assert!(matches!(
        err1,
        WitnessError::CompositionDomainCodomainMismatch { .. }
    ));

    // Witness link mismatch: f.target_witness != g.source_witness.
    let mut bad_link = fx.g_z3_to_cvc5.clone();
    bad_link.source_witness = WitnessId("wit:z3:other".into());
    let err2 = compose_witnesses(
        &fx.registry,
        &fx.f_lean_to_z3,
        &bad_link,
        &fx.policy,
        &composer,
    )
    .expect_err("witness link mismatch must fail closed");
    assert!(matches!(
        err2,
        WitnessError::CompositionDomainCodomainMismatch { .. }
    ));
}

#[test]
fn degeneracy_gate_non_vacuity_and_negative_controls() {
    let gate = DegeneracyGate {
        min_norm_sq: 100,
        max_quant_error_micro: 500,
        min_scale_micro: 100,
    };

    // Non-vacuous valid PTQ1_0 quantized weight admission
    let (t, err) = DegeneracyGate::quantize_ptq1_0(780, 1_000).unwrap();
    assert_eq!(t, 1);
    assert_eq!(err, 220);
    assert!(gate.admit(1_000, 1_000, err).is_ok());

    // Negative controls:
    // 1. Zero-divisor norm collapse
    assert!(matches!(
        gate.admit(0, 1_000, 100),
        Err(WitnessError::DegeneracyGateRejected { .. })
    ));
    // 2. Sub-floor scale factor
    assert!(matches!(
        gate.admit(1_000, 0, 0),
        Err(WitnessError::DegeneracyGateRejected { .. })
    ));
    // 3. Residual exceeding half-step bound d/2 (scale=400 => half-step=200, residual=201)
    assert!(matches!(
        gate.admit(1_000, 400, 201),
        Err(WitnessError::DegeneracyGateRejected { .. })
    ));
    // 4. Residual exceeding policy max_quant_error_micro (500) even if <= d/2
    assert!(matches!(
        gate.admit(1_000, 2_000, 501),
        Err(WitnessError::DegeneracyGateRejected { .. })
    ));
}
