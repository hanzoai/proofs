//! Kani bounded model-checking harnesses (`#[cfg(kani)] #[kani::proof]`).
//!
//! Run with: `cargo kani --package hanzo-witness-abi`
//!
//! These harnesses prove bounded soundness of:
//! 1. `DegeneracyGate::admit` and `DegeneracyGate::quantize_ptq1_0` (`PTQ1_0` half-step bound),
//! 2. `AxiomPolicy::check_profile` (fail-closed rejection of `Univalence + AxiomK` conflict
//!    and silent `ClassicalChoice` escalation into constructive targets),
//! 3. `verify_translation` and `compose_witnesses` domain/codomain & assumption-preservation
//!    soundness under bounded symbolic inputs.

#[cfg(kani)]
mod kani_proofs {
    use crate::institution::{
        compose_witnesses, verify_translation, Axiom, AxiomPolicy, AxiomProfile, ComposerIdentity,
        DegeneracyGate, InstitutionTranslation, WitnessError, WitnessRegistry,
    };
    use crate::types::{
        ArtifactId, AssumptionId, ClaimId, CommitId, Digest, FoundationId, SemanticsId, Signature,
        VerifierId, Witness, WitnessId,
    };

    /// Bounded proof that `DegeneracyGate::admit` NEVER admits a zero-norm state,
    /// zero-scale state, or residual violating `min(d/2, max_quant_error_micro)`.
    #[kani::proof]
    fn kani_degeneracy_gate_bounds() {
        let min_norm_sq: u64 = kani::any();
        let max_err: u64 = kani::any();
        let min_scale: u64 = kani::any();
        let norm_sq: u64 = kani::any();
        let scale_micro: u64 = kani::any();
        let residual_micro: u64 = kani::any();

        let gate = DegeneracyGate {
            min_norm_sq,
            max_quant_error_micro: max_err,
            min_scale_micro: min_scale,
        };

        if gate.admit(norm_sq, scale_micro, residual_micro).is_ok() {
            assert!(min_norm_sq > 0);
            assert!(norm_sq >= min_norm_sq);
            assert!(min_scale > 0);
            assert!(scale_micro >= min_scale);
            assert!(residual_micro <= scale_micro / 2);
            assert!(residual_micro <= max_err);
        }
    }

    /// Bounded proof that `PTQ1_0` ternary quantization (`t in {-1, 0, +1}`) achieves
    /// `|w - d * t| <= d / 2` for every weight clamped to `[-3d/2, +3d/2]` with even `d`.
    #[kani::proof]
    fn kani_ptq1_0_half_step_error_bound() {
        let d_half: u32 = kani::any();
        kani::assume(d_half >= 1 && d_half <= 10_000);
        let d: u64 = (d_half as u64) * 2;
        let max_w: i64 = (d as i64) + (d_half as i64);

        let w: i64 = kani::any();
        kani::assume(w >= -max_w && w <= max_w);

        let (t, err) = DegeneracyGate::quantize_ptq1_0(w, d).expect("positive scale");
        assert!(t == -1 || t == 0 || t == 1);
        assert!(err <= d / 2);
    }

    /// Bounded proof that `AxiomPolicy::strict_constructive()` ALWAYS rejects
    /// `ClassicalChoice`, `Univalence`, `AxiomK`, and `UntrustedExternalOracle`,
    /// and that any policy with `reject_incompatible_pairs = true` rejects
    /// `Univalence + AxiomK`.
    #[kani::proof]
    fn kani_axiom_policy_rejects_escalation_and_conflict() {
        let include_choice: bool = kani::any();
        let include_univalence: bool = kani::any();
        let include_k: bool = kani::any();
        let include_oracle: bool = kani::any();

        let mut profile = AxiomProfile::from_axioms([Axiom::ConstructiveCore]);
        if include_choice {
            profile.insert(Axiom::ClassicalChoice);
        }
        if include_univalence {
            profile.insert(Axiom::Univalence);
        }
        if include_k {
            profile.insert(Axiom::AxiomK);
        }
        if include_oracle {
            profile.insert(Axiom::UntrustedExternalOracle);
        }

        let strict = AxiomPolicy::strict_constructive();
        if include_choice || include_univalence || include_k || include_oracle {
            assert!(strict.check_profile(&profile).is_err());
        } else {
            assert!(strict.check_profile(&profile).is_ok());
        }

        let permissive_with_guard = AxiomPolicy::allowing([
            Axiom::ConstructiveCore,
            Axiom::ClassicalChoice,
            Axiom::Univalence,
            Axiom::AxiomK,
        ]);
        if include_univalence && include_k && !include_oracle {
            assert!(matches!(
                permissive_with_guard.check_profile(&profile),
                Err(WitnessError::AxiomConflict { .. })
            ));
        }
    }

    /// Bounded proof that `verify_translation` rejects dropped assumptions and
    /// `compose_witnesses` rejects foundation domain/codomain mismatches.
    #[kani::proof]
    #[kani::unwind(4)]
    fn kani_translation_and_composition_fail_closed() {
        let drop_assumption: bool = kani::any();
        let mismatch_codomain: bool = kani::any();

        let key = b"kani-test-key";
        let mut reg = WitnessRegistry::new();
        reg.register_hmac_key("k1", key.to_vec());

        let prop = Digest::of_bytes(b"prop:safe-step");
        let a_src = reg.register_artifact(ArtifactId("a-src".into()), b"src-proof".to_vec());
        let a_tr = reg.register_artifact(ArtifactId("a-tr".into()), b"tr-map".to_vec());
        let a_tgt = reg.register_artifact(ArtifactId("a-tgt".into()), b"tgt-proof".to_vec());

        let mut w_src = Witness {
            claim: ClaimId("c:1".into()),
            foundation: FoundationId::Rocq,
            assumptions: vec![AssumptionId("hyp:bounded".into())],
            certificate: ArtifactId("a-src".into()),
            dependencies: vec![],
            verifier: VerifierId("rocq@9.0".into()),
            semantics: SemanticsId("cic".into()),
            source_commit: CommitId("1111".into()),
            artifact_digest: a_src,
            signature: Signature::new(Signature::ALGO_HMAC_SHA256, "k1", vec![]),
        };
        w_src.sign_hmac("k1", key);
        let id_src = WitnessId("w:src".into());

        let mut w_tr = Witness {
            claim: ClaimId("c:tr".into()),
            foundation: FoundationId::Rocq,
            assumptions: vec![],
            certificate: ArtifactId("a-tr".into()),
            dependencies: vec![id_src.clone()],
            verifier: VerifierId("rocq@9.0".into()),
            semantics: SemanticsId("cic-to-gappa".into()),
            source_commit: CommitId("1111".into()),
            artifact_digest: a_tr,
            signature: Signature::new(Signature::ALGO_HMAC_SHA256, "k1", vec![]),
        };
        w_tr.sign_hmac("k1", key);
        let id_tr = WitnessId("w:tr".into());

        let tgt_assumptions = if drop_assumption {
            vec![]
        } else {
            vec![AssumptionId("hyp:bounded".into())]
        };
        let mut w_tgt = Witness {
            claim: ClaimId("c:2".into()),
            foundation: FoundationId::GappaFlocq,
            assumptions: tgt_assumptions,
            certificate: ArtifactId("a-tgt".into()),
            dependencies: vec![id_tr.clone()],
            verifier: VerifierId("gappa@1.4".into()),
            semantics: SemanticsId("ieee754".into()),
            source_commit: CommitId("1111".into()),
            artifact_digest: a_tgt,
            signature: Signature::new(Signature::ALGO_HMAC_SHA256, "k1", vec![]),
        };
        w_tgt.sign_hmac("k1", key);
        let id_tgt = WitnessId("w:tgt".into());

        let policy = AxiomPolicy::allowing([
            Axiom::ConstructiveCore,
            Axiom::IntensionalTypeTheory,
            Axiom::FloatingPointIeee754,
        ]);

        reg.register_witness(id_src.clone(), w_src, FoundationId::Rocq.default_axiom_profile(), prop);
        reg.register_witness(id_tr.clone(), w_tr, AxiomProfile::from_axioms([Axiom::ConstructiveCore]), prop);
        reg.register_witness(id_tgt.clone(), w_tgt, FoundationId::GappaFlocq.default_axiom_profile(), prop);

        let f = InstitutionTranslation {
            source_foundation: FoundationId::Rocq,
            target_foundation: FoundationId::GappaFlocq,
            source_claim: ClaimId("c:1".into()),
            target_claim: ClaimId("c:2".into()),
            proposition_hash: prop,
            source_witness: id_src.clone(),
            target_witness: id_tgt.clone(),
            translation_witness: id_tr.clone(),
            preserved_assumptions: vec![AssumptionId("hyp:bounded".into())],
            effective_axioms: AxiomProfile::from_axioms([Axiom::ConstructiveCore]),
            translation_map_digest: a_tr,
        };

        let res = verify_translation(&reg, &f, &policy);
        if drop_assumption {
            assert!(matches!(res, Err(WitnessError::DroppedAssumptions { .. })));
        } else {
            assert!(res.is_ok());
        }

        if mismatch_codomain {
            let mut g = f.clone();
            g.source_foundation = FoundationId::Lean4;
            let composer = ComposerIdentity {
                verifier: VerifierId("composer@0.1".into()),
                commit: CommitId("1111".into()),
                key_id: "k1",
                secret: key,
            };
            let comp = compose_witnesses(&reg, &f, &g, &policy, &composer);
            assert!(matches!(
                comp,
                Err(WitnessError::CompositionDomainCodomainMismatch { .. })
            ));
        }
    }
}
