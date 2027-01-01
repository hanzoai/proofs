//! Goguen-Burstall Logical Institutions, witness-carrying translations,
//! checked witness composition `(g, w_g) o (f, w_f) = (g o f, w_g * w_f)`,
//! and bounded `DegeneracyGate` invariants (HIP-1519).

use std::collections::{BTreeMap, BTreeSet};

use crate::sha256::{hmac_sha256, Sha256};
use crate::types::{
    ArtifactId, AssumptionId, ClaimId, CommitId, Digest, FoundationId, SemanticsId, Signature,
    VerifierId, Witness, WitnessId,
};

/// Foundational axioms tracked across multi-prover boundaries.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Axiom {
    /// Pure constructive core (no classical choice, no LEM, no Univalence, no K).
    ConstructiveCore,
    /// Intensional Martin-Lof / CIC type theory.
    IntensionalTypeTheory,
    /// Propositional extensionality (`propext`).
    PropExt,
    /// Quotient soundness (`Quot.sound`).
    QuotSound,
    /// Function extensionality (`funExt`).
    FunExt,
    /// Univalence axiom (Homotopy Type Theory / Cubical Agda).
    Univalence,
    /// Uniqueness of Identity Proofs / Streicher's Axiom K.
    /// Mutually inconsistent with `Univalence`.
    AxiomK,
    /// Classical Law of Excluded Middle (`P \/ ~P`).
    ExcludedMiddle,
    /// Classical first-order / propositional logic.
    ClassicalLogic,
    /// Axiom of Choice (`Classical.choice`).
    ClassicalChoice,
    /// Higher-Order Logic (Isabelle/HOL).
    HigherOrderLogic,
    /// ZFC set theory (TLA+, Metamath).
    ZfcSetTheory,
    /// Bounded SMT decision procedure (Z3, cvc5, Verus, Apalache, Dafny).
    BoundedSmtDecision,
    /// Independently checkable Alethe proof certificate (cvc5).
    AletheProofCertificate,
    /// Bounded model checking over fixed unwind bounds (Kani).
    BoundedModelChecking,
    /// Operational semantics of Rust MIR / ownership model.
    RustOperationalSemantics,
    /// Finite-state temporal model checking (TLC).
    TemporalFiniteModel,
    /// Dependent refinement type discipline (F*).
    DependentRefinementTypes,
    /// IEEE-754 floating-point rounding semantics (Gappa/Flocq, QF_FP).
    FloatingPointIeee754,
    /// Logical framework encoding (Dedukti/Lambdapi).
    LogicalFrameworkEncoding,
    /// Rewriting logic (Maude).
    RewritingLogic,
    /// Untrusted external oracle (e.g., CAS) — forbidden in verified policies.
    UntrustedExternalOracle,
}

impl Axiom {
    /// Returns `true` if two axioms are mutually inconsistent when composed.
    pub const fn conflicts_with(self, other: Self) -> bool {
        matches!(
            (self, other),
            (Self::Univalence, Self::AxiomK) | (Self::AxiomK, Self::Univalence)
        )
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ConstructiveCore => "constructive-core",
            Self::IntensionalTypeTheory => "intensional-tt",
            Self::PropExt => "propext",
            Self::QuotSound => "quot-sound",
            Self::FunExt => "funext",
            Self::Univalence => "univalence",
            Self::AxiomK => "axiom-k",
            Self::ExcludedMiddle => "excluded-middle",
            Self::ClassicalLogic => "classical-logic",
            Self::ClassicalChoice => "classical-choice",
            Self::HigherOrderLogic => "hol",
            Self::ZfcSetTheory => "zfc",
            Self::BoundedSmtDecision => "bounded-smt",
            Self::AletheProofCertificate => "alethe-proof-cert",
            Self::BoundedModelChecking => "bounded-mc",
            Self::RustOperationalSemantics => "rust-op-sem",
            Self::TemporalFiniteModel => "temporal-finite-model",
            Self::DependentRefinementTypes => "dependent-refinements",
            Self::FloatingPointIeee754 => "ieee754-fp",
            Self::LogicalFrameworkEncoding => "lf-encoding",
            Self::RewritingLogic => "rewriting-logic",
            Self::UntrustedExternalOracle => "untrusted-external-oracle",
        }
    }
}

/// Canonical, sorted set of foundational axioms.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AxiomProfile {
    axioms: BTreeSet<Axiom>,
}

impl AxiomProfile {
    pub fn empty() -> Self {
        Self {
            axioms: BTreeSet::new(),
        }
    }

    pub fn from_axioms<I: IntoIterator<Item = Axiom>>(iter: I) -> Self {
        Self {
            axioms: iter.into_iter().collect(),
        }
    }

    pub fn insert(&mut self, axiom: Axiom) {
        self.axioms.insert(axiom);
    }

    pub fn contains(&self, axiom: Axiom) -> bool {
        self.axioms.contains(&axiom)
    }

    pub fn iter(&self) -> impl Iterator<Item = &Axiom> {
        self.axioms.iter()
    }

    pub fn len(&self) -> usize {
        self.axioms.len()
    }

    pub fn is_empty(&self) -> bool {
        self.axioms.is_empty()
    }

    /// Set union `self ∪ other`.
    pub fn union(&self, other: &Self) -> Self {
        Self {
            axioms: self.axioms.union(&other.axioms).copied().collect(),
        }
    }

    /// Set difference `self \ other` (axioms present in `self` but not `other`).
    pub fn difference(&self, other: &Self) -> Vec<Axiom> {
        self.axioms.difference(&other.axioms).copied().collect()
    }

    /// Returns `true` iff every axiom in `self` is contained in `other`.
    pub fn is_subset_of(&self, other: &Self) -> bool {
        self.axioms.is_subset(&other.axioms)
    }

    /// Returns the first mutually inconsistent pair `(a, b)` if any exists.
    pub fn find_conflict(&self) -> Option<(Axiom, Axiom)> {
        for &a in &self.axioms {
            for &b in &self.axioms {
                if a < b && a.conflicts_with(b) {
                    return Some((a, b));
                }
            }
        }
        None
    }

    pub fn digest(&self) -> Digest {
        let mut h = Sha256::new();
        h.update(b"hanzo-axiom-profile-v1\n");
        for a in &self.axioms {
            h.update_len_prefixed(a.as_str().as_bytes());
        }
        Digest(h.finalize())
    }
}

/// Policy bounding which axioms are permitted across a verification or translation boundary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AxiomPolicy {
    /// Complete set of axioms permitted by this policy.
    pub allowed_axioms: AxiomProfile,
    /// When `true` (default), mutually incompatible axiom pairs (e.g. Univalence + Axiom K)
    /// are rejected unconditionally.
    pub reject_incompatible_pairs: bool,
    /// When `true` (default), `Axiom::UntrustedExternalOracle` is always rejected.
    pub reject_untrusted_oracle: bool,
}

impl AxiomPolicy {
    /// Strict constructive policy forbidding Classical Choice, LEM, Univalence, and Axiom K.
    pub fn strict_constructive() -> Self {
        Self {
            allowed_axioms: AxiomProfile::from_axioms([
                Axiom::ConstructiveCore,
                Axiom::IntensionalTypeTheory,
                Axiom::FunExt,
            ]),
            reject_incompatible_pairs: true,
            reject_untrusted_oracle: true,
        }
    }

    /// Policy allowing a specified set of axioms with fail-closed conflict and oracle guards.
    pub fn allowing<I: IntoIterator<Item = Axiom>>(axioms: I) -> Self {
        Self {
            allowed_axioms: AxiomProfile::from_axioms(axioms),
            reject_incompatible_pairs: true,
            reject_untrusted_oracle: true,
        }
    }

    /// Validate an `AxiomProfile` against this policy. Fails closed on any violation.
    pub fn check_profile(&self, profile: &AxiomProfile) -> Result<(), WitnessError> {
        if self.reject_untrusted_oracle && profile.contains(Axiom::UntrustedExternalOracle) {
            return Err(WitnessError::AxiomEscalation {
                disallowed: vec![Axiom::UntrustedExternalOracle],
            });
        }
        if self.reject_incompatible_pairs {
            if let Some((a, b)) = profile.find_conflict() {
                return Err(WitnessError::AxiomConflict { left: a, right: b });
            }
        }
        let disallowed = profile.difference(&self.allowed_axioms);
        if !disallowed.is_empty() {
            return Err(WitnessError::AxiomEscalation { disallowed });
        }
        Ok(())
    }
}

/// Goguen-Burstall Logical Institution `I = (Sign, Sen, Mod, |=)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Institution {
    pub foundation: FoundationId,
    pub sign_domain: &'static str,
    pub sen_grammar: &'static str,
    pub mod_class: &'static str,
    pub satisfaction_relation: &'static str,
    pub default_axioms: AxiomProfile,
}

/// Witness-carrying Goguen-Burstall institution translation (comorphism / morphism)
/// mapping a verified claim from `source_foundation` into `target_foundation`.
///
/// Every translation between two foundations MUST carry its own `translation_witness`
/// certifying the translation map and semantic preservation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InstitutionTranslation {
    pub source_foundation: FoundationId,
    pub target_foundation: FoundationId,
    pub source_claim: ClaimId,
    pub target_claim: ClaimId,
    /// Canonical hash of the semantic proposition preserved across the translation.
    pub proposition_hash: Digest,
    pub source_witness: WitnessId,
    pub target_witness: WitnessId,
    /// Independent witness attesting the translation map itself.
    pub translation_witness: WitnessId,
    /// Assumptions explicitly carried across the translation boundary.
    pub preserved_assumptions: Vec<AssumptionId>,
    /// Effective axiom profile of the translation + target obligation.
    pub effective_axioms: AxiomProfile,
    /// Content digest of the formal translation map (`Sign -> Sign'`, `Sen -> Sen'`).
    pub translation_map_digest: Digest,
}

impl InstitutionTranslation {
    /// Compute the deterministic digest of this institution translation record.
    pub fn translation_digest(&self) -> Digest {
        let mut h = Sha256::new();
        h.update(b"hanzo-institution-translation-v1\n");
        h.update_len_prefixed(self.source_foundation.as_str().as_bytes());
        h.update_len_prefixed(self.target_foundation.as_str().as_bytes());
        h.update_len_prefixed(self.source_claim.0.as_bytes());
        h.update_len_prefixed(self.target_claim.0.as_bytes());
        h.update(self.proposition_hash.as_bytes());
        h.update_len_prefixed(self.source_witness.0.as_bytes());
        h.update_len_prefixed(self.target_witness.0.as_bytes());
        h.update_len_prefixed(self.translation_witness.0.as_bytes());
        let mut sorted: Vec<&str> = self
            .preserved_assumptions
            .iter()
            .map(|a| a.0.as_str())
            .collect();
        sorted.sort_unstable();
        sorted.dedup();
        for a in sorted {
            h.update_len_prefixed(a.as_bytes());
        }
        h.update(self.effective_axioms.digest().as_bytes());
        h.update(self.translation_map_digest.as_bytes());
        Digest(h.finalize())
    }
}

/// Fail-closed verification error taxonomy for the Universal Witness ABI.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WitnessError {
    MissingWitness(WitnessId),
    MissingDependency {
        witness: WitnessId,
        dependency: WitnessId,
    },
    DependencyCycle(WitnessId),
    MissingArtifactBytes(ArtifactId),
    ArtifactDigestMismatch {
        witness: WitnessId,
        expected: Digest,
        actual: Digest,
    },
    UnknownVerifierKey {
        witness: WitnessId,
        key_id: String,
    },
    InvalidSignature {
        witness: WitnessId,
    },
    FoundationMismatch {
        expected: FoundationId,
        actual: FoundationId,
    },
    ClaimHashDrift {
        expected: String,
        actual: String,
    },
    PropositionHashDrift {
        expected: Digest,
        actual: Digest,
    },
    DroppedAssumptions {
        dropped: Vec<AssumptionId>,
    },
    AxiomEscalation {
        disallowed: Vec<Axiom>,
    },
    AxiomConflict {
        left: Axiom,
        right: Axiom,
    },
    TranslationWitnessBindingMismatch {
        translation_witness: WitnessId,
        reason: &'static str,
    },
    CompositionDomainCodomainMismatch {
        reason: &'static str,
    },
    DegeneracyGateRejected {
        reason: &'static str,
    },
}

/// Verified in-memory store holding witnesses, raw artifact payloads, axiom declarations,
/// and trusted verifier signing keys.
#[derive(Clone, Debug, Default)]
pub struct WitnessRegistry {
    witnesses: BTreeMap<WitnessId, Witness>,
    artifacts: BTreeMap<ArtifactId, Vec<u8>>,
    witness_axioms: BTreeMap<WitnessId, AxiomProfile>,
    witness_propositions: BTreeMap<WitnessId, Digest>,
    trusted_hmac_keys: BTreeMap<String, Vec<u8>>,
}

impl WitnessRegistry {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn register_hmac_key(&mut self, key_id: impl Into<String>, secret: Vec<u8>) {
        self.trusted_hmac_keys.insert(key_id.into(), secret);
    }

    pub fn register_artifact(&mut self, id: ArtifactId, bytes: Vec<u8>) -> Digest {
        let digest = Digest::of_bytes(&bytes);
        self.artifacts.insert(id, bytes);
        digest
    }

    pub fn register_witness(
        &mut self,
        id: WitnessId,
        witness: Witness,
        axioms: AxiomProfile,
        proposition_hash: Digest,
    ) {
        self.witnesses.insert(id.clone(), witness);
        self.witness_axioms.insert(id.clone(), axioms);
        self.witness_propositions.insert(id, proposition_hash);
    }

    pub fn get_witness(&self, id: &WitnessId) -> Option<&Witness> {
        self.witnesses.get(id)
    }

    pub fn get_witness_mut(&mut self, id: &WitnessId) -> Option<&mut Witness> {
        self.witnesses.get_mut(id)
    }

    pub fn get_axioms(&self, id: &WitnessId) -> Option<&AxiomProfile> {
        self.witness_axioms.get(id)
    }

    pub fn get_proposition_hash(&self, id: &WitnessId) -> Option<Digest> {
        self.witness_propositions.get(id).copied()
    }

    pub fn get_artifact(&self, id: &ArtifactId) -> Option<&[u8]> {
        self.artifacts.get(id).map(Vec::as_slice)
    }

    pub fn get_hmac_key(&self, key_id: &str) -> Option<&[u8]> {
        self.trusted_hmac_keys.get(key_id).map(Vec::as_slice)
    }
}

/// Recursively verify a witness, its artifact digest, signature, and entire transitive
/// dependency DAG against `policy`. Fails closed on any missing or tampered component.
pub fn verify_witness(
    registry: &WitnessRegistry,
    id: &WitnessId,
    policy: &AxiomPolicy,
) -> Result<AxiomProfile, WitnessError> {
    let mut visiting = BTreeSet::new();
    let mut verified = BTreeSet::new();
    verify_witness_inner(registry, id, policy, &mut visiting, &mut verified)
}

fn verify_witness_inner(
    registry: &WitnessRegistry,
    id: &WitnessId,
    policy: &AxiomPolicy,
    visiting: &mut BTreeSet<WitnessId>,
    verified: &mut BTreeSet<WitnessId>,
) -> Result<AxiomProfile, WitnessError> {
    if !visiting.insert(id.clone()) {
        return Err(WitnessError::DependencyCycle(id.clone()));
    }

    let witness = registry
        .get_witness(id)
        .ok_or_else(|| WitnessError::MissingWitness(id.clone()))?;

    // 1. Verify artifact payload digest.
    let artifact_bytes = registry
        .get_artifact(&witness.certificate)
        .ok_or_else(|| WitnessError::MissingArtifactBytes(witness.certificate.clone()))?;
    let actual_digest = Digest::of_bytes(artifact_bytes);
    if actual_digest != witness.artifact_digest || witness.artifact_digest.is_zero() {
        return Err(WitnessError::ArtifactDigestMismatch {
            witness: id.clone(),
            expected: witness.artifact_digest,
            actual: actual_digest,
        });
    }

    // 2. Verify cryptographic signature against trusted key registry.
    let key = registry
        .get_hmac_key(&witness.signature.key_id)
        .ok_or_else(|| WitnessError::UnknownVerifierKey {
            witness: id.clone(),
            key_id: witness.signature.key_id.clone(),
        })?;
    if !witness.verify_hmac(key) {
        return Err(WitnessError::InvalidSignature {
            witness: id.clone(),
        });
    }

    // 3. Collect and check declared axioms for this witness.
    let mut combined_axioms = registry
        .get_axioms(id)
        .cloned()
        .unwrap_or_else(|| witness.foundation.default_axiom_profile());
    policy.check_profile(&combined_axioms)?;

    // 4. Recursively verify every dependency witness and accumulate transitive axioms.
    for dep_id in &witness.dependencies {
        if registry.get_witness(dep_id).is_none() {
            return Err(WitnessError::MissingDependency {
                witness: id.clone(),
                dependency: dep_id.clone(),
            });
        }
        if !verified.contains(dep_id) {
            let dep_axioms =
                verify_witness_inner(registry, dep_id, policy, visiting, verified)?;
            combined_axioms = combined_axioms.union(&dep_axioms);
            policy.check_profile(&combined_axioms)?;
        } else if let Some(dep_ax) = registry.get_axioms(dep_id) {
            combined_axioms = combined_axioms.union(dep_ax);
            policy.check_profile(&combined_axioms)?;
        }
    }

    visiting.remove(id);
    verified.insert(id.clone());
    Ok(combined_axioms)
}

/// Fail-closed verification of a Goguen-Burstall `InstitutionTranslation`.
///
/// Rejects deterministically on:
/// 1. Silent axiom escalation or mutually inconsistent axioms (`AxiomEscalation` / `AxiomConflict`),
/// 2. Dropped assumptions across source -> translation -> target (`DroppedAssumptions`),
/// 3. Proposition or claim hash drift (`ClaimHashDrift` / `PropositionHashDrift`),
/// 4. Tampered `artifact_digest` or invalid `signature` on any participating witness,
/// 5. Missing, unverified, or cyclic dependency / translation witnesses.
pub fn verify_translation(
    registry: &WitnessRegistry,
    translation: &InstitutionTranslation,
    policy: &AxiomPolicy,
) -> Result<AxiomProfile, WitnessError> {
    // 1. Verify source, target, and translation witnesses independently (including all dependencies,
    //    artifact digests, signatures, and individual axiom compliance).
    let src_axioms = verify_witness(registry, &translation.source_witness, policy)?;
    let tgt_axioms = verify_witness(registry, &translation.target_witness, policy)?;
    let tr_axioms = verify_witness(registry, &translation.translation_witness, policy)?;

    let src_w = registry
        .get_witness(&translation.source_witness)
        .ok_or_else(|| WitnessError::MissingWitness(translation.source_witness.clone()))?;
    let tgt_w = registry
        .get_witness(&translation.target_witness)
        .ok_or_else(|| WitnessError::MissingWitness(translation.target_witness.clone()))?;
    let tr_w = registry
        .get_witness(&translation.translation_witness)
        .ok_or_else(|| WitnessError::MissingWitness(translation.translation_witness.clone()))?;

    // 2. Verify foundation endpoints match source and target witnesses.
    if src_w.foundation != translation.source_foundation {
        return Err(WitnessError::FoundationMismatch {
            expected: translation.source_foundation,
            actual: src_w.foundation,
        });
    }
    if tgt_w.foundation != translation.target_foundation {
        return Err(WitnessError::FoundationMismatch {
            expected: translation.target_foundation,
            actual: tgt_w.foundation,
        });
    }

    // 3. Verify translation witness explicitly binds source witness and translation map digest.
    if !tr_w.dependencies.contains(&translation.source_witness) {
        return Err(WitnessError::TranslationWitnessBindingMismatch {
            translation_witness: translation.translation_witness.clone(),
            reason: "translation_witness must depend on source_witness",
        });
    }
    if tr_w.artifact_digest != translation.translation_map_digest
        || translation.translation_map_digest.is_zero()
    {
        return Err(WitnessError::TranslationWitnessBindingMismatch {
            translation_witness: translation.translation_witness.clone(),
            reason: "translation_witness artifact_digest does not match translation_map_digest",
        });
    }

    // 4. Verify claim IDs and canonical proposition hash (no silent proposition/claim drift).
    if src_w.claim != translation.source_claim {
        return Err(WitnessError::ClaimHashDrift {
            expected: translation.source_claim.0.clone(),
            actual: src_w.claim.0.clone(),
        });
    }
    if tgt_w.claim != translation.target_claim {
        return Err(WitnessError::ClaimHashDrift {
            expected: translation.target_claim.0.clone(),
            actual: tgt_w.claim.0.clone(),
        });
    }
    let src_prop = registry
        .get_proposition_hash(&translation.source_witness)
        .ok_or_else(|| WitnessError::MissingWitness(translation.source_witness.clone()))?;
    let tgt_prop = registry
        .get_proposition_hash(&translation.target_witness)
        .ok_or_else(|| WitnessError::MissingWitness(translation.target_witness.clone()))?;
    let tr_prop = registry
        .get_proposition_hash(&translation.translation_witness)
        .ok_or_else(|| WitnessError::MissingWitness(translation.translation_witness.clone()))?;

    if src_prop != translation.proposition_hash {
        return Err(WitnessError::PropositionHashDrift {
            expected: translation.proposition_hash,
            actual: src_prop,
        });
    }
    if tgt_prop != translation.proposition_hash {
        return Err(WitnessError::PropositionHashDrift {
            expected: translation.proposition_hash,
            actual: tgt_prop,
        });
    }
    if tr_prop != translation.proposition_hash {
        return Err(WitnessError::PropositionHashDrift {
            expected: translation.proposition_hash,
            actual: tr_prop,
        });
    }

    // 5. Verify zero dropped assumptions: every source assumption must appear in both
    //    `translation.preserved_assumptions` and `target_witness.assumptions`, and every
    //    translation-witness assumption must be preserved in `target_witness.assumptions`.
    let preserved_set: BTreeSet<&AssumptionId> =
        translation.preserved_assumptions.iter().collect();
    let tgt_assumptions: BTreeSet<&AssumptionId> = tgt_w.assumptions.iter().collect();

    let mut dropped = Vec::new();
    for a in &src_w.assumptions {
        if !preserved_set.contains(a) || !tgt_assumptions.contains(a) {
            dropped.push(a.clone());
        }
    }
    for a in &tr_w.assumptions {
        if !tgt_assumptions.contains(a) && !dropped.contains(a) {
            dropped.push(a.clone());
        }
    }
    if !dropped.is_empty() {
        return Err(WitnessError::DroppedAssumptions { dropped });
    }

    // 6. Compute combined axiom closure and enforce fail-closed policy (zero silent escalation,
    //    zero incompatible axiom composition).
    let combined = src_axioms
        .union(&tgt_axioms)
        .union(&tr_axioms)
        .union(&translation.effective_axioms);
    policy.check_profile(&combined)?;

    Ok(combined)
}

/// Output of checked witness composition `(g, w_g) o (f, w_f) = (g o f, w_g * w_f)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ComposedTranslation {
    pub translation: InstitutionTranslation,
    pub composed_witness_id: WitnessId,
    pub composed_witness: Witness,
    pub composed_artifact_bytes: Vec<u8>,
    pub combined_axioms: AxiomProfile,
}

/// Signer identity used when emitting a composed witness `w_g ★ w_f`.
#[derive(Clone, Debug)]
pub struct ComposerIdentity<'a> {
    pub verifier: VerifierId,
    pub commit: CommitId,
    pub key_id: &'a str,
    pub secret: &'a [u8],
}

/// Checked witness composition `(g, w_g) o (f, w_f) = (g o f, w_g * w_f)`.
///
/// Enforces:
/// 1. Both `f` and `g` individually pass `verify_translation` under `policy`,
/// 2. Exact domain/codomain match (`f.target_foundation == g.source_foundation`,
///    `f.target_claim == g.source_claim`, `f.target_witness == g.source_witness`,
///    `f.proposition_hash == g.proposition_hash`),
/// 3. Combined axiom union passes `policy` (zero silent escalation / conflict),
/// 4. Deterministic assumption union and digest chaining into `w_g * w_f`.
pub fn compose_witnesses(
    registry: &WitnessRegistry,
    f: &InstitutionTranslation,
    g: &InstitutionTranslation,
    policy: &AxiomPolicy,
    composer: &ComposerIdentity<'_>,
) -> Result<ComposedTranslation, WitnessError> {
    // 1. Check domain/codomain alignment before composition.
    if f.target_foundation != g.source_foundation {
        return Err(WitnessError::CompositionDomainCodomainMismatch {
            reason: "f.target_foundation != g.source_foundation",
        });
    }
    if f.target_claim != g.source_claim {
        return Err(WitnessError::CompositionDomainCodomainMismatch {
            reason: "f.target_claim != g.source_claim",
        });
    }
    if f.target_witness != g.source_witness {
        return Err(WitnessError::CompositionDomainCodomainMismatch {
            reason: "f.target_witness != g.source_witness",
        });
    }
    if f.proposition_hash != g.proposition_hash {
        return Err(WitnessError::PropositionHashDrift {
            expected: f.proposition_hash,
            actual: g.proposition_hash,
        });
    }

    // 2. Verify both constituent translations fail-closed.
    let f_axioms = verify_translation(registry, f, policy)?;
    let g_axioms = verify_translation(registry, g, policy)?;

    // 3. Check combined axiom union against policy.
    let combined_axioms = f_axioms.union(&g_axioms);
    policy.check_profile(&combined_axioms)?;

    // 4. Compute deterministic assumption union across f and g.
    let mut assumption_set = BTreeSet::new();
    for a in &f.preserved_assumptions {
        assumption_set.insert(a.clone());
    }
    for a in &g.preserved_assumptions {
        assumption_set.insert(a.clone());
    }
    if let Some(w_f) = registry.get_witness(&f.translation_witness) {
        for a in &w_f.assumptions {
            assumption_set.insert(a.clone());
        }
    }
    if let Some(w_g) = registry.get_witness(&g.translation_witness) {
        for a in &w_g.assumptions {
            assumption_set.insert(a.clone());
        }
    }
    let union_assumptions: Vec<AssumptionId> = assumption_set.into_iter().collect();

    // 5. Chain digests deterministically to construct the composed translation map artifact.
    let mut artifact_bytes = Vec::with_capacity(192);
    artifact_bytes.extend_from_slice(b"hanzo-witness-compose-v1\n");
    artifact_bytes.extend_from_slice(f.translation_digest().as_bytes());
    artifact_bytes.extend_from_slice(g.translation_digest().as_bytes());
    artifact_bytes.extend_from_slice(f.translation_map_digest.as_bytes());
    artifact_bytes.extend_from_slice(g.translation_map_digest.as_bytes());
    artifact_bytes.extend_from_slice(combined_axioms.digest().as_bytes());
    let composed_map_digest = Digest::of_bytes(&artifact_bytes);

    let composed_artifact_id = ArtifactId(format!(
        "art:compose:{}",
        &composed_map_digest.to_hex()[..16]
    ));

    let mut composed_witness = Witness {
        claim: g.target_claim.clone(),
        foundation: g.target_foundation,
        assumptions: union_assumptions.clone(),
        certificate: composed_artifact_id,
        dependencies: vec![
            f.source_witness.clone(),
            f.translation_witness.clone(),
            g.translation_witness.clone(),
        ],
        verifier: composer.verifier.clone(),
        semantics: SemanticsId(format!(
            "institution-compose:{}->{}->{}",
            f.source_foundation.as_str(),
            f.target_foundation.as_str(),
            g.target_foundation.as_str()
        )),
        source_commit: composer.commit.clone(),
        artifact_digest: composed_map_digest,
        signature: Signature::new(Signature::ALGO_HMAC_SHA256, composer.key_id, Vec::new()),
    };

    let preimage = composed_witness.canonical_signing_preimage();
    let mac = hmac_sha256(composer.secret, &preimage);
    composed_witness.signature.bytes = mac.to_vec();

    let composed_witness_id = composed_witness.derived_id();

    let composed_translation = InstitutionTranslation {
        source_foundation: f.source_foundation,
        target_foundation: g.target_foundation,
        source_claim: f.source_claim.clone(),
        target_claim: g.target_claim.clone(),
        proposition_hash: f.proposition_hash,
        source_witness: f.source_witness.clone(),
        target_witness: g.target_witness.clone(),
        translation_witness: composed_witness_id.clone(),
        preserved_assumptions: union_assumptions,
        effective_axioms: combined_axioms.clone(),
        translation_map_digest: composed_map_digest,
    };

    Ok(ComposedTranslation {
        translation: composed_translation,
        composed_witness_id,
        composed_witness,
        composed_artifact_bytes: artifact_bytes,
        combined_axioms,
    })
}

/// Fail-closed `DegeneracyGate` guarding Cayley-Dickson off-shell zero-divisor
/// avoidance and `PTQ1_0` ternary quantization (`W = d * t, t in {-1, 0, +1}`)
/// error bounds using exact scaled integer arithmetic (basis points / micro-units)
/// for bit-precise verification across Kani, Verus, Lean 4, and Z3.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DegeneracyGate {
    /// Minimum required non-degenerate norm squared (must be strictly > 0).
    pub min_norm_sq: u64,
    /// Maximum tolerated absolute quantization residual in micro-units.
    pub max_quant_error_micro: u64,
    /// Minimum strictly positive ternary scale factor `d_g` in micro-units.
    pub min_scale_micro: u64,
}

impl DegeneracyGate {
    /// Check a candidate ternary quantized state `(norm_sq, scale_micro, residual_micro)`.
    ///
    /// For `PTQ1_0` (`W_ij = d_g * t_ij`, `t_ij in {-1, 0, +1}`), any exact weight
    /// clamped to `[-1.5 * d_g, +1.5 * d_g]` has nearest ternary residual bounded by
    /// `<= d_g / 2`. The gate rejects zero/sub-threshold norms (zero-divisor collapse),
    /// non-positive scales, or residuals exceeding either `max_quant_error_micro` or
    /// the theoretical half-step bound `scale_micro / 2`.
    pub const fn admit(
        &self,
        norm_sq: u64,
        scale_micro: u64,
        residual_micro: u64,
    ) -> Result<(), WitnessError> {
        if self.min_norm_sq == 0 || norm_sq < self.min_norm_sq {
            return Err(WitnessError::DegeneracyGateRejected {
                reason: "norm_sq below non-degenerate threshold",
            });
        }
        if self.min_scale_micro == 0 || scale_micro < self.min_scale_micro {
            return Err(WitnessError::DegeneracyGateRejected {
                reason: "ternary scale_micro below positive floor",
            });
        }
        let half_step = scale_micro / 2;
        if residual_micro > half_step {
            return Err(WitnessError::DegeneracyGateRejected {
                reason: "residual exceeds PTQ1_0 half-step bound d/2",
            });
        }
        if residual_micro > self.max_quant_error_micro {
            return Err(WitnessError::DegeneracyGateRejected {
                reason: "residual exceeds policy max_quant_error_micro",
            });
        }
        Ok(())
    }

    /// Exact integer quantization of a signed value `w_micro` against positive scale
    /// `scale_micro` into `t in {-1, 0, +1}`, returning `(t, abs_residual_micro)`.
    pub const fn quantize_ptq1_0(w_micro: i64, scale_micro: u64) -> Option<(i8, u64)> {
        if scale_micro == 0 {
            return None;
        }
        let half = (scale_micro / 2) as i128;
        let d = scale_micro as i128;
        let w = w_micro as i128;
        let (t, recon): (i8, i128) = if w > half {
            (1, d)
        } else if w < -half {
            (-1, -d)
        } else {
            (0, 0)
        };
        let err = (w - recon).unsigned_abs();
        if err > u64::MAX as u128 {
            return None;
        }
        Some((t, err as u64))
    }
}
