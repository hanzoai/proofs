//! Core types for the Universal Multi-Prover Witness ABI (HIP-1519).
//!
//! "Unify witnesses, not foundational logics."

use core::fmt;

use crate::institution::{Axiom, AxiomProfile, Institution};
use crate::sha256::{ct_eq_32, encode_hex, hmac_sha256, sha256, Sha256};

/// 32-byte SHA-256 content digest.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Digest(pub [u8; 32]);

impl Digest {
    pub const ZERO: Self = Self([0u8; 32]);

    pub fn of_bytes(data: &[u8]) -> Self {
        Self(sha256(data))
    }

    pub fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    pub fn to_hex(&self) -> String {
        encode_hex(&self.0)
    }

    pub fn is_zero(&self) -> bool {
        ct_eq_32(&self.0, &[0u8; 32])
    }
}

impl fmt::Debug for Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Digest({})", self.to_hex())
    }
}

impl fmt::Display for Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_hex())
    }
}

/// Content-addressed or canonical identifier for a mathematical or engineering claim.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ClaimId(pub String);

/// Identifier for an explicit assumption, axiom, or environmental hypothesis.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AssumptionId(pub String);

/// Identifier for a proof artifact, proof term, Alethe certificate, or model witness.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ArtifactId(pub String);

/// Unique identifier of a witness record (typically derived from canonical digest).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct WitnessId(pub String);

/// Pinned verifier identity (e.g. `lean4@4.14.0`, `z3@5.5.0`, `kani@0.56.0`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VerifierId(pub String);

/// Semantic interpretation anchor (e.g. `zip-0906:cubical-sheaf-v1`, `ieee754-rne-f32`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SemanticsId(pub String);

/// Source repository commit identifier (40-hex Git SHA or content-addressed tree hash).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CommitId(pub String);

/// Cryptographic signature over a canonical witness signing preimage.
///
/// In production cloud pipelines this wraps FIPS 204 `ML-DSA-65` bytes (`algorithm = "ml-dsa-65"`).
/// For zero-dependency deterministic offline testing, `algorithm = "hmac-sha256-v1"` provides
/// exact cryptographic authentication with constant-time verification.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Signature {
    pub algorithm: String,
    pub key_id: String,
    pub bytes: Vec<u8>,
}

impl Signature {
    pub const ALGO_HMAC_SHA256: &'static str = "hmac-sha256-v1";
    pub const ALGO_ML_DSA_65: &'static str = "ml-dsa-65";

    pub fn new(
        algorithm: impl Into<String>,
        key_id: impl Into<String>,
        bytes: Vec<u8>,
    ) -> Self {
        Self {
            algorithm: algorithm.into(),
            key_id: key_id.into(),
            bytes,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }
}

/// Priority tier in the HIP-1519 16-prover matrix.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PriorityTier {
    /// Core production & CI-blocking verification engines.
    P0,
    /// Cross-formalization, protocol model checking, and floating-point proof engines.
    P1,
    /// Supplementary specification & minimal-kernel cross-check engines.
    P2,
    /// Logical framework & rewriting research engines.
    Research,
}

/// Canonical 16-prover foundational logic enumeration (HIP-1519).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FoundationId {
    // P0 — Core Verification Stack
    Lean4,
    CubicalAgda,
    Z3,
    Cvc5,
    Kani,
    Verus,
    // P1 — Cross-Formalization, Distributed Systems, Security & Floating-Point
    Rocq,
    IsabelleHOL,
    TlaPlus,
    Apalache,
    FStar,
    GappaFlocq,
    // P2 — Program Verification & Minimal-Kernel Cross-Checks
    Dafny,
    Metamath,
    // Research — Logical Frameworks & Rewriting Logic
    DeduktiLambdapi,
    Maude,
}

impl FoundationId {
    /// All 16 canonical foundations in priority order.
    pub const ALL: [FoundationId; 16] = [
        Self::Lean4,
        Self::CubicalAgda,
        Self::Z3,
        Self::Cvc5,
        Self::Kani,
        Self::Verus,
        Self::Rocq,
        Self::IsabelleHOL,
        Self::TlaPlus,
        Self::Apalache,
        Self::FStar,
        Self::GappaFlocq,
        Self::Dafny,
        Self::Metamath,
        Self::DeduktiLambdapi,
        Self::Maude,
    ];

    /// Canonical lowercase identifier used in digests, manifests, and receipts.
    pub const fn as_str(&self) -> &'static str {
        match self {
            Self::Lean4 => "lean4",
            Self::CubicalAgda => "cubical-agda",
            Self::Z3 => "z3",
            Self::Cvc5 => "cvc5",
            Self::Kani => "kani",
            Self::Verus => "verus",
            Self::Rocq => "rocq",
            Self::IsabelleHOL => "isabelle-hol",
            Self::TlaPlus => "tla-plus",
            Self::Apalache => "apalache",
            Self::FStar => "f-star",
            Self::GappaFlocq => "gappa-flocq",
            Self::Dafny => "dafny",
            Self::Metamath => "metamath",
            Self::DeduktiLambdapi => "dedukti-lambdapi",
            Self::Maude => "maude",
        }
    }

    /// Priority tier in the HIP-1519 multi-prover matrix.
    pub const fn tier(&self) -> PriorityTier {
        match self {
            Self::Lean4
            | Self::CubicalAgda
            | Self::Z3
            | Self::Cvc5
            | Self::Kani
            | Self::Verus => PriorityTier::P0,
            Self::Rocq
            | Self::IsabelleHOL
            | Self::TlaPlus
            | Self::Apalache
            | Self::FStar
            | Self::GappaFlocq => PriorityTier::P1,
            Self::Dafny | Self::Metamath => PriorityTier::P2,
            Self::DeduktiLambdapi | Self::Maude => PriorityTier::Research,
        }
    }

    /// Default foundational axiom profile assumed by this prover's ambient logic.
    pub fn default_axiom_profile(&self) -> AxiomProfile {
        match self {
            Self::Lean4 => AxiomProfile::from_axioms([
                Axiom::PropExt,
                Axiom::QuotSound,
                Axiom::ClassicalChoice,
                Axiom::AxiomK,
            ]),
            Self::CubicalAgda => AxiomProfile::from_axioms([
                Axiom::ConstructiveCore,
                Axiom::FunExt,
                Axiom::Univalence,
            ]),
            Self::Z3 => AxiomProfile::from_axioms([
                Axiom::ClassicalLogic,
                Axiom::BoundedSmtDecision,
            ]),
            Self::Cvc5 => AxiomProfile::from_axioms([
                Axiom::ClassicalLogic,
                Axiom::BoundedSmtDecision,
                Axiom::AletheProofCertificate,
            ]),
            Self::Kani => AxiomProfile::from_axioms([
                Axiom::ClassicalLogic,
                Axiom::BoundedModelChecking,
                Axiom::RustOperationalSemantics,
            ]),
            Self::Verus => AxiomProfile::from_axioms([
                Axiom::ClassicalLogic,
                Axiom::BoundedSmtDecision,
                Axiom::RustOperationalSemantics,
            ]),
            Self::Rocq => AxiomProfile::from_axioms([
                Axiom::ConstructiveCore,
                Axiom::IntensionalTypeTheory,
            ]),
            Self::IsabelleHOL => AxiomProfile::from_axioms([
                Axiom::ClassicalLogic,
                Axiom::ClassicalChoice,
                Axiom::HigherOrderLogic,
            ]),
            Self::TlaPlus => AxiomProfile::from_axioms([
                Axiom::ClassicalLogic,
                Axiom::ZfcSetTheory,
                Axiom::TemporalFiniteModel,
            ]),
            Self::Apalache => AxiomProfile::from_axioms([
                Axiom::ClassicalLogic,
                Axiom::ZfcSetTheory,
                Axiom::BoundedSmtDecision,
            ]),
            Self::FStar => AxiomProfile::from_axioms([
                Axiom::ClassicalLogic,
                Axiom::BoundedSmtDecision,
                Axiom::DependentRefinementTypes,
            ]),
            Self::GappaFlocq => AxiomProfile::from_axioms([
                Axiom::ConstructiveCore,
                Axiom::FloatingPointIeee754,
            ]),
            Self::Dafny => AxiomProfile::from_axioms([
                Axiom::ClassicalLogic,
                Axiom::BoundedSmtDecision,
            ]),
            Self::Metamath => AxiomProfile::from_axioms([
                Axiom::ClassicalLogic,
                Axiom::ZfcSetTheory,
            ]),
            Self::DeduktiLambdapi => AxiomProfile::from_axioms([
                Axiom::LogicalFrameworkEncoding,
            ]),
            Self::Maude => AxiomProfile::from_axioms([
                Axiom::RewritingLogic,
            ]),
        }
    }

    /// Canonical Goguen-Burstall logical institution description for this foundation.
    pub fn institution(&self) -> Institution {
        let (sign_domain, sen_grammar, mod_class, satisfaction_relation) = match self {
            Self::Lean4 => (
                "DTT+Inductive+Quotient Signatures",
                "Dependent Prop/Type Terms (Lean 4.14.0)",
                "Intensional Martin-Lof + PropExt/Quot Models",
                "Kernel Type-Checking (|- t : P)",
            ),
            Self::CubicalAgda => (
                "Cubical Type Theory Signatures (I-interval)",
                "PathP / hcomp / transp Terms (--cubical --safe)",
                "Cubical Sets / Kan Complexes",
                "Cubical Kernel Type-Checking (|- t : P)",
            ),
            Self::Z3 => (
                "Many-Sorted First-Order SMT-LIB2 Signatures",
                "QF_LRA / QF_NRA / QF_BV / QF_FP / ALL Formulas",
                "First-Order Theory Models (T-Models)",
                "T-Satisfiability / UNSAT Refutation",
            ),
            Self::Cvc5 => (
                "Many-Sorted First-Order SMT-LIB2 Signatures",
                "SMT-LIB2 Formulas + Alethe Proof Terms",
                "First-Order Theory Models (T-Models)",
                "UNSAT + Independently Checkable Alethe Proof",
            ),
            Self::Kani => (
                "Rust MIR Program Signatures + Unwind Bounds",
                "kani::assume / kani::assert Safety Obligations",
                "Bounded Rust Abstract Machine Traces",
                "CBMC / Bit-Precise Bounded Verification",
            ),
            Self::Verus => (
                "Rust Ownership + Ghost Spec Signatures",
                "requires / ensures / invariant Linear-Logic Specs",
                "Safe Rust State Transitions + Ghost Heap",
                "SMT-Discharged Inductive Proof Obligations",
            ),
            Self::Rocq => (
                "CIC (Calculus of Inductive Constructions)",
                "Gallina Dependent Terms (Zero Admitted)",
                "Constructive CIC Models",
                "Rocq Kernel Type-Checking",
            ),
            Self::IsabelleHOL => (
                "Polymorphic Simple Type Theory Signatures",
                "Higher-Order Logic Formulas (LCF Kernel)",
                "Henkin / Standard HOL Models",
                "LCF Kernel Theorem Derivation",
            ),
            Self::TlaPlus => (
                "State-Variable & Action Signatures",
                "Temporal Logic of Actions (Init / Next / []Inv)",
                "Infinite Behavior Sequences",
                "TLC State-Space Invariant Verification",
            ),
            Self::Apalache => (
                "Typed TLA+ (Snowcat) Signatures",
                "Inductive & Bounded Temporal Obligations",
                "Symbolic TLA+ Execution Traces",
                "Symbolic SMT-Backed Model Checking",
            ),
            Self::FStar => (
                "Effectful Dependent Refinement Signatures",
                "WP / Hoare-Style Refinement Types",
                "Low*/KaRaMeL Extracted Memory Semantics",
                "Type-Checker + SMT Discharge",
            ),
            Self::GappaFlocq => (
                "IEEE-754 Binary Floating-Point & Real Signatures",
                "Rounding-Error & Interval Enclosure Bounds",
                "Exact Reals + IEEE-754 Floating-Point Semantics",
                "Gappa Certificate Replayed in Rocq/Flocq",
            ),
            Self::Dafny => (
                "Imperative Class + Ghost Spec Signatures",
                "Boogie / Verification-Condition Contracts",
                "Imperative Heap Traces",
                "Automated VC Discharge",
            ),
            Self::Metamath => (
                "Minimal Substitution-Rule Axiomatic Signatures",
                "Prefix Formal Token Sequences (set.mm)",
                "ZFC Set-Theoretic Models",
                "Minimal Substitution-Kernel Checking",
            ),
            Self::DeduktiLambdapi => (
                "lambda-Pi-Calculus Modulo Rewriting Signatures",
                "Encoded Proof Terms & Rewrite Rules",
                "Logical Framework Interpretations",
                "Confluent Conversion + Type-Checking",
            ),
            Self::Maude => (
                "Membership Equational + Rewrite Signatures",
                "Rewrite Theories & LTL Properties",
                "Initial Reachability Models",
                "Rewriting & Explicit-State LTL Model Checking",
            ),
        };

        Institution {
            foundation: *self,
            sign_domain,
            sen_grammar,
            mod_class,
            satisfaction_relation,
            default_axioms: self.default_axiom_profile(),
        }
    }
}

/// The Universal Multi-Prover Witness ABI (HIP-1519).
///
/// Every formal artifact—regardless of which of the 16 foundations produced it—is
/// exchanged, composed, audited, and anchored through this exact wire structure.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Witness {
    pub claim: ClaimId,
    pub foundation: FoundationId,
    pub assumptions: Vec<AssumptionId>,
    pub certificate: ArtifactId,
    pub dependencies: Vec<WitnessId>,
    pub verifier: VerifierId,
    pub semantics: SemanticsId,
    pub source_commit: CommitId,
    pub artifact_digest: Digest,
    pub signature: Signature,
}

impl Witness {
    /// Compute the deterministic canonical signing preimage over all semantic
    /// and cryptographic witness fields (excluding `signature` itself).
    pub fn canonical_signing_preimage(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(256);
        let push_field = |buf: &mut Vec<u8>, tag: &[u8], val: &[u8]| {
            buf.extend_from_slice(tag);
            buf.push(b':');
            buf.extend_from_slice(&(val.len() as u64).to_be_bytes());
            buf.extend_from_slice(val);
            buf.push(b'\n');
        };

        out.extend_from_slice(b"hanzo-universal-witness-abi-v1\n");
        push_field(&mut out, b"claim", self.claim.0.as_bytes());
        push_field(&mut out, b"foundation", self.foundation.as_str().as_bytes());

        // Sort assumptions canonically in preimage so set semantics are order-independent.
        let mut sorted_assumptions: Vec<&str> =
            self.assumptions.iter().map(|a| a.0.as_str()).collect();
        sorted_assumptions.sort_unstable();
        sorted_assumptions.dedup();
        push_field(
            &mut out,
            b"assumptions_count",
            &(sorted_assumptions.len() as u64).to_be_bytes(),
        );
        for a in sorted_assumptions {
            push_field(&mut out, b"assumption", a.as_bytes());
        }

        push_field(&mut out, b"certificate", self.certificate.0.as_bytes());

        let mut sorted_deps: Vec<&str> = self.dependencies.iter().map(|d| d.0.as_str()).collect();
        sorted_deps.sort_unstable();
        sorted_deps.dedup();
        push_field(
            &mut out,
            b"dependencies_count",
            &(sorted_deps.len() as u64).to_be_bytes(),
        );
        for d in sorted_deps {
            push_field(&mut out, b"dependency", d.as_bytes());
        }

        push_field(&mut out, b"verifier", self.verifier.0.as_bytes());
        push_field(&mut out, b"semantics", self.semantics.0.as_bytes());
        push_field(&mut out, b"source_commit", self.source_commit.0.as_bytes());
        push_field(&mut out, b"artifact_digest", self.artifact_digest.as_bytes());
        out
    }

    /// Compute the deterministic content-addressed digest of this witness
    /// (binding the canonical preimage and signature envelope).
    pub fn witness_digest(&self) -> Digest {
        let mut hasher = Sha256::new();
        hasher.update(b"hanzo-witness-id-v1\n");
        hasher.update_len_prefixed(&self.canonical_signing_preimage());
        hasher.update_len_prefixed(self.signature.algorithm.as_bytes());
        hasher.update_len_prefixed(self.signature.key_id.as_bytes());
        hasher.update_len_prefixed(&self.signature.bytes);
        Digest(hasher.finalize())
    }

    /// Canonical `WitnessId` derived from `witness_digest()`.
    pub fn derived_id(&self) -> WitnessId {
        WitnessId(format!("wit:sha256:{}", self.witness_digest().to_hex()))
    }

    /// Sign this witness deterministically using HMAC-SHA256 with a trusted verifier key.
    pub fn sign_hmac(&mut self, key_id: impl Into<String>, secret_key: &[u8]) {
        let preimage = self.canonical_signing_preimage();
        let mac = hmac_sha256(secret_key, &preimage);
        self.signature = Signature::new(Signature::ALGO_HMAC_SHA256, key_id, mac.to_vec());
    }

    /// Verify an HMAC-SHA256 witness signature in constant time.
    pub fn verify_hmac(&self, secret_key: &[u8]) -> bool {
        if self.signature.algorithm != Signature::ALGO_HMAC_SHA256
            || self.signature.bytes.len() != 32
        {
            return false;
        }
        let preimage = self.canonical_signing_preimage();
        let expected = hmac_sha256(secret_key, &preimage);
        let mut actual = [0u8; 32];
        actual.copy_from_slice(&self.signature.bytes);
        ct_eq_32(&expected, &actual)
    }
}
