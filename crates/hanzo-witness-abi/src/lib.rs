//! `hanzo-witness-abi` — Universal Multi-Prover Witness ABI & Goguen–Burstall
//! Logical Institution Composition (HIP-1519).
//!
//! Core architectural principle: **"Unify witnesses, not foundational logics."**
//!
//! Each of the 16 supported verification systems operates in its own logical
//! institution `I = (Sign, Sen, Mod, |=)`. Cross-prover interoperability happens
//! strictly through signed, content-addressed `Witness` records and explicit
//! witness-carrying `InstitutionTranslation` maps that fail closed on silent
//! axiom escalation, dropped assumptions, proposition drift, or tampered
//! artifacts.

pub mod harnesses;
pub mod institution;
pub mod sha256;
pub mod types;

pub use institution::{
    compose_witnesses, verify_translation, verify_witness, Axiom, AxiomPolicy, AxiomProfile,
    ComposedTranslation, ComposerIdentity, DegeneracyGate, Institution, InstitutionTranslation,
    WitnessError, WitnessRegistry,
};
pub use sha256::{encode_hex, hmac_sha256, sha256, Sha256};
pub use types::{
    ArtifactId, AssumptionId, ClaimId, CommitId, Digest, FoundationId, PriorityTier, SemanticsId,
    Signature, VerifierId, Witness, WitnessId,
};
