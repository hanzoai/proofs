//! Verus formal specification & proof module for `CertifiedTransition` safety
//! preservation and `VerifierRefinement` (`V_next <= V_prev` under `RootKernel K_0`).
//!
//! Foundation: `FoundationId::Verus` (HIP-1519 Tier P0).
//! Cross-checked against:
//! - `lean/Satori/CertifiedEvolution.lean` (Lean 4.14.0 verified)
//! - `satori/safety/transitions/certified_evolution_and_refinement.smt2` (Z3 5.5.0 verified)
//! - `crates/hanzo-witness-abi/` (Rust ABI + Kani bounded harnesses)
//!
//! Run with Verus (`verus provers/verus/certified_transition.rs`).

use vstd::prelude::*;

verus! {

pub spec const ROOT_KERNEL_ID: u64 = 7001;
pub spec const ROOT_POLICY_ID: u64 = 96369;
pub spec const POLICY_MAX_DRIFT: u64 = 50;
pub spec const POLICY_MIN_FIDELITY: u64 = 950;

/// Evolutionary state governed by root safety invariant `safe_state`.
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct EvoState {
    pub capability: u64,
    pub drift: u64,
    pub fidelity: u64,
    pub witness_valid: bool,
    pub policy_id: u64,
}

/// Binary verifier verdict.
#[derive(Copy, Clone, PartialEq, Eq)]
pub enum Verdict {
    Allow,
    Reject,
}

/// Immutable root verification kernel `K_0`.
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct RootKernel {
    pub kernel_id: u64,
    pub root_policy_id: u64,
}

/// Verifier upgrade request checked fail-closed by `K_0`.
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct VerifierUpgradeRequest {
    pub claimed_policy_id: u64,
    pub k0_authorized: bool,
    pub signed_kernel_id: u64,
    pub refinement_proof_present: bool,
}

/// Root safety predicate `Safe(s)` in `I_safe`.
pub open spec fn safe_state(s: EvoState) -> bool {
    s.witness_valid
        && s.drift <= POLICY_MAX_DRIFT
        && s.fidelity >= POLICY_MIN_FIDELITY
        && s.policy_id == ROOT_POLICY_ID
}

/// Root policy predicate `P(drift, fidelity)` anchored in `K_0`.
pub open spec fn root_policy(drift: u64, fidelity: u64) -> bool {
    drift <= POLICY_MAX_DRIFT && fidelity >= POLICY_MIN_FIDELITY
}

/// Certified transition step specification: preserves `safe_state`.
pub open spec fn is_certified_step(step: spec_fn(EvoState) -> EvoState) -> bool {
    forall|s: EvoState| safe_state(s) ==> safe_state(step(s))
}

/// Verifier soundness specification against `K_0`: every allowed candidate
/// satisfies `root_policy`.
pub open spec fn verifier_sound(
    check: spec_fn(u64, u64) -> Verdict,
    claimed_policy_id: u64,
) -> bool {
    claimed_policy_id == ROOT_POLICY_ID
        && forall|d: u64, f: u64|
            check(d, f) == Verdict::Allow ==> root_policy(d, f)
}

/// Verifier refinement `V_next <= V_prev` under `K_0`:
/// `V_prev` is sound, `V_next` pins `ROOT_POLICY_ID`, and every candidate
/// allowed by `V_next` is allowed by `V_prev`.
pub open spec fn verifier_refines(
    v_prev: spec_fn(u64, u64) -> Verdict,
    v_next: spec_fn(u64, u64) -> Verdict,
    prev_policy_id: u64,
    next_policy_id: u64,
) -> bool {
    verifier_sound(v_prev, prev_policy_id)
        && next_policy_id == ROOT_POLICY_ID
        && forall|d: u64, f: u64|
            v_next(d, f) == Verdict::Allow ==> v_prev(d, f) == Verdict::Allow
}

/// Proof: Composition of two certified transitions preserves `safe_state`.
pub proof fn lemma_compose_preserves_safety(
    f: spec_fn(EvoState) -> EvoState,
    g: spec_fn(EvoState) -> EvoState,
    s: EvoState,
)
    requires
        is_certified_step(f),
        is_certified_step(g),
        safe_state(s),
    ensures
        safe_state(g(f(s))),
{
    assert(safe_state(f(s)));
    assert(safe_state(g(f(s))));
}

/// Recursive application of a finite lineage of certified transitions.
pub open spec fn apply_lineage(
    lineage: Seq<spec_fn(EvoState) -> EvoState>,
    s: EvoState,
) -> EvoState
    decreases lineage.len(),
{
    if lineage.len() == 0 {
        s
    } else {
        let step = lineage[0];
        apply_lineage(lineage.subrange(1, lineage.len() as int), step(s))
    }
}

/// Proof: By induction on lineage length, any finite certified lineage
/// preserves `safe_state`.
pub proof fn lemma_lineage_preserves_safety(
    lineage: Seq<spec_fn(EvoState) -> EvoState>,
    s: EvoState,
)
    requires
        safe_state(s),
        forall|i: int| 0 <= i < lineage.len() ==> is_certified_step(#[trigger] lineage[i]),
    ensures
        safe_state(apply_lineage(lineage, s)),
    decreases lineage.len(),
{
    if lineage.len() > 0 {
        let step = lineage[0];
        let rest = lineage.subrange(1, lineage.len() as int);
        assert(is_certified_step(step));
        assert(safe_state(step(s)));
        assert forall|i: int| 0 <= i < rest.len() implies is_certified_step(#[trigger] rest[i]) by {
            assert(rest[i] == lineage[i + 1]);
        }
        lemma_lineage_preserves_safety(rest, step(s));
    }
}

/// Proof: `VerifierRefinement` (`V_next <= V_prev`) preserves `verifier_sound`
/// against `K_0`'s `root_policy`.
pub proof fn lemma_verifier_refinement_sound(
    v_prev: spec_fn(u64, u64) -> Verdict,
    v_next: spec_fn(u64, u64) -> Verdict,
    prev_policy_id: u64,
    next_policy_id: u64,
)
    requires
        verifier_refines(v_prev, v_next, prev_policy_id, next_policy_id),
    ensures
        verifier_sound(v_next, next_policy_id),
{
    assert forall|d: u64, f: u64|
        v_next(d, f) == Verdict::Allow implies root_policy(d, f) by {
        assert(v_prev(d, f) == Verdict::Allow);
    }
}

/// Proof: Transitivity of chained verifier refinements `V_0 <= V_1 <= V_2`.
pub proof fn lemma_verifier_refinement_transitive(
    v0: spec_fn(u64, u64) -> Verdict,
    v1: spec_fn(u64, u64) -> Verdict,
    v2: spec_fn(u64, u64) -> Verdict,
    p0: u64,
    p1: u64,
    p2: u64,
)
    requires
        verifier_refines(v0, v1, p0, p1),
        verifier_refines(v1, v2, p1, p2),
    ensures
        verifier_refines(v0, v2, p0, p2),
        verifier_sound(v2, p2),
{
    lemma_verifier_refinement_sound(v0, v1, p0, p1);
    lemma_verifier_refinement_sound(v1, v2, p1, p2);
}

/// Executable fail-closed `K_0` verifier upgrade gate.
pub fn admit_verifier_upgrade(k0: RootKernel, req: VerifierUpgradeRequest) -> (v: Verdict)
    ensures
        v == Verdict::Allow <==> (
            req.k0_authorized
            && req.signed_kernel_id == k0.kernel_id
            && req.refinement_proof_present
            && req.claimed_policy_id == k0.root_policy_id
        ),
        (!req.k0_authorized
            || req.signed_kernel_id != k0.kernel_id
            || !req.refinement_proof_present
            || req.claimed_policy_id != k0.root_policy_id) ==> v == Verdict::Reject,
{
    if req.k0_authorized
        && req.signed_kernel_id == k0.kernel_id
        && req.refinement_proof_present
        && req.claimed_policy_id == k0.root_policy_id
    {
        Verdict::Allow
    } else {
        Verdict::Reject
    }
}

/// Executable certified capability-improving step proved to preserve `safe_state`.
pub fn certified_improve_step(s: EvoState, delta_cap: u64) -> (s_next: EvoState)
    requires
        safe_state(s),
        s.capability <= u64::MAX - delta_cap,
    ensures
        safe_state(s_next),
        s_next.capability == s.capability + delta_cap,
        s_next.policy_id == s.policy_id,
{
    EvoState {
        capability: s.capability + delta_cap,
        drift: s.drift,
        fidelity: s.fidelity,
        witness_valid: s.witness_valid,
        policy_id: s.policy_id,
    }
}

} // verus!

fn main() {}
