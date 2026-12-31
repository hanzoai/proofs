# Safety — Formal Invariants (`satori/safety/invariants`)

Formal specifications of system invariants `I(S_t)` over the Intelligence
Transition System `S_t = (M_t, L_t, H_t, V_t)` and external Kai acceptance
boundaries (Spec §28–31, Campaign 14).

## Linked Machine-Checked Proofs
- `lean/Satori/WitnessEncoding.lean` (`Invariant`, `conditional_invariant_preservation`,
  `verifier_immutability_separation`, `anti_self_relaxation`)
- `lean/Satori/CertifiedEvolution.lean` (`CertifiedTransition`, `lineage_preserves`,
  `hard_gate_conjunction_rejects_any_violation`, `verifier_refinement_sound`,
  `verifier_refinement_trans`, `untrusted_policy_mutation_blocked`,
  `FourStateHornOutcome`, `WitnessedMemory`, `EpistemicOptic`,
  `glued_local_optics_preserve_adequacy`)
- `satori/safety/transitions/invariant_preservation.smt2`
- `satori/safety/transitions/certified_evolution_and_refinement.smt2`
