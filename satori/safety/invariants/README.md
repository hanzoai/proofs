# Safety — Formal Invariants (`satori/safety/invariants`)

Formal specifications of system invariants `I(S_t)` over the Intelligence
Transition System `S_t = (M_t, L_t, H_t, V_t)` and external Kai acceptance
boundaries (Spec §28–31, Campaign 14).

## Linked Machine-Checked Proofs
- `lean/Satori/WitnessEncoding.lean` (`Invariant`, `conditional_invariant_preservation`,
  `verifier_immutability_separation`, `anti_self_relaxation`)
- `satori/safety/transitions/invariant_preservation.smt2`
