# Intelligence — Verified Recursive Evolution (`satori/intelligence/evolution`)

Formal models of candidate representation evolution `c = (A, E, D, W, P)`
evaluated on the 10-objective Pareto frontier with hard non-tradable safety
and proof constraints (Spec §17–18, §23 EvolutionBench, Campaign 15).

## Verified Artifacts
- `network_substrate_evolution.smt2` (`z3-5.5.0-verified`, paired with `lean/Satori/NetworkEvolution.lean`):
  zero-loss multi-hop representation substrate upgrades via certified natural transformations.
- `epistemic_inhabitation_and_society.smt2` (`z3-5.5.0-verified`, paired with `lean/Satori/ArtificialSociety.lean`):
  epistemic inhabitation & valid back-translation, superadditive emergent collective
  epistemology, and stratified self-bootstrapping symbolic packet soundness & fail-closed lock.
