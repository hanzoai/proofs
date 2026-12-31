# Horns — Obstructions Taxonomy (`satori/horns/obstructions`)

Failure to fill a horn is a **first-class scientific outcome** (Spec §8).

## Formal Obstruction Taxonomy
1. **Information loss / Non-injectivity**: Verified in
   `lean/Satori/WitnessEncoding.lean#lossy_non_injectivity_obstruction` and
   `satori/witnesses/reconstruction/witness_retraction.smt2#CHECK_4`.
2. **Algebraic degeneracy**: Verified in
   `lean/Satori/CayleyDickson.lean#sedenion_zero_divisor_obstruction` and
   `satori/geometry/cayley-dickson/sedenion_zero_divisor.smt2#CHECK_2`.
3. **Incompatible semantic constraints**: Verified in
   `lean/Satori/HornDescent.lean#incompatible_constraint_obstruction` and
   `satori/horns/fillers/finite_horn_filler_and_obstruction.smt2#CHECK_4`.
4. **Sheaf / Cech descent overlap mismatch**: Verified in
   `lean/Satori/HornDescent.lean#descent_overlap_obstruction` and
   `satori/witnesses/transport/federated_descent_gluing.smt2#CHECK_4`.
5. **Pushout knowledge-edit conflict**: Verified in
   `lean/Satori/CategoryTopology.lean#pushout_conflict_obstruction` and
   `satori/horns/obstructions/hopf_twisted_cocycle_and_pushout.smt2#CHECK_3`.
6. **Topological / Hopf twisted-cocycle obstruction (Campaign 05)**: Verified in
   `lean/Satori/CategoryTopology.lean#twisted_bundle_global_section_obstruction` and
   `satori/horns/obstructions/hopf_twisted_cocycle_and_pushout.smt2#CHECK_5`.
7. **Split-signature Witt null-cone degeneracy (Campaign 06)**: Verified in
   `lean/Satori/CategoryTopology.lean#witt_isotropic_null_vector_exists` and
   `satori/horns/obstructions/hopf_twisted_cocycle_and_pushout.smt2#CHECK_6`.
8. **Insufficient witnesses**, **computational intractability**, and
   **undecidability**: Open research obligations tracked in
   `graph/dependency-graph.json`.
