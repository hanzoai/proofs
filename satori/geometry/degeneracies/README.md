# Geometry — Degeneracies & Zero Divisors (`satori/geometry/degeneracies`)

Systematic study of algebraic degeneracies, null cones, and zero-divisor
submanifolds across Clifford, Conformal, and Cayley–Dickson algebras (Spec §3, §5, §8).

## Machine-Checked Baseline Obstructions
- Sedenion zero-divisor obstruction `(e_3 + e_10)(e_6 - e_15) = 0` with
  `‖e_3 + e_10‖² = 2`, `‖e_6 - e_15‖² = 2`, proving loss of norm multiplicativity
  at dimension 16:
  - `lean/Satori/CayleyDickson.lean#sedenion_zero_divisor_obstruction`
  - `satori/geometry/cayley-dickson/sedenion_zero_divisor.smt2`
- Research obligation: characterize off-shell residual geometry around
  Cayley–Dickson zero-divisor cones (Campaign 03).
