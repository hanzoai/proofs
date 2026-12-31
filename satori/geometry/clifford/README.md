# Geometry — Clifford Algebras (`satori/geometry/clifford`)

Candidate geometric representation family `Cl(p, q, r)` (Spec §3, Campaign 01).

## Mandatory Property Audit Matrix (Spec §3)
1. Admissible objects & morphisms: multivectors and versor / Pin / Spin actions.
2. Composition & identity: associative geometric product `ab = a·b + a∧b`.
3. Invertibility: non-null blades (`v^2 ≠ 0`) invertible; null blades (`v^2 = 0`) non-invertible.
4. Associativity: associative for all signatures `(p, q, r)`.
5. Zero divisors & degeneracies: idempotents `(1 ± e)/2` when `e^2 = +1`, nilpotents when `r > 0`.
6. Computational complexity: `O(2^(p+q+r))` dense multivector storage; sparse blade subalgebras required for scaling.

*Status:* Open formalization obligation (Lean 4 / Cubical Agda targets queued in dependency graph).
