# Foundations — Algebra (`satori/foundations/algebra`)

Canonical algebraic definitions for candidate representation substrates (Spec §3):
magmas, alternative algebras, composition algebras, Cayley–Dickson doubling,
and Clifford/exterior quadratic forms.

## Core Research Obligations
- Track exact algebraic law survival across doubling steps (commutativity,
  associativity, alternativity, power-associativity, norm multiplicativity).
- Never assume an algebraic law proved for `G_k` transfers to `G_{k+1}`.

## Linked Formalizations
- `lean/Satori/CayleyDickson.lean` (`CD`, `CDAlg`, `quat_mul_assoc`, `oct_not_associative`)
- `satori/geometry/cayley-dickson/sedenion_zero_divisor.smt2`
