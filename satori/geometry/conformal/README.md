# Geometry — Conformal Geometric Algebra (`satori/geometry/conformal`)

Conformal geometric algebras `Cl(p+1, q+1)` with null basis vectors `e_0, e_∞`
satisfying `e_0^2 = e_∞^2 = 0`, `e_0 · e_∞ = -1` (Spec §3, Campaign 01).

## Research Obligations
- Formalize round/flat blade representations and conformal versor transport.
- Benchmark CGA semantic embeddings paired with off-shell multivector residuals
  against conventional Euclidean embeddings in ResidualBench (Arms A–F).
- Formalize degeneracy handling near the point-at-infinity null cone.

## Verified Artifacts
- `hypergeometric_csg_sdf.smt2` (`z3-5.5.0-verified`, paired with `lean/Satori/HypergeometricCSG.lean`):
  exact CSG lattice & De Morgan laws, 100% lexicon membership preservation under
  union/intersection/difference, conformal ball containment equivalence, and a
  non-vacuous 2-ball lexicon union witness.
