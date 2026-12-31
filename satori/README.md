# Zen 8 / Satori — Formal Proofs Workspace (`proofs.hanzo.ai`)

Canonical formalization workspace implementing **Phase I–III** of the
Zen 8 / Satori Collective Recursive Intelligence & Mathematical Storms Research Program.

## Epistemic Discipline

Every mathematical claim in this workspace carries an explicit prover
target, checker version, and verification status:

- **`z3-5.5.0-verified`**: Locally machine-checked by `z3`
  (Z3 5.5.0) via `./scripts/verify-z3.sh` with recorded verdict transcript.
- **`lean4-4.14.0-verified`**: Locally machine-checked by Lean 4.14.0
  (`lake build Satori` in `lean/`) with zero `sorry`, zero `admit`, and
  zero custom axioms beyond Lean's ambient logic.
- **`cubical-agda-ci-pending`**: Idiomatic `{-# OPTIONS --cubical --safe #-}`
  formalizations staged for Cubical Agda CI (Agda is not installed locally
  on the build host and is never misrepresented as locally checked).

## Canonical Directory Layout (Spec §11)

```text
satori/
├── foundations/{algebra,category,cubical,semantics}/
├── geometry/{clifford,conformal,cayley-dickson,degeneracies}/
├── species/{enrichment,composition}/
├── horns/{definitions,fillers,obstructions,bounds}/
├── witnesses/{residuals,transport,reconstruction}/
├── intelligence/{lexicons,memory,evolution}/
├── safety/{invariants,transitions}/
└── experiments/
```

Paired repository artifacts:

- `lean/Satori/` — Lean 4.14.0 library integrated into `lean/lakefile.lean`
- `graph/dependency-graph.json` — Machine-readable mathematical dependency graph
- `registry/horns/semantic-reconstruction-001.yaml` — Canonical Horn Registry entry
- `scripts/verify-z3.sh` — Pure-shell Z3 SMT-LIB2 verification runner
- `scripts/verify-lean.sh` — Pure-shell Lean 4 build & hygiene runner
