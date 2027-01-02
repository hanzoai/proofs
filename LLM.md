# proofs

## Adding a Lean module

- Add the root to `lean/lakefile.lean`. CI fails on a source module that has no `.olean`.
- Add a `MODULE_METADATA` entry in `site/scripts/generate-proofs.mjs`. The site prebuild throws on a module without one.
- `lean/vacuity.py --strict` is a CI gate. It flags a statement that ends in `True`, restates a hypothesis, or has the shape `∃ x, … = x`, and any `sorry`, `admit` or `axiom` outside comments. State uniqueness as two parts: the explicit witness satisfies the predicate, and any two solutions are equal.
- `scripts/verify-lean.sh` audits every public theorem of `lean/Satori/` and requires the symbols named in `manifest/away_theorems.yaml` to equal the audited set in both directions. A new Satori theorem must be named there, under a result or under `supporting_symbols`, and the two counts in the `prover` block must match. Each theorem must sit directly in the namespace `Satori.<file name>`.
- `scripts/verify-z3.sh` takes its files and per-file counts from two arrays that must stay aligned, and its total must equal `z3_obligations_verified` in the manifest. Labels are `CHECK_<n>_<NAME>_EXPECT_UNSAT|SAT`, numbered from 1 in order, one `(echo ...)` and one `(check-sat)` per obligation on their own lines.
- CI runs both scripts, the second with a checksum-pinned Z3 build. The SMT files are hand-encoded finite fragments, not a check of the Lean proofs. The scripts and the receipts in `satori/experiments/` cover the Satori library only.
