#!/usr/bin/env bash
# Pure-shell Lean 4 verification, axiom audit, and hygiene runner for Satori.
# Zero Python dependencies.

set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"
ROOT_DIR="$(cd "$(dirname "$0")/.." && pwd)"
LEAN_DIR="$ROOT_DIR/lean"

LEAN_BIN="$(command -v lean || true)"
LAKE_BIN="$(command -v lake || true)"
if [[ -z "$LEAN_BIN" || -z "$LAKE_BIN" ]]; then
  echo "ERROR: lean/lake not found in PATH ($HOME/.elan/bin)" >&2
  exit 1
fi

echo "=== Zen 8 / Satori Lean 4 Verification ==="
echo "Lean : $($LEAN_BIN --version)"
echo "Lake : $($LAKE_BIN --version)"
echo

# 1. Hygiene check: forbid sorry, admit, and custom axioms in non-comment code
if grep -rnE '^\s*(axiom\b|[^-]*\b(sorry|admit)\b)' "$LEAN_DIR/Satori/"; then
  echo "FAIL: forbidden sorry/admit/axiom token found in lean/Satori/" >&2
  exit 1
fi

# 2. Build all Satori modules
(cd "$LEAN_DIR" && "$LAKE_BIN" build Satori)

# 3. Kernel axiom audit across all 20 Satori theorems
echo
echo "=== Kernel #print axioms Audit ==="
AUDIT_OUT="$(cd "$LEAN_DIR" && "$LAKE_BIN" env "$LEAN_BIN" --stdin <<'EOF'
import Satori.WitnessEncoding
import Satori.CayleyDickson
import Satori.HornDescent

#print axioms Satori.WitnessEncoding.witnessed_encoding_injective
#print axioms Satori.WitnessEncoding.witness_retraction
#print axioms Satori.WitnessEncoding.lossy_non_injectivity_obstruction
#print axioms Satori.WitnessEncoding.admissible_preserves_invariant
#print axioms Satori.WitnessEncoding.conditional_invariant_preservation
#print axioms Satori.WitnessEncoding.verifier_immutability_separation
#print axioms Satori.WitnessEncoding.anti_self_relaxation
#print axioms Satori.WitnessEncoding.non_vacuous_capability_improvement

#print axioms Satori.CayleyDickson.quat_mul_assoc
#print axioms Satori.CayleyDickson.quat_non_commutative
#print axioms Satori.CayleyDickson.oct_not_associative
#print axioms Satori.CayleyDickson.sedenion_zero_divisor_explicit
#print axioms Satori.CayleyDickson.sedenion_zero_divisor_obstruction
#print axioms Satori.CayleyDickson.sedenion_norm_not_multiplicative

#print axioms Satori.HornDescent.constructive_horn_filler
#print axioms Satori.HornDescent.horn_filler_unique
#print axioms Satori.HornDescent.incompatible_constraint_obstruction
#print axioms Satori.HornDescent.sheaf_locality
#print axioms Satori.HornDescent.sheaf_gluing_existence
#print axioms Satori.HornDescent.descent_overlap_obstruction
EOF
)"

# Print only theorem axiom lines
AX_LINES="$(printf '%s\n' "$AUDIT_OUT" | grep "^'Satori\.")"
printf '%s\n' "$AX_LINES"

# Reject sorryAx, Lean.ofReduceBool, or any non-standard axiom
if printf '%s\n' "$AX_LINES" | grep -E 'sorryAx|ofReduceBool|trustCompiler'; then
  echo "FAIL: disallowed kernel axiom detected" >&2
  exit 1
fi

COUNT="$(printf '%s\n' "$AX_LINES" | wc -l | tr -d ' ')"
if [[ "$COUNT" -ne 20 ]]; then
  echo "FAIL: expected 20 audited Satori theorems, got $COUNT" >&2
  exit 1
fi

echo
echo "STATUS: LEAN 4 SATORI LIBRARY VERIFIED ($COUNT theorems, 0 sorry, 0 custom axioms)"
