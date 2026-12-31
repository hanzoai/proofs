#!/usr/bin/env bash
# Pure-shell Z3 SMT-LIB2 verification runner for Zen 8 / Satori proofs.
# Zero Python dependencies. Exits non-zero if any proof fails or diverges
# from its expected unsat/sat check contract.

set -euo pipefail

ROOT_DIR="$(cd "$(dirname "$0")/.." && pwd)"
Z3_BIN="${Z3_BIN:-$(command -v z3 || true)}"

if [[ -z "$Z3_BIN" || ! -x "$Z3_BIN" ]]; then
  echo "ERROR: z3 binary not found in PATH (set Z3_BIN or install z3)" >&2
  exit 1
fi

Z3_VERSION="$("$Z3_BIN" --version)"
echo "=== Zen 8 / Satori Z3 SMT-LIB2 Verification ==="
echo "Binary : $(basename "$Z3_BIN")"
echo "Version: $Z3_VERSION"
echo

FILES=(
  "satori/witnesses/reconstruction/witness_retraction.smt2"
  "satori/geometry/cayley-dickson/sedenion_zero_divisor.smt2"
  "satori/horns/fillers/finite_horn_filler_and_obstruction.smt2"
  "satori/witnesses/transport/federated_descent_gluing.smt2"
  "satori/safety/transitions/invariant_preservation.smt2"
  "satori/intelligence/evolution/network_substrate_evolution.smt2"
  "satori/horns/obstructions/hopf_twisted_cocycle_and_pushout.smt2"
  "satori/geometry/conformal/hypergeometric_csg_sdf.smt2"
  "satori/intelligence/evolution/epistemic_inhabitation_and_society.smt2"
  "satori/safety/transitions/certified_evolution_and_refinement.smt2"
)

TOTAL_FILES=0
TOTAL_CHECKS=0
FAILED=0

for rel in "${FILES[@]}"; do
  full="$ROOT_DIR/$rel"
  if [[ ! -f "$full" ]]; then
    echo "FAIL: missing SMT-LIB2 file $rel" >&2
    FAILED=$((FAILED + 1))
    continue
  fi
  TOTAL_FILES=$((TOTAL_FILES + 1))
  echo "--- [$TOTAL_FILES/${#FILES[@]}] $rel ---"
  out="$("$Z3_BIN" "$full" 2>&1)" || {
    echo "$out"
    echo "FAIL: z3 exited non-zero on $rel" >&2
    FAILED=$((FAILED + 1))
    continue
  }
  echo "$out"

  if printf '%s\n' "$out" | grep -q '(error '; then
    echo "FAIL: z3 emitted an error on $rel" >&2
    FAILED=$((FAILED + 1))
    continue
  fi

  # Verify every labeled CHECK_*_EXPECT_(UNSAT|SAT) matches the immediately
  # following verdict line.
  expect=""
  while IFS= read -r line; do
    case "$line" in
      CHECK_*_EXPECT_UNSAT)
        expect="unsat"
        ;;
      CHECK_*_EXPECT_SAT)
        expect="sat"
        ;;
      unsat|sat|unknown)
        if [[ -n "$expect" ]]; then
          TOTAL_CHECKS=$((TOTAL_CHECKS + 1))
          if [[ "$line" != "$expect" ]]; then
            echo "FAIL: $rel expected $expect, got $line" >&2
            FAILED=$((FAILED + 1))
          fi
          expect=""
        fi
        ;;
    esac
  done <<< "$out"
  echo
done

echo "=== Summary ==="
echo "Files checked : $TOTAL_FILES"
echo "Obligations   : $TOTAL_CHECKS"
echo "Failures      : $FAILED"

if [[ "$FAILED" -ne 0 || "$TOTAL_CHECKS" -eq 0 ]]; then
  exit 1
fi
echo "STATUS: ALL Z3 PROOFS VERIFIED"
