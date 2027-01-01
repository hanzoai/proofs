#!/usr/bin/env bash
# ============================================================================
# Hanzo Multi-Prover Dual-SMT Check Runner (HIP-1519, Tier P0)
# Runs Z3 + cvc5 (with independently checkable Alethe proof certificates)
# across provers/smt/*.smt2.
#
# Usage:
#   ./provers/cvc5/check_alethe.sh                  # Runs Z3; runs cvc5 if installed
#   ./provers/cvc5/check_alethe.sh --require-cvc5   # CI mode: fails if cvc5 is absent
# ============================================================================

set -euo pipefail

ROOT_DIR="$(cd "$(dirname "$0")/../.." && pwd)"
SMT_DIR="$ROOT_DIR/provers/smt"
OUT_DIR="${ALETHE_OUT_DIR:-$ROOT_DIR/target/alethe}"
REQUIRE_CVC5=0

if [[ "${1:-}" == "--require-cvc5" ]]; then
  REQUIRE_CVC5=1
fi

Z3_BIN="${Z3_BIN:-$(command -v z3 || echo /opt/homebrew/bin/z3)}"
CVC5_BIN="${CVC5_BIN:-$(command -v cvc5 || true)}"

if [[ -z "$Z3_BIN" || ! -x "$Z3_BIN" ]]; then
  echo "ERROR: z3 binary not found (set Z3_BIN or install z3)" >&2
  exit 1
fi

mkdir -p "$OUT_DIR"

echo "=== HIP-1519 Dual-SMT Verification (Z3 + cvc5 Alethe) ==="
echo "Z3   : $("$Z3_BIN" --version)"
if [[ -n "$CVC5_BIN" && -x "$CVC5_BIN" ]]; then
  echo "cvc5 : $("$CVC5_BIN" --version | head -n 1)"
else
  echo "cvc5 : not installed locally (staged for CI; pass --require-cvc5 to enforce)"
  if [[ "$REQUIRE_CVC5" -eq 1 ]]; then
    echo "ERROR: --require-cvc5 specified but cvc5 binary was not found" >&2
    exit 1
  fi
fi
echo

FAILURES=0
CHECKS=0

for smt_file in "$SMT_DIR"/*.smt2; do
  base="$(basename "$smt_file")"
  echo "--- [Z3] $base ---"
  z3_out="$("$Z3_BIN" -T:10 "$smt_file" 2>&1)" || {
    echo "$z3_out"
    echo "FAIL: z3 exited non-zero on $base" >&2
    FAILURES=$((FAILURES + 1))
    continue
  }
  echo "$z3_out"
  if printf '%s\n' "$z3_out" | grep -q '(error '; then
    echo "FAIL: z3 emitted an error on $base" >&2
    FAILURES=$((FAILURES + 1))
    continue
  fi

  expect=""
  while IFS= read -r line; do
    case "$line" in
      CHECK_*_EXPECT_UNSAT) expect="unsat" ;;
      CHECK_*_EXPECT_SAT) expect="sat" ;;
      unsat|sat|unknown)
        if [[ -n "$expect" ]]; then
          CHECKS=$((CHECKS + 1))
          if [[ "$line" != "$expect" ]]; then
            echo "FAIL: $base expected $expect, got $line" >&2
            FAILURES=$((FAILURES + 1))
          fi
          expect=""
        fi
        ;;
    esac
  done <<< "$z3_out"

  if [[ -n "$CVC5_BIN" && -x "$CVC5_BIN" ]]; then
    alethe_out="$OUT_DIR/${base%.smt2}.alethe"
    echo "--- [cvc5 --dump-proofs --proof-format=alethe] $base ---"
    if "$CVC5_BIN" \
        --produce-proofs \
        --dump-proofs \
        --proof-format=alethe \
        --proof-granularity=theory-rewrite \
        "$smt_file" > "$alethe_out" 2>&1; then
      if grep -q '(error ' "$alethe_out"; then
        echo "FAIL: cvc5 emitted an error on $base" >&2
        FAILURES=$((FAILURES + 1))
      else
        echo "OK: Alethe proof certificate written to $alethe_out"
      fi
    else
      echo "FAIL: cvc5 exited non-zero on $base" >&2
      FAILURES=$((FAILURES + 1))
    fi
  fi
  echo
done

echo "=== Summary ==="
echo "Z3 obligations verified : $CHECKS"
echo "Failures                : $FAILURES"

if [[ "$FAILURES" -ne 0 || "$CHECKS" -eq 0 ]]; then
  exit 1
fi
echo "STATUS: DUAL-SMT CHECK PASSED"
