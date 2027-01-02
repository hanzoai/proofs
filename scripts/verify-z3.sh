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
  "satori/safety/admission/admission_soundness.smt2"
  "satori/safety/admission/admission_controls.smt2"
  "satori/safety/transitions/gate_record.smt2"
)

# Independent counts prevent deleting both a label and its solver query.
# Keep aligned with FILES, including the original per-file numbering.
EXPECTED_COUNTS=(4 4 4 4 3 4 6 5 6 12 3 3 25)
EXPECTED_TOTAL=83
manifest_total="$(awk '/^  z3_obligations_verified:/ {print $2; exit}' "$ROOT_DIR/manifest/away_theorems.yaml")"
if [[ "$manifest_total" != "$EXPECTED_TOTAL" ]]; then
  echo "FAIL: obligation count in manifest differs from SMT inventory" >&2
  exit 1
fi
if [[ "${#FILES[@]}" -ne "${#EXPECTED_COUNTS[@]}" ]]; then
  echo "FAIL: missing file or obligation count in the Z3 suite" >&2
  exit 1
fi

audit_transcript() {
  local source="$1" required="$2" line expect="" label
  local echo_re='^[[:space:]]*\(echo[[:space:]]+"(CHECK_([1-9][0-9]*)_[A-Z0-9_]+_EXPECT_(UNSAT|SAT))"\)[[:space:]]*$'
  local check_re='^[[:space:]]*\(check-sat\)[[:space:]]*$'
  local n=0 queries=0 seen=0
  local -a labels=()

  # This suite uses one echo and one check-sat per obligation, on separate
  # lines. Reject ambiguous or missing source labels before comparing output.
  while IFS= read -r line || [[ -n "$line" ]]; do
    if [[ "$line" =~ $echo_re ]]; then
      if [[ "${BASH_REMATCH[2]}" != "$((n + 1))" || "$queries" -ne "$n" ]]; then
        echo "FAIL: duplicate, missing or out-of-order label: $line" >&2
        return 1
      fi
      labels[n]="${BASH_REMATCH[1]}"
      n=$((n + 1))
    elif [[ "$line" =~ $check_re ]]; then
      queries=$((queries + 1))
      if [[ "$queries" -ne "$n" ]]; then
        echo "FAIL: query without exactly one label" >&2
        return 1
      fi
    fi
  done < "$source"
  if [[ "$n" -ne "$required" || "$queries" -ne "$required" ]]; then
    echo "FAIL: expected $required checks, found $n labels and $queries queries" >&2
    return 1
  fi

  # Require every expected label exactly once, paired with the very next
  # verdict. Model output from get-value may follow a completed verdict.
  while IFS= read -r line; do
    if [[ -n "$expect" ]]; then
      if [[ "$line" != "$expect" ]]; then
        echo "FAIL: $label expected $expect, got '$line'" >&2
        return 1
      fi
      seen=$((seen + 1))
      expect=""
      continue
    fi
    case "$line" in
      CHECK_*)
        if [[ "$seen" -ge "$required" || "$line" != "${labels[seen]}" ]]; then
          echo "FAIL: unexpected, duplicate or out-of-order solver label: $line" >&2
          return 1
        fi
        label="$line"
        case "$label" in
          *_EXPECT_UNSAT) expect=unsat ;;
          *_EXPECT_SAT) expect=sat ;;
        esac
        ;;
      sat|unsat|unknown|unsupported|*'(error '*)
        echo "FAIL: unexpected solver output: $line" >&2
        return 1
        ;;
    esac
  done
  if [[ -n "$expect" || "$seen" -ne "$required" ]]; then
    echo "FAIL: incomplete output, verified $seen of $required obligations" >&2
    return 1
  fi
}

TOTAL_FILES=0
TOTAL_CHECKS=0
FAILED=0

for index in "${!FILES[@]}"; do
  rel="${FILES[index]}"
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

  if audit_transcript "$full" "${EXPECTED_COUNTS[index]}" <<< "$out"; then
    TOTAL_CHECKS=$((TOTAL_CHECKS + EXPECTED_COUNTS[index]))
  else
    echo "FAIL: incomplete or incorrect Z3 evidence for $rel" >&2
    FAILED=$((FAILED + 1))
  fi
  echo
done

if [[ "$TOTAL_CHECKS" -ne "$EXPECTED_TOTAL" ]]; then
  echo "FAIL: verified $TOTAL_CHECKS obligations, expected $EXPECTED_TOTAL" >&2
  FAILED=$((FAILED + 1))
fi

echo "=== Summary ==="
echo "Files checked : $TOTAL_FILES"
echo "Obligations   : $TOTAL_CHECKS"
echo "Failures      : $FAILED"

if [[ "$FAILED" -ne 0 ]]; then
  exit 1
fi
echo "STATUS: ALL Z3 PROOFS VERIFIED"
