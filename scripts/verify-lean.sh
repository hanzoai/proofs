#!/usr/bin/env bash
# Pure-shell Lean 4 verification, strict transitive axiom allowlist audit,
# manifest reconciliation, and hygiene runner for Satori.
# Zero Python dependencies.

set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"
ROOT_DIR="$(cd "$(dirname "$0")/.." && pwd)"
LEAN_DIR="$ROOT_DIR/lean"
MANIFEST_FILE="$ROOT_DIR/manifest/away_theorems.yaml"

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

# 3. Audit every module in its Satori.<filename> namespace.
echo
echo "=== Kernel #print axioms Strict Transitive Allowlist Audit ==="
QUERY_SCRIPT="$(
  for file in "$LEAN_DIR"/Satori/*.lean; do
    name="${file##*/}"
    printf 'import Satori.%s\n' "${name%.lean}"
  done
  for file in "$LEAN_DIR"/Satori/*.lean; do
    name="${file##*/}"
    awk -v module="${name%.lean}" '/^(theorem|lemma) / {
      print "#print axioms Satori." module "." $2
    }' "$file"
  done
)"
AUDIT_OUT="$(cd "$LEAN_DIR" && printf '%s\n' "$QUERY_SCRIPT" | "$LAKE_BIN" env "$LEAN_BIN" --stdin)"

# Print only theorem axiom lines
AX_LINES="$(printf '%s\n' "$AUDIT_OUT" | grep "^'Satori\." || true)"
printf '%s\n' "$AX_LINES"

# 4. Strict transitive Lean axiom allowlist:
#    Accept ONLY:
#      - `'Satori.<Name>' does not depend on any axioms`
#      - `'Satori.<Name>' depends on axioms: [ax1, ...]` where EVERY ax_i in {propext, Quot.sound}
#    Reject sorryAx, Classical.choice, Lean.ofReduceBool, Lean.trustCompiler,
#    and ANY unlisted/custom axiom or malformed output.
BAD_AXIOMS=0
ZERO_AXIOM_COUNT=0
ALLOWLIST_AXIOM_COUNT=0
while IFS= read -r line; do
  [[ -z "$line" ]] && continue
  if [[ "$line" =~ ^\'Satori\.[A-Za-z0-9_.]+\'\ does\ not\ depend\ on\ any\ axioms$ ]]; then
    ZERO_AXIOM_COUNT=$((ZERO_AXIOM_COUNT + 1))
  elif [[ "$line" =~ ^\'Satori\.[A-Za-z0-9_.]+\'\ depends\ on\ axioms:\ \[([^]]+)\]$ ]]; then
    ax_list="${BASH_REMATCH[1]}"
    IFS=',' read -ra axs <<< "$ax_list"
    if [[ ${#axs[@]} -eq 0 ]]; then
      echo "FAIL: empty axiom list in line: $line" >&2
      BAD_AXIOMS=$((BAD_AXIOMS + 1))
      continue
    fi
    for raw_ax in "${axs[@]}"; do
      ax="$(printf '%s' "$raw_ax" | tr -d '[:space:]')"
      case "$ax" in
        propext|Quot.sound) ;;
        *)
          echo "FAIL: disallowed transitive axiom '$ax' in: $line" >&2
          BAD_AXIOMS=$((BAD_AXIOMS + 1))
          ;;
      esac
    done
    ALLOWLIST_AXIOM_COUNT=$((ALLOWLIST_AXIOM_COUNT + 1))
  else
    echo "FAIL: unrecognized #print axioms output line: $line" >&2
    BAD_AXIOMS=$((BAD_AXIOMS + 1))
  fi
done <<< "$AX_LINES"

if [[ "$BAD_AXIOMS" -ne 0 ]]; then
  echo "FAIL: $BAD_AXIOMS strict transitive axiom allowlist violation(s) detected" >&2
  exit 1
fi

# 5. Exact coverage & manifest reconciliation checks (100% agreement on modules & theorems)
ACTUAL_MODULES="$(find "$LEAN_DIR/Satori" -maxdepth 1 -name '*.lean' | wc -l | tr -d ' ')"
ACTUAL_PUBLIC_THEOREMS="$(grep -hE '^(theorem|lemma) ' "$LEAN_DIR"/Satori/*.lean | wc -l | tr -d ' ')"
QUERIED_COUNT="$(printf '%s\n' "$QUERY_SCRIPT" | grep -c '^#print axioms Satori\.')"
AUDITED_COUNT="$(printf '%s\n' "$AX_LINES" | grep -c "^'Satori\.")"

if [[ "$AUDITED_COUNT" -ne "$QUERIED_COUNT" ]]; then
  echo "FAIL: audited count ($AUDITED_COUNT) != queried count ($QUERIED_COUNT)" >&2
  exit 1
fi

if [[ "$AUDITED_COUNT" -ne "$ACTUAL_PUBLIC_THEOREMS" ]]; then
  echo "FAIL: audited count ($AUDITED_COUNT) != declared public Satori theorems ($ACTUAL_PUBLIC_THEOREMS)" >&2
  exit 1
fi

if [[ ! -f "$MANIFEST_FILE" ]]; then
  echo "FAIL: manifest not found at $MANIFEST_FILE" >&2
  exit 1
fi

MANIFEST_MODULES="$(awk '/^  satori_modules:/ {print $2; exit}' "$MANIFEST_FILE")"
MANIFEST_THEOREMS="$(awk '/^  satori_theorems_verified:/ {print $2; exit}' "$MANIFEST_FILE")"

if [[ "$MANIFEST_MODULES" != "$ACTUAL_MODULES" ]]; then
  echo "FAIL: manifest satori_modules ($MANIFEST_MODULES) != actual ($ACTUAL_MODULES)" >&2
  exit 1
fi

if [[ "$MANIFEST_THEOREMS" != "$AUDITED_COUNT" ]]; then
  echo "FAIL: manifest satori_theorems_verified ($MANIFEST_THEOREMS) != audited ($AUDITED_COUNT)" >&2
  exit 1
fi

# Require equality of symbol sets in both directions, including support lemmas.
if ! diff -u <(grep -oE 'Satori\.[A-Za-z0-9_]+\.[A-Za-z0-9_]+' "$MANIFEST_FILE" | LC_ALL=C sort -u) \
    <(printf '%s\n' "$AX_LINES" | cut -d"'" -f2 | LC_ALL=C sort); then
  echo "FAIL: manifest and kernel theorem sets differ" >&2
  exit 1
fi

echo
echo "=== Verification Summary ==="
echo "Satori modules   : $ACTUAL_MODULES (manifest: $MANIFEST_MODULES)"
echo "Satori theorems  : $AUDITED_COUNT (manifest: $MANIFEST_THEOREMS)"
echo "Axiom allowlist  : STRICT {propext, Quot.sound} ONLY ($ZERO_AXIOM_COUNT zero-axiom, $ALLOWLIST_AXIOM_COUNT allowlist-only, 0 disallowed)"
echo "STATUS: LEAN 4 SATORI LIBRARY VERIFIED ($AUDITED_COUNT theorems across $ACTUAL_MODULES modules, 0 sorry, strict allowlist {propext, Quot.sound})"
