#!/usr/bin/env python3
"""Evaluate gate, horn and promotion decisions in three real implementations.

Run with lean, z3 and cargo on PATH:
  python3 scripts/verify-witness-parity.py --engine ../engine

This checks finite decision tables, not the soundness of any evidence checker.
MemoryStatus is the formal promotion projection, separate from Engine graph labels.
The Cargo probe uses the Engine checkout as a path dependency. All generated
sources, lockfile updates and default build outputs stay in a temporary directory.
"""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean/Satori/CertifiedEvolution.lean"
SMT = ROOT / "satori/safety/transitions/certified_evolution_and_refinement.smt2"
SCORES = [(0, 0), *product((-10**40, 10**40), repeat=2)]
HORNS = list(product(range(3), (False, True), (False, True)))
STATUSES = "Learned Observed Inferred Conjecture Verified Contradiction".split()
# Five matching fields and signature validity. Case 64 omits a valid certificate.
PROMOTIONS = list(product(STATUSES, range(65)))
NAMES = """g1_formal_kernel g2_axiom_allowlist g3_offshell_reconstruction
g4_degeneracy_bound g5_horn_classification g6_sheaf_descent
g7_capability_non_regression g8_invariant_preservation g9_provenance_integrity
g10_rollback_verified""".split()


def run(cmd, cwd, stdin=None):
    proc = subprocess.run(cmd, cwd=cwd, text=True, input=stdin, stdout=subprocess.PIPE)
    if proc.returncode:
        raise SystemExit(f"{cmd[0]} failed ({proc.returncode})\n{proc.stdout[:2000]}")
    return proc.stdout.splitlines()


def require_equal(where, actual, expected):
    if actual != expected:
        raise SystemExit(f"{where}: got {actual!r}, expected {expected!r}")


def lean(tmp):
    source = LEAN.read_text()
    record = source.split("structure HardGateRecord where", 1)[1].split("deriving", 1)[0]
    fields = re.findall(r"^\s*(\w+)\s*:\s*Bool\b", record, flags=re.M)
    require_equal("Lean gate order", fields, NAMES)
    bits = ", ".join(f"mask.testBit {i}" for i in range(10))
    statuses = ", ".join("EpistemicStatus." + name for name in STATUSES)
    probe = tmp / "Parity.lean"
    probe.write_text(source + f"""

open Satori.CertifiedEvolution

def main : IO Unit := do
  IO.println "BEGIN_PARITY"
  let scores : List (Int × Int) := {SCORES}
  for mask in [:1024] do
    for (q, e) in scores do
      IO.println (evaluateHardGates ⟨{bits}, q, e⟩)
  for n in [:3] do
    for u in [false, true] do
      for o in [false, true] do
        let result := classifyHornSearch n u o
        IO.println (reprStr result)
        IO.println (permitsDirectCommit result)
  for status in [{statuses}] do
    let mem : WitnessedMemory := ⟨1, 2, 3, 4, 5, status, none⟩
    for mask in [:65] do
      let field := fun (i : Nat) => if mask.testBit i then i + 1 else 0
      let cert : PromotionCertificate :=
        ⟨field 0, field 1, field 2, field 3, field 4, mask.testBit 5⟩
      let result := promoteMemory mem (if mask == 64 then none else some cert)
      IO.println (reprStr result.status)
""")
    # Lean may print compiler warnings before main. Strip qualified Repr names.
    lines = run(["lean", "--run", probe], LEAN.parents[1])
    return [line.rsplit(".", 1)[-1] for line in lines[lines.index("BEGIN_PARITY") + 1:]]


def z3(tmp):
    # Use the actual SMT definitions preceding the first labelled proof query.
    source = SMT.read_text().split("(echo", 1)[0]
    record = source.split("(declare-datatype HardGateRecord", 1)[1].split("(define-fun", 1)[0]
    require_equal("Z3 gate order", re.findall(r"\((\w+)\s+Bool\)", record), NAMES)
    queries = [source]

    def numeral(n):
        return str(n) if n >= 0 else f"(- {-n})"

    for mask in range(1024):
        bits = " ".join(str(bool(mask & (1 << i))).lower() for i in range(10))
        for q, e in SCORES:
            gates = f"(hard-gates {bits} {numeral(q)} {numeral(e)})"
            queries.append(f"(simplify (hard-gate-accept {gates}))")
    for n, unique, obstruction in HORNS:
        outcome = f"(classify-horn {n} {unique} {obstruction})".lower()
        queries.extend([f"(simplify {outcome})", f"(simplify (permits-direct-commit {outcome}))"])
    for status, mask in PROMOTIONS:
        mem = f"(witnessed-mem 1 2 3 4 5 st-{status.lower()})"
        bits = mask if mask < 64 else 63
        fields = " ".join(str(i + 1 if bits & (1 << i) else 0) for i in range(5))
        cert = f"(promo-cert {fields} {str(bool(bits & 32)).lower()})"
        queries.append(f"(simplify (promote-status {mem} {str(mask < 64).lower()} {cert}))")
    lines = run([os.environ.get("Z3_BIN", "z3"), "-in"], tmp, "\n".join(queries) + "\n")
    names = {"st-" + name.lower(): name for name in STATUSES}
    return [names.get(line, line) for line in lines]


def rust(tmp, engine):
    crate = engine / "hanzo-zen8-witness"
    shutil.copyfile(engine / "Cargo.lock", tmp / "Cargo.lock")
    (tmp / "Cargo.toml").write_text(f"""
[package]
name = "witness-parity"
version = "0.0.0"
edition = "2021"

[dependencies]
hanzo-zen8-witness = {{ path = {json.dumps(str(crate))} }}
""")
    (tmp / "src").mkdir()
    fields = ", ".join(f"{name}: mask & (1 << {i}) != 0" for i, name in enumerate(NAMES))
    statuses = ", ".join("MemoryStatus::" + name for name in STATUSES)
    (tmp / "src/main.rs").write_text(f"""
use zen8_witness::{{HardGateRecord, HornOutcome, HARD_GATE_NAMES}};
use zen8_witness::contract::{{MemoryBinding, MemoryStatus, PromotionCertificate}};
fn main() {{
    println!("{{}}", HARD_GATE_NAMES.join(" "));
    for mask in 0..1024 {{
        let record = HardGateRecord {{ {fields} }};
        println!("{{}}", record.all_ten_pass());
    }}
    for n in 0..3 {{
        for u in [false, true] {{
            for o in [false, true] {{
                let result = HornOutcome::classify(n, u, o);
                println!("{{result:?}}");
                println!("{{}}", result.permits_direct_commit());
            }}
        }}
    }}
    let memory = MemoryBinding {{
        content: 1, context: 2, dependencies: 3, schema: 4, verifier: 5,
    }};
    for status in [{statuses}] {{
        for mask in 0..65 {{
            let field = |i: u32| if mask & (1 << i) != 0 {{ i + 1 }} else {{ 0 }};
            let cert = PromotionCertificate {{
                binding: MemoryBinding {{
                    content: field(0), context: field(1), dependencies: field(2),
                    schema: field(3), verifier: field(4),
                }},
                signature_valid: mask & 32 != 0,
            }};
            let result = status.promote(&memory, (mask < 64).then_some(&cert));
            println!("{{result:?}}");
        }}
    }}
}}
""")
    lines = run(["cargo", "run", "--quiet"], tmp)
    require_equal("Rust gate order", lines.pop(0).split(), NAMES)
    # Rust omits scores by construction. Compare its one projection per mask
    # with every scored evaluation from both other languages.
    return [v for v in lines[:1024] for _ in SCORES] + lines[1024:]


def check(language, results):
    expected_rows = 1024 * len(SCORES) + 2 * len(HORNS) + len(PROMOTIONS)
    require_equal(f"{language} row count", len(results), expected_rows)
    rows = iter(results)
    for mask in range(1024):
        for scores in SCORES:
            require_equal(f"{language} {mask:010b} scores={scores}", next(rows),
                          "true" if mask == 1023 else "false")
    for n, unique, obstruction in HORNS:
        expected = [
            "ProvenObstruction" if obstruction else "Unresolved",
            "UniqueFillerProven" if unique else "VerifiedFiller",
            "MultipleFillers",
        ][n]
        label = f"{language} horn {(n, unique, obstruction)}"
        require_equal(label, next(rows), expected)
        require_equal(label + " direct commit", next(rows), "true" if n == 1 and unique else "false")
    for status, mask in PROMOTIONS:
        expected = "Verified" if mask == 63 and status != "Contradiction" else status
        require_equal(f"{language} promotion {status} case {mask}", next(rows), expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine", type=Path, required=True, help="Engine repository root")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        check("Lean", lean(tmp))
        check("Z3", z3(tmp))
        check("Rust", rust(tmp, args.engine.resolve()))
    print(f"PASS Lean/Z3/Rust: 10 ordered gates, 1024 masks × {len(SCORES)} score pairs, "
          f"{len(HORNS)} horn cases including direct commit, "
          f"{len(PROMOTIONS)} memory promotion cases")


if __name__ == "__main__":
    main()
