# Hanzo Formal Proofs

[![Open in Hanzo](https://hanzo.app/badges/open-in-hanzo.svg)](https://hanzo.app/dev/open?repo=github.com/hanzoai/proofs&ref=main&action=open) [![Edit with Hanzo](https://hanzo.app/badges/edit-with-hanzo.svg)](https://hanzo.app/dev/open?repo=github.com/hanzoai/proofs&ref=main&action=edit) [![Deploy with Hanzo](https://hanzo.app/badges/deploy-with-hanzo.svg)](https://hanzo.app/dev/open?repo=github.com/hanzoai/proofs&ref=main&action=deploy)

Machine-checked **Lean 4.14.0** formal verification suite for Hanzo protocols, AI agent systems, ML runtimes, gateway, KMS, compute markets, and CRDTs — published live at **[proofs.hanzo.ai](https://proofs.hanzo.ai)** with machine-readable index at **[proofs.hanzo.ai/proofs.json](https://proofs.hanzo.ai/proofs.json)**.

## Verification Guarantees

- **Pure Lean 4.14.0 kernel** (`lean/lean-toolchain`) with zero external dependencies for fast, deterministic, offline-reproducible verification.
- **Zero `sorry`**, **zero `admit`**, **zero custom `axiom`s**, **zero vacuous declarations** — every theorem depends only on Lean's standard logic (`propext`, `Classical.choice`, `Quot.sound`).
- **Auto-generated index**: `site/scripts/generate-proofs.mjs` parses `lean/**/*.lean` directly at build time to emit `proofs.json`, `sitemap.xml`, and `llms.txt` with zero hardcoded counts.

## Core Protocol Modules (`lean/Hanzo/`)

| Module | Governing HIPs | Machine-Checked Invariants |
|---|---|---|
| `Hanzo/ZapTransport.lean` | HIP-0120, HIP-1486 | Prefix-free binary framing bijectivity, client/server stream-ID disjointness, fail-closed Pure-PQ (`ML-KEM-1024 + ML-DSA-65`) suite lattice |
| `Hanzo/CredentialIsolation.lean` | HIP-0005, HIP-0026, HIP-0027 | Blind egress secret non-interference, immediate token & epoch revocation, span-4 sliding-window scrubber soundness |
| `Hanzo/AtomicBillingLedger.lean` | HIP-0121, HIP-0018, HIP-0025 | Double-entry conservation, zero-overdraft CAS across arbitrary concurrent replica traces, settlement idempotency, exact refund reconciliation |
| `Hanzo/QuasarKineHA.lean` | HIP-1482, HIP-0125 | Strictly monotonic fencing-token split-brain impossibility, honest quorum intersection under `f < n/3`, KV migration bijection |
| `Hanzo/HmemMemoryBank.lean` | HIP-1488, HIP-1489, HIP-1490 | Content-addressed Merkle lineage injectivity, `org`/`personal`/`ephemeral` scope isolation, Kai-gated non-regression & exact rollback |
| `Hanzo/NullSpaceOrthogonality.lean` | HIP-0019, HIP-1491 | `P_null(Δ) U = 0`, idempotency, zero-interference `(W + P_null(Δ)) x = W x` on anchor `span(U)`, Pythagorean Frobenius decomposition & non-expansiveness |
| `Hanzo/HamiltonianMarketMaker.lean` | HIP-0008, HIP-0096 | Hamiltonian energy conservation, reserve positivity, monotonic price impact, zero-arbitrage round-trip bound |
| `Hanzo/PouiIncentives.lean` | HIP-1472, HIP-1473 | Challenge-response slashing dominance of honest computation, individual rationality, multi-epoch emission cap conservation |
| `Hanzo/McpCodeMode.lean` | HIP-0010, HIP-0300, HIP-1477 | Bijective canonical `(tool, action)` routing, zero-escalation authorization equivalence, strict schema-token compression bound |

Plus complete Lean 4 verification libraries across `Agent/` (`GRPO`, `Consensus`, `SelfImprovement`, `Safety`, `MCP`, `Delegation`, `Workflow`, `Identity`, `Memory`), `ML/` (`CandleTensor`, `JinPipeline`), `Gateway/` (`Routing`, `Auth`, `RateLimit`), `KMS/` (`Secrets`), `Compute/` (`PoAI`, `ConfidentialCompute`, `Swarm`, `Billing`), `Platform/` (`Harness`, `Deploy`, `SBOM`, `Monitoring`), and `CRDT/` (`Commutativity`, `Privacy`, `Anchor`).

## Build & Audit

```bash
# Machine-check every Lean 4 module
cd lean && lake build

# Audit zero custom axioms and zero vacuous declarations
python3 axioms.py . --strict
python3 vacuity.py . --strict

# Generate proofs.json and build static site
cd ../site && npm ci && npm run build
```

## Ecosystem

- [Hanzo Papers](https://papers.hanzo.ai)
- [Hanzo Improvement Proposals (HIPs)](https://hips.hanzo.ai)
- [Zoo Formal Proofs](https://proofs.zoo.ngo)
- [Lux Formal Proofs](https://proofs.lux.network)
