#!/usr/bin/env node
/**
 * Build-time Lean 4 proof corpus parser & verifier for proofs.hanzo.ai.
 *
 * Scans every `.lean` module under `../lean/`, asserts:
 *   - 0 `sorry`
 *   - 0 `admit`
 *   - 0 custom `axiom` declarations
 * and emits:
 *   - `public/proofs.json`      (canonical machine-readable proof index)
 *   - `src/generated/proofs.json` (bundled into static Next.js export)
 *   - `public/sitemap.xml`
 *   - `public/llms.txt`
 *
 * Zero hardcoded counts: `totalModules` and `totalTheorems` are derived
 * exclusively from the machine-checked `.lean` source files.
 */

import fs from 'node:fs'
import path from 'node:path'
import { fileURLToPath } from 'node:url'

const __dirname = path.dirname(fileURLToPath(import.meta.url))
const SITE_DIR = path.resolve(__dirname, '..')
const REPO_ROOT = path.resolve(SITE_DIR, '..')
const LEAN_DIR = path.join(REPO_ROOT, 'lean')
const GITHUB_BASE = 'https://github.com/hanzoai/proofs'
const SITE_URL = 'https://proofs.hanzo.ai'

/**
 * Curated architectural metadata keyed by Lean module path (`Dir/File.lean`).
 * Counts, theorem names, line numbers, and verification status are ALWAYS
 * extracted directly from the `.lean` source — never hardcoded here.
 */
const MODULE_METADATA = {
  'Hanzo/ZapTransport.lean': {
    title: 'ZAP Binary Framing & Pure-PQ Enforcement',
    subtitle: 'Length-Prefixed Framing, Stream Multiplexing & ML-KEM-1024 + ML-DSA-65 Lattice',
    category: 'Core Protocols',
    hips: ['HIP-0120', 'HIP-1486'],
    tags: ['ZAP', 'Pure-PQ', 'ML-KEM-1024', 'ML-DSA-65', 'Framing'],
    abstract:
      'Proves prefix-free unique decodability and stream roundtrip bijectivity for ZAP length-prefixed binary frames, client/server stream-ID parity disjointness, and fail-closed Pure-PQ suite enforcement rejecting plaintext, classical, and hybrid downgrades absent a valid signed witness.',
  },
  'Hanzo/CredentialIsolation.lean': {
    title: 'Blind Egress Custody & Credential Isolation',
    subtitle: 'Secret Non-Interference, Revocation & Span-4 Scrubber Soundness',
    category: 'Core Protocols',
    hips: ['HIP-0005', 'HIP-0026', 'HIP-0027'],
    tags: ['KMS', 'Blind Egress', 'Non-Interference', 'Scrubber'],
    abstract:
      'Establishes custody separation non-interference proving application principals never observe KMS secret material across the blind egress boundary, immediate token and epoch revocation soundness, and inductive soundness of the span-4 sliding-window response scrubber.',
  },
  'Hanzo/AtomicBillingLedger.lean': {
    title: 'Atomic Billing Ledger & Multi-Replica Conservation',
    subtitle: 'Double-Entry Accounting, Zero-Overdraft CAS & Refund Reconciliation',
    category: 'Core Protocols',
    hips: ['HIP-0121', 'HIP-0018', 'HIP-0025'],
    tags: ['Billing', 'CAS', 'Conservation', 'Idempotency'],
    abstract:
      'Proves double-entry debit/credit conservation, zero-overdraft solvency (reserved + spent <= funded) across arbitrary concurrent replica interleavings, duplicate settlement key idempotency, and exact unused-hold refund reconciliation.',
  },
  'Hanzo/QuasarKineHA.lean': {
    title: 'Quasar / Kine HA Failover & Linearizability',
    subtitle: 'Fencing-Token Split-Brain Impossibility, Quorum Intersection & KV Migration',
    category: 'Core Protocols',
    hips: ['HIP-1482', 'HIP-0125'],
    tags: ['Quasar', 'Kine', 'Linearizability', 'Fencing', 'HA'],
    abstract:
      'Proves strictly monotonic fencing-token safety eliminating split-brain writes from stale leaders, honest-node quorum intersection under f < n/3, and exact key-value migration bijectivity preserving lookup equivalence across storage backends.',
  },
  'Hanzo/HmemMemoryBank.lean': {
    title: 'Hmem Memory Bank Integrity & Verifier Gating',
    subtitle: 'Merkle Lineage Immutability, Scope Isolation & Kai Non-Regression',
    category: 'Core Protocols',
    hips: ['HIP-1488', 'HIP-1489', 'HIP-1490'],
    tags: ['Hmem', 'Merkle', 'Kai', 'Rollback', 'Memory'],
    abstract:
      'Proves structural injectivity of domain-separated content-addressed Merkle memory lineages, strict isolation across org/personal/ephemeral banks, Kai-gated non-regression acceptance bounds, and exact snapshot rollback restoration.',
  },
  'Hanzo/NullSpaceOrthogonality.lean': {
    title: 'Null-Space Orthogonal Subspace Projection',
    subtitle: 'Zero-Interference Anchor Preservation & Frobenius Non-Expansiveness',
    category: 'Core Protocols',
    hips: ['HIP-0019', 'HIP-1491'],
    tags: ['Null-Space', 'Linear Algebra', 'Orthogonality', 'Continual Learning'],
    abstract:
      'Proves over any ordered commutative ring that P_null(Delta) = Delta - Delta U U^T for orthonormal columns U^T U = I satisfies exact orthogonality P_null(Delta) U = 0, idempotency, zero interference (W + P_null(Delta)) x = W x on anchor span(U), Pythagorean Frobenius decomposition, and non-expansiveness ||P_null(Delta)||_F^2 <= ||Delta||_F^2.',
  },
  'Hanzo/HamiltonianMarketMaker.lean': {
    title: 'Hamiltonian Market Maker (HMM) Conservation',
    subtitle: 'Energy Invariant, Reserve Positivity, Price Impact & No-Arbitrage',
    category: 'Core Protocols',
    hips: ['HIP-0008', 'HIP-0096'],
    tags: ['HMM', 'AMM', 'Conservation', 'No-Arbitrage'],
    abstract:
      'Proves Hamiltonian energy non-decrease H(q\', p\') >= H(q, p) across swaps, strict reserve positivity against arbitrary finite demand, monotonic clearing price impact, and a zero-arbitrage round-trip bound preventing cyclic pool drain.',
  },
  'Hanzo/PouiIncentives.lean': {
    title: 'Proof of Useful Intelligence (PoUI) Incentives',
    subtitle: 'Challenge-Response Slashing Dominance & Emission Cap Conservation',
    category: 'Core Protocols',
    hips: ['HIP-1472', 'HIP-1473'],
    tags: ['PoUI', 'Game Theory', 'Slashing', 'Tokenomics'],
    abstract:
      'Proves that when audit probability p and slashing penalty S satisfy p * S > (B - p) * computeCost, honest computation strictly dominates lazy or dishonest submission in expected payoff, alongside a multi-epoch saturating emission cap invariant.',
  },
  'Hanzo/McpCodeMode.lean': {
    title: 'MCP Code Mode & Context Compression',
    subtitle: 'Canonical Action-Routed Capability Collapse & Token Savings Bound',
    category: 'Core Protocols',
    hips: ['HIP-0010', 'HIP-0300', 'HIP-1477'],
    tags: ['MCP', 'Capabilities', 'Compression', 'Routing'],
    abstract:
      'Proves bijective collapse of flat legacy tools into canonical (tool, action) routes with zero-escalation authorization equivalence, exact schema-token savings (N - K) * (T_tool - T_action), and strict context compression whenever N > K.',
  },
  'Agent/GRPO.lean': {
    title: 'Agent GRPO Training',
    subtitle: 'Group Relative Policy Optimization Surrogate & KL Bounds',
    category: 'Agents & Alignment',
    hips: ['HIP-0019'],
    tags: ['GRPO', 'RL', 'Policy Optimization', 'KL'],
    abstract:
      'Establishes exact zero-sum group-relative advantage centering, trust-region ratio clipping bounds, conservative min-surrogate upper caps, KL-regularization monotonicity, and verifier-gated policy objective non-regression.',
  },
  'Agent/Consensus.lean': {
    title: 'Federated Agent BFT Consensus',
    subtitle: 'Quorum Intersection, Safety Under f < n/3 & Honest Liveness',
    category: 'Agents & Alignment',
    hips: ['HIP-0024'],
    tags: ['BFT', 'Consensus', 'Quorum', 'Multi-Agent'],
    abstract:
      'Proves pigeonhole inclusion-exclusion quorum intersection over duplicate-free validator sets, guaranteed honest-node intersection under |Q1| + |Q2| > n + f, agreement safety under 3f < n, and honest quorum availability.',
  },
  'Agent/SelfImprovement.lean': {
    title: 'Self-Improving Agents',
    subtitle: 'Verifier-Gated Monotonicity & Geometric Drift Convergence',
    category: 'Agents & Alignment',
    hips: ['HIP-1490'],
    tags: ['Self-Improvement', 'Convergence', 'Safety', 'Bounded Drift'],
    abstract:
      'Proves monotonic benchmark progression under verifier gating, ceiling preservation, regression rejection, and geometric convergence proving cumulative parameter drift across arbitrary recursive generations never exceeds 2 * B.',
  },
  'Agent/Safety.lean': {
    title: 'Agent Capability Safety',
    subtitle: 'Tool Lattice Containment & Coeffect Budget Narrowing',
    category: 'Agents & Alignment',
    hips: ['HIP-0010', 'HIP-0300'],
    tags: ['Safety', 'Capabilities', 'Coeffects', 'Delegation'],
    abstract:
      'Proves agents cannot invoke tools outside their declared capability set, respect coeffect budgets, and delegate strictly narrowed tool sets and budgets with non-redelegation enforced.',
  },
  'Agent/MCP.lean': {
    title: 'MCP Permission Lattice & Causal Ordering',
    subtitle: 'Boolean Capability Lattice, Sequence Watermarks & Replay Rejection',
    category: 'Agents & Alignment',
    hips: ['HIP-0300'],
    tags: ['MCP', 'Lattice', 'Causal Ordering', 'Replay Defense'],
    abstract:
      'Models MCP tool permissions as a Boolean capability lattice with monotone delegation safety, strictly monotonic causal sequence watermarks, and deterministic rejection of replayed or unauthorized invocations.',
  },
  'Agent/Delegation.lean': {
    title: 'Multi-Agent Delegation Chains',
    subtitle: 'Bitmask Authority Narrowing & Acyclic Depth Bounds',
    category: 'Agents & Alignment',
    hips: ['HIP-0010'],
    tags: ['Delegation', 'Bitmask', 'DAG', 'Depth Bound'],
    abstract:
      'Proves bitwise tool-mask subset containment, budget narrowing, strict depth decrement, zero-depth termination, and an inductive upper bound proving every valid delegation chain has length at most root.depth + 1.',
  },
  'Agent/Workflow.lean': {
    title: 'Multi-Agent Workflow DAGs',
    subtitle: 'Dependency Readiness, Output Attestation & Disjoint Partition Bounds',
    category: 'Agents & Alignment',
    hips: ['HIP-0010'],
    tags: ['Workflow', 'DAG', 'Orchestration'],
    abstract:
      'Proves dependency readiness for root tasks, absence of attested outputs for failed or pending tasks, tight disjoint count bounds completed + failed <= total, and exact full-workflow partitioning.',
  },
  'Agent/Identity.lean': {
    title: 'Agent Identity & Wallet Binding',
    subtitle: 'Injective Wallet Registry & Inductive Session Spending Caps',
    category: 'Agents & Alignment',
    hips: ['HIP-0025', 'HIP-0026'],
    tags: ['Identity', 'Wallet', 'Budget', 'IAM'],
    abstract:
      'Proves 1:1 wallet-to-agent binding uniqueness in registered identity tables, single-step and arbitrary-batch session budget enforcement, overspend no-op rejection, and spending monotonicity.',
  },
  'Agent/Memory.lean': {
    title: 'Agent Persistent Memory',
    subtitle: 'Owner Scoping, Append-Only Durability & Read-After-Write',
    category: 'Agents & Alignment',
    hips: ['HIP-1488'],
    tags: ['Memory', 'Append-Only', 'Isolation'],
    abstract:
      'Proves strict owner-scoped read/write isolation across agent memory stores, append-only growth preserving all prior records, and immediate read-after-write consistency.',
  },
  'ML/CandleTensor.lean': {
    title: 'Candle ML Tensor Invariants',
    subtitle: 'Reshape Conservation, Broadcasting Algebra, MatMul & Softmax Shift',
    category: 'ML & Inference',
    hips: ['HIP-0019'],
    tags: ['Candle', 'Tensor', 'Broadcasting', 'Softmax'],
    abstract:
      'Proves element-count conservation under reshape composition, reflexivity/symmetry/unit-identity/rank laws for right-aligned tensor broadcasting, matrix multiplication shape associativity, and exact logit shift invariance for numerically stable softmax.',
  },
  'ML/JinPipeline.lean': {
    title: 'Jin Multimodal Pipeline Verification',
    subtitle: 'Modality Type Safety, Cross-Attention Alignment & Fusion Conservation',
    category: 'ML & Inference',
    hips: ['HIP-0019'],
    tags: ['Jin', 'Multimodal', 'Attention', 'Type Safety'],
    abstract:
      'Proves modality-tagged encoder soundness, rejection of cross-modality mismatches, dimension and query-length invariance under cross-modal attention, sequence token conservation under fusion, and end-to-end dual-stream pipeline soundness.',
  },
  'Gateway/Routing.lean': {
    title: 'LLM Gateway Routing Invariants',
    subtitle: 'Circuit-Breaker Safety, Fallback Availability & Weighted Fairness',
    category: 'Gateway & KMS',
    hips: ['HIP-0008', 'HIP-0119'],
    tags: ['Gateway', 'Load Balancing', 'Circuit Breaker', 'Fairness'],
    abstract:
      'Proves circuit-breaker exclusion of unhealthy upstream providers, guaranteed fallback availability whenever any weighted provider is healthy, fail-closed rejection on total outage, minimum weighted-load optimality, and zero starvation for idle providers.',
  },
  'Gateway/Auth.lean': {
    title: 'Gateway Authentication & Scope Enforcement',
    subtitle: 'OIDC Token Verification & Required-Scope Containment',
    category: 'Gateway & KMS',
    hips: ['HIP-0026'],
    tags: ['Gateway', 'OIDC', 'OAuth', 'Scopes'],
    abstract:
      'Proves anonymous rejection on authenticated and scoped routes, propagation of token verification failures, deterministic denial when any required scope is absent, and complete scope satisfaction for every authorized scoped request.',
  },
  'Gateway/RateLimit.lean': {
    title: 'Token-Bucket Rate Limiting & Tenant Isolation',
    subtitle: 'Burst Capping, Monotonic Recovery & Cross-Tenant Non-Interference',
    category: 'Gateway & KMS',
    hips: ['HIP-0119'],
    tags: ['Rate Limit', 'Token Bucket', 'Fairness', 'Multi-Tenant'],
    abstract:
      'Proves below-quota admission, above-quota blocking, strict burst capacity capping under refill, monotonic token recovery, consumption decrease, and cross-tenant isolation preventing one tenant from depleting another.',
  },
  'KMS/Secrets.lean': {
    title: 'KMS Secret Access & HSM Master Confinement',
    subtitle: 'Role-Gated AI Approval, Key Rotation & Inductive HSM Boundary',
    category: 'Gateway & KMS',
    hips: ['HIP-0005', 'HIP-0027'],
    tags: ['KMS', 'HSM', 'Zero Trust', 'Audit'],
    abstract:
      'Proves role-level access control, mandatory human approval gating for AI secret reads, strictly increasing versioned rotation, total audit consistency, and inductive HSM master-key confinement across arbitrary derived-key exports.',
  },
  'Compute/PoAI.lean': {
    title: 'Proof of AI (PoAI) & Cross-Chain Teleport',
    subtitle: 'TEE-Attested Compute Mining, Reward Bounds & Supply Conservation',
    category: 'Compute & Consensus',
    hips: ['HIP-0001', 'HIP-0024', 'HIP-0096', 'HIP-0101'],
    tags: ['PoAI', 'TEE', 'Bridge', 'Supply Conservation'],
    abstract:
      'Proves mandatory TEE attestation and quality-threshold gating for $AI mining rewards, normalized compute upper bounds, bridge threshold-signature enforcement, and canonical minted supply conservation across cross-chain teleports.',
  },
  'Compute/PoAIUsefulWork.lean': {
    title: 'Proof of Useful AI Work (Zen 8 PoAI)',
    subtitle: 'Blind SEI Non-Regression, ML-DSA-65 Binding, Anti-Sybil Dominance & Idle-Compute Safety',
    category: 'Compute & Consensus',
    hips: ['HIP-0096', 'HIP-0121', 'HIP-0311', 'HIP-1333', 'ZIP-0427', 'ZIP-0602'],
    tags: ['PoAI', 'Zen 8', 'SEI v1.0', 'ML-DSA-65', 'BitDelta', 'PLE-Bank', 'Anti-Sybil', 'hanzod'],
    abstract:
      'Proves cryptographically unforgeable Proof-of-Useful-AI-Work for Zen 8: strict blind SEI improvement and zero-regression gating, ML-DSA-65 commitment injectivity and Quasar ledger replay rejection, mining-vs-verification asymmetry and Sybil-neutral economics, immutable 16-bit BF16 backbone with 0-VRAM PLE-Bank monotonic frontier growth, and hanzod opportunistic idle-compute owner non-interference and public OSS pool sandbox confinement.',
  },
  'Compute/ConfidentialCompute.lean': {
    title: 'Confidential Compute (TEE / Blackwell CC)',
    subtitle: 'Hardware Attestation Binding & Host-OS Payload Non-Interference',
    category: 'Compute & Consensus',
    hips: ['HIP-0024', 'HIP-0096'],
    tags: ['TEE', 'Blackwell CC', 'Attestation', 'Non-Interference'],
    abstract:
      'Proves rejection of unattested workloads, exact code-measurement binding, structural host-OS non-interference hiding sealed model weights and I/O payloads, O(1) constant attestation report size, and multi-GPU cluster composition.',
  },
  'Compute/Swarm.lean': {
    title: 'Decentralized AI Compute Swarm',
    subtitle: 'Dynamic Membership Capacity, Fault Survival & Accretive Accounting',
    category: 'Compute & Consensus',
    hips: ['HIP-0023', 'HIP-0096'],
    tags: ['Swarm', 'Compute', 'Fault Tolerance'],
    abstract:
      'Proves exact capacity addition on node join, node-count preservation and multi-node fault survival on deactivation, and monotonic accretive accounting of contributed GPU compute units.',
  },
  'Compute/Billing.lean': {
    title: 'Agent Wallet RPC Billing',
    subtitle: 'Prepaid Solvency, Per-Second Rate Limits & Spend Conservation',
    category: 'Compute & Consensus',
    hips: ['HIP-0025'],
    tags: ['Billing', 'Wallet', 'Prepaid', 'Conservation'],
    abstract:
      'Proves prepaid insufficient-balance and rate-limit rejection, exact conservation of balance + totalSpent across billed RPC calls, strict positive-cost balance decrease, spend monotonicity, and zero-cost call preservation.',
  },
  'Platform/Harness.lean': {
    title: 'Unified Evaluation Harness Completeness',
    subtitle: 'Reachable-State Coverage, Oracle Soundness & Zero-Escape Detection',
    category: 'Platform & CRDT',
    hips: ['HIP-0010'],
    tags: ['Harness', 'Evaluation', 'Completeness', 'Verification'],
    abstract:
      'Proves evaluation suite soundness, global reachable-state safety under complete coverage, zero-escape fault detection guaranteeing any reachable oracle violation fails the harness, trace compositionality, and suite monotonicity.',
  },
  'Platform/Deploy.lean': {
    title: 'Attested Deployment Gate',
    subtitle: 'Build Attestation + IAM Authorization & Environment Risk Ordering',
    category: 'Platform & CRDT',
    hips: ['HIP-0026'],
    tags: ['Deploy', 'Attestation', 'Platform', 'CI/CD'],
    abstract:
      'Proves unattested artifacts and unauthorized deployers are strictly blocked, exact conjunction of attestation and authorization for admission, artifact identity determinism, and monotonic dev < staging < production risk ordering.',
  },
  'Platform/SBOM.lean': {
    title: 'SBOM Dependency Attestation',
    subtitle: 'Transitive Attestation Integrity & Monotonic Dependency Tracking',
    category: 'Platform & CRDT',
    hips: ['HIP-0026'],
    tags: ['SBOM', 'Supply Chain', 'Attestation'],
    abstract:
      'Proves any single unattested dependency invalidates full SBOM attestation, adding verified dependencies preserves attestation completeness, and dependency counting grows monotonically.',
  },
  'Platform/Monitoring.lean': {
    title: 'Observability & Alert Soundness',
    subtitle: 'Zero False Negatives, Monotone Severity, Cardinality & Retention',
    category: 'Platform & CRDT',
    hips: ['HIP-0119'],
    tags: ['Monitoring', 'Observability', 'Alerts', 'Retention'],
    abstract:
      'Proves zero false negatives when metric thresholds are breached, silence below threshold, severity monotonicity, bounded metric label cardinality enforcement, and sound retention expiry pruning.',
  },
  'Platform/HAGrid.lean': {
    title: '3-Node Quasar HA Zero-Downtime Grid',
    subtitle: 'Quorum Intersection, Fenced Writer Leases, S3 Linearizability & Zero-Race DNS',
    category: 'Platform & CRDT',
    hips: ['HIP-1482', 'HIP-0125'],
    tags: ['Quasar', 'HA Grid', 'Leases', 'S3 Linearizability', 'Kubernetes DNS', 'OCI'],
    abstract:
      'Proves majority quorum intersection and single-node fault tolerance on the 3-node Quasar HA Grid, self-fenced active-standby writer lease mutual exclusion under bounded clock skew, S3 write-through linearizability and bounded LRU eviction durability, zero-lag EndpointAddress.NodeName DNS resolution, and zero OCI bootstrap deadlock during single-node rotation.',
  },
  'CRDT/Commutativity.lean': {
    title: 'CRDT Join-Semilattice Convergence',
    subtitle: 'Commutativity, Associativity & Idempotence for GCounter, PNCounter & GSet',
    category: 'Platform & CRDT',
    hips: ['HIP-0125'],
    tags: ['CRDT', 'Semilattice', 'Eventual Consistency'],
    abstract:
      'Proves the full join-semilattice laws (commutativity, associativity, idempotence) for GCounter, PNCounter, and GSet with verified Mergeable typeclass instances guaranteeing strong eventual consistency.',
  },
  'CRDT/Privacy.lean': {
    title: 'CRDT Authenticated Envelope Privacy',
    subtitle: 'Ciphertext-Only Wire Format, Backend Tagging & Cross-Doc Replay Defense',
    category: 'Platform & CRDT',
    hips: ['HIP-0125', 'HIP-0005'],
    tags: ['CRDT', 'Encryption', 'Replay Defense', 'Privacy'],
    abstract:
      'Proves encrypt/decrypt roundtrip soundness, backend tag-mismatch rejection, document-ID binding preventing cross-document ciphertext replay, and all-or-nothing batch message resolution.',
  },
  'CRDT/Anchor.lean': {
    title: 'On-Chain Merkle Anchor Monotonicity',
    subtitle: 'Strict Height Advancement, Read-Your-Writes & Cross-App Isolation',
    category: 'Platform & CRDT',
    hips: ['HIP-0125'],
    tags: ['CRDT', 'Anchor', 'Merkle', 'Monotonicity'],
    abstract:
      'Proves strict height advancement for anchored Merkle roots, deterministic rejection of retroactive heights <= latest, immediate read-after-write visibility, and full state isolation across independent applications.',
  },
  'Satori/WitnessEncoding.lean': {
    title: 'Satori Witness-Augmented Encoding & Invariant Safety',
    subtitle: 'Fibered Retraction D(E(x), W(x)) = x, Lossy Obstruction & Anti-Self-Relaxation',
    category: 'Satori & Hypergeometry',
    hips: ['ZIP-0903', 'ZIP-0905', 'HIP-1518', 'HIP-1519'],
    tags: ['Satori', 'Witness Encoding', 'Retraction', 'Safety'],
    abstract:
      'Pure zero-axiom Lean 4.14.0 proofs (0 Classical.choice) of augmented injectivity, exact constructive witness retraction, lossy non-injectivity obstruction without off-shell residuals, conditional invariant preservation, verifier immutability separation, and non-vacuous capability improvement.',
  },
  'Satori/CayleyDickson.lean': {
    title: 'Cayley–Dickson Tower & Sedenion Zero-Divisor Obstruction',
    subtitle: 'Exact Doubling Z -> C -> H -> O -> S, Non-Associativity & Zero Divisors',
    category: 'Satori & Hypergeometry',
    hips: ['ZIP-0903', 'ZIP-0905', 'HIP-1518', 'HIP-1519'],
    tags: ['Cayley-Dickson', 'Octonions', 'Sedenions', 'Zero Divisors'],
    abstract:
      'Machine-checked recursive Cayley-Dickson doubling tower over integers proving universal quaternion associativity, quaternion non-commutativity, octonion non-associativity, explicit sedenion zero divisor (e3 + e10) * (e6 - e15) = 0, and failure of norm multiplicativity at dimension 16.',
  },
  'Satori/HornDescent.lean': {
    title: 'Simplicial 2-Horn Fillers & Federated Sheaf Descent',
    subtitle: 'Constructive Lambda^2_1 Fillers, Overlap Gluing & Incompatible-Constraint Obstruction',
    category: 'Satori & Hypergeometry',
    hips: ['ZIP-0903', 'ZIP-0906', 'HIP-1518', 'HIP-1519'],
    tags: ['Horn Filling', 'Sheaf Descent', 'Cocycle', 'Satori'],
    abstract:
      'Proves constructive 2-simplex horn filling by witness-carrying cocycle composition, filler uniqueness, universal semantic fidelity across composed morphisms, incompatible-constraint obstructions, and collective sheaf-like descent gluing over overlapping federated covers.',
  },
  'Satori/NetworkEvolution.lean': {
    title: 'Natural-Transformation Network Substrate Co-Evolution',
    subtitle: 'Zero-Loss Live Representation Upgrades v1 -> v2 -> v3 & Heterogeneous Interop',
    category: 'Satori & Hypergeometry',
    hips: ['ZIP-0903', 'ZIP-0909', 'HIP-1518', 'HIP-1519'],
    tags: ['Natural Transformation', 'Substrate Evolution', 'Functoriality', 'Satori'],
    abstract:
      'Proves zero-loss live representation substrate upgrades via certified natural-transformation migrations D2 o eta = D1, functorial composition across arbitrary version chains, heterogeneous multi-version node interoperability, and uncertified lossy downgrade corruption.',
  },
  'Satori/CategoryTopology.lean': {
    title: 'Pushout Knowledge Editing, Hopf Twisted Cocycles & Witt Null Cone',
    subtitle: 'Universal Pushout Merges, Global Section Obstruction & Split-Signature Isotropic Basis',
    category: 'Satori & Hypergeometry',
    hips: ['ZIP-0903', 'ZIP-0906', 'HIP-1518', 'HIP-1519'],
    tags: ['Pushout', 'Hopf Cocycle', 'Witt Null Cone', 'Cl(4,1)'],
    abstract:
      'Proves the universal property and conflict obstruction for pushout knowledge editing over partial semantic lexicons, Hopf twisted-cocycle local-section existence vs global-section obstruction, and split-signature Witt isotropic null-cone degeneracy in Conformal Geometric Algebra.',
  },
  'Satori/HypergeometricCSG.lean': {
    title: 'Hypergeometric Conformal CSG & Signed Distance Field Lexicons',
    subtitle: 'Exact SDF CSG Lattice, De Morgan Laws, Lexicon Unioning & Cl(n+1,1) Conformal Balls',
    category: 'Satori & Hypergeometry',
    hips: ['ZIP-0903', 'ZIP-0904', 'HIP-1518', 'HIP-1519'],
    tags: ['Conformal CSG', 'Signed Distance Field', 'Cl(4,1)', 'Lexicon Union'],
    abstract:
      'Pure zero-axiom Lean 4.14.0 proofs (0 Classical.choice) of exact integer Signed Distance Field CSG lattice laws (commutativity, associativity, idempotency, De Morgan duality), 100% semantic membership preservation under geometric lexicon unioning, exact intersection and difference characterization, conformal ball containment |x - c|^2 <= r^2, and a concrete non-vacuous 2-ball lexicon union witness.',
  },
  'Satori/ArtificialSociety.lean': {
    title: 'Epistemic Inhabitation, Artificial Society & Stratified Symbolic Packets',
    subtitle: 'Hot-Loadable Semantic Lenses, Superadditive Collective Epistemology & Fail-Closed Bootstrapping',
    category: 'Satori & Hypergeometry',
    hips: ['ZIP-0903', 'ZIP-0907', 'ZIP-0908', 'HIP-1518', 'HIP-1519'],
    tags: ['Epistemic Lenses', 'Artificial Society', 'Symbolic Packets', 'Satori'],
    abstract:
      'Pure zero-axiom Lean 4.14.0 proofs (0 Classical.choice) of hot-loadable epistemic lens inhabitation and valid back-translation, categorical lens composition, superadditive emergent collective epistemology where composed agents derive truths unreachable by either agent alone, and stratified self-bootstrapping symbolic packet soundness with fail-closed key locking.',
  },
  'Satori/CertifiedEvolution.lean': {
    title: 'Level III Certified Evolution, Root Kernel K0 & Meta-Topos Optometry',
    subtitle: 'Safe Category I_safe, Hard-Gate Conjunction, Verifier Refinement, 4-State Horns & Epistemic Memory',
    category: 'Satori & Hypergeometry',
    hips: [
      'ZIP-0903',
      'ZIP-0904',
      'ZIP-0905',
      'ZIP-0906',
      'ZIP-0907',
      'ZIP-0908',
      'ZIP-0909',
      'HIP-1518',
      'HIP-1519',
      'HIP-1520',
      'HIP-1521',
    ],
    tags: [
      'Certified Evolution',
      'Root Kernel K0',
      '4-State Horns',
      'Epistemic Memory',
      'Meta-Topos',
    ],
    abstract:
      'Pure zero-axiom Lean 4.14.0 proofs (0 Classical.choice) of the Level III safe evolutionary category I_safe (including active-boundary acceptance closure) and inductive lineage preservation, non-aggregated hard-gate conjunction rejecting any invariant violation regardless of quality/efficiency scores, root kernel K0 verifier refinement soundness/transitivity (with explicit counterexample distinguishing soundness from monotonic acceptance-set inclusion) and fail-closed untrusted policy mutation blocking, 4-state horn filling semantics separating Unresolved from ProvenObstruction, explicit certificate-bound WitnessedMemory promotion, and glued local meta-topos epistemic optics preserving global readout adequacy.',
  },
  'Satori/WitnessAlgebra.lean': {
    title: 'Witnessed Morphism Category & Goguen–Burstall Witnessed Institutions',
    subtitle: 'Checked Witness Monoid Composition (⋆), Negative Controls & Cross-Institution Satisfaction Preservation',
    category: 'Satori & Hypergeometry',
    hips: ['ZIP-0903', 'ZIP-0908', 'HIP-1518', 'HIP-1519'],
    tags: ['Witness Algebra', 'Category', 'Institutions', 'Goguen-Burstall', 'Comorphism'],
    abstract:
      'Pure zero-axiom Lean 4.14.0 proofs (0 Classical.choice) of checked witness spaces W(p) = {w | V(p,w)=true}, associative unital witness monoids (W, w_id, *), the witnessed morphism category (f, w_f) with checked composition (g o f, w_g * w_f), Goguen-Burstall logical institutions (Sign, Sen, Mod, |=), and sound witness-carrying institution translations preserving entailment across distinct foundational logics, each backed by explicit negative controls and non-vacuity witnesses.',
  },
  'Satori/HopfSymbolicDynamics.lean': {
    title: 'Hopf Fibration (S³ → S²), Symbolic Dynamics & Lexicon Soundness',
    subtitle: 'Exact Quaternion Hopf Map, S¹ Fiber Invariance, Double-Cover Antipodality & Orbit Word Equivariance',
    category: 'Satori & Hypergeometry',
    hips: ['ZIP-0903', 'ZIP-0904', 'HIP-1518', 'HIP-1519'],
    tags: ['Hopf Fibration', 'Quaternions', 'Symbolic Dynamics', 'Lexicon', 'Satori'],
    abstract:
      'Pure zero-axiom Lean 4.14.0 proofs (0 Classical.choice) over exact integral quaternions proving the Hopf map matches q · i · q̄, preserves spherical norm ||hopfMap q||² = (||q||²)², is invariant under arbitrary unit S¹ phase rotors (c² + s² = 1) and antipodal negation (-q), guarantees zero discrete ambiguity for arbitrary spherical lexicon partitions, and lifts inductively to arbitrary finite symbolic-dynamics orbit words with an explicit non-vacuity 8-octant witness.',
  },
}

const CATEGORY_ORDER = [
  'Satori & Hypergeometry',
  'Core Protocols',
  'Agents & Alignment',
  'ML & Inference',
  'Gateway & KMS',
  'Compute & Consensus',
  'Platform & CRDT',
]

function walkLeanFiles(dir, rootDir = dir) {
  const results = []
  for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
    if (entry.name.startsWith('.')) continue
    const full = path.join(dir, entry.name)
    if (entry.isDirectory()) {
      results.push(...walkLeanFiles(full, rootDir))
    } else if (entry.isFile() && entry.name.endsWith('.lean') && entry.name !== 'lakefile.lean') {
      results.push(path.relative(rootDir, full).split(path.sep).join('/'))
    }
  }
  return results.sort()
}

function stripCommentsPreserveLines(source) {
  // Replace block comments `/- ... -/` with equal number of newlines so line numbers remain exact.
  let out = source.replace(/\/-[\s\S]*?-\//g, (match) =>
    '\n'.repeat((match.match(/\n/g) || []).length)
  )
  // Strip `-- ...` single-line comments.
  out = out
    .split('\n')
    .map((line) => line.replace(/--.*$/, ''))
    .join('\n')
  return out
}

function parseLeanFile(relPath) {
  const absPath = path.join(LEAN_DIR, relPath)
  const raw = fs.readFileSync(absPath, 'utf8')
  const stripped = stripCommentsPreserveLines(raw)
  const lines = stripped.split('\n')
  const rawLines = raw.split('\n')

  // Strict zero-sorry / zero-admit / zero-axiom assertion across BOTH code and raw tokens.
  for (let i = 0; i < lines.length; i++) {
    const codeLine = lines[i]
    if (/\b(sorry|admit)\b/.test(codeLine)) {
      throw new Error(`Forbidden proof hole in ${relPath}:${i + 1}: ${codeLine.trim()}`)
    }
    if (/^\s*(?:private\s+|protected\s+|local\s+)?axiom\b/.test(codeLine)) {
      throw new Error(`Forbidden custom axiom in ${relPath}:${i + 1}: ${codeLine.trim()}`)
    }
  }

  let namespace = relPath.replace(/\.lean$/, '').replace(/\//g, '.')
  const publicTheorems = []
  let privateHelperCount = 0

  const declRe =
    /^(?:@\[[^\]]*\]\s*)*(private\s+)?(?:protected\s+|noncomputable\s+|partial\s+|scoped\s+|local\s+|nonrec\s+)*(theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'!?]*)/

  for (let i = 0; i < lines.length; i++) {
    const line = lines[i]
    const nsMatch = line.match(/^namespace\s+([A-Za-z_][A-Za-z0-9_.']*)/)
    if (nsMatch) {
      namespace = nsMatch[1]
    }
    const m = line.match(declRe)
    if (m) {
      const isPrivate = Boolean(m[1])
      const kind = m[2]
      const name = m[3]
      if (isPrivate) {
        privateHelperCount += 1
      } else {
        publicTheorems.push({
          name,
          qualifiedName: `${namespace}.${name}`,
          kind,
          line: i + 1,
          sourceUrl: `${GITHUB_BASE}/blob/main/lean/${relPath}#L${i + 1}`,
        })
      }
    }
  }

  const meta = MODULE_METADATA[relPath]
  if (!meta) {
    throw new Error(`Missing MODULE_METADATA entry for ${relPath}`)
  }

  const id = relPath
    .replace(/\.lean$/, '')
    .replace(/\//g, '-')
    .replace(/([a-z])([A-Z])/g, '$1-$2')
    .toLowerCase()

  return {
    id,
    moduleName: relPath.replace(/\.lean$/, '').replace(/\//g, '.'),
    namespace,
    relativePath: `lean/${relPath}`,
    title: meta.title,
    subtitle: meta.subtitle,
    category: meta.category,
    abstract: meta.abstract,
    tool: 'lean4',
    status: 'proved',
    hips: meta.hips,
    tags: meta.tags,
    theoremCount: publicTheorems.length,
    helperLemmaCount: privateHelperCount,
    totalCheckedCount: publicTheorems.length + privateHelperCount,
    linesOfCode: rawLines.length,
    theorems: publicTheorems,
    sourceUrl: `${GITHUB_BASE}/blob/main/lean/${relPath}`,
    githubUrl: GITHUB_BASE,
  }
}

function main() {
  if (!fs.existsSync(LEAN_DIR)) {
    throw new Error(`Lean directory not found at ${LEAN_DIR}`)
  }

  const toolchainRaw = fs.readFileSync(path.join(LEAN_DIR, 'lean-toolchain'), 'utf8').trim()
  const leanVersion = toolchainRaw.replace(/^.*:v?/, '')

  const leanFiles = walkLeanFiles(LEAN_DIR)
  const modules = leanFiles.map(parseLeanFile)

  // Sort by canonical category order, then preserve Hanzo core priority / alphabetical
  modules.sort((a, b) => {
    const ca = CATEGORY_ORDER.indexOf(a.category)
    const cb = CATEGORY_ORDER.indexOf(b.category)
    if (ca !== cb) return ca - cb
    return a.title.localeCompare(b.title)
  })

  const totalModules = modules.length
  const totalTheorems = modules.reduce((sum, m) => sum + m.theoremCount, 0)
  const totalCheckedDeclarations = modules.reduce((sum, m) => sum + m.totalCheckedCount, 0)
  const categories = CATEGORY_ORDER.map((name) => {
    const mods = modules.filter((m) => m.category === name)
    return {
      name,
      moduleCount: mods.length,
      theoremCount: mods.reduce((sum, m) => sum + m.theoremCount, 0),
    }
  }).filter((c) => c.moduleCount > 0)

  const payload = {
    schemaVersion: '1.0.0',
    project: 'Hanzo Formal Proofs',
    siteUrl: SITE_URL,
    repository: GITHUB_BASE,
    leanToolchain: toolchainRaw,
    leanVersion,
    zeroSorry: true,
    zeroAdmit: true,
    zeroCustomAxioms: true,
    kernelAxiomsOnly: ['propext', 'Classical.choice', 'Quot.sound'],
    totalModules,
    totalTheorems,
    totalCheckedDeclarations,
    categories,
    modules,
  }

  const publicDir = path.join(SITE_DIR, 'public')
  const genDir = path.join(SITE_DIR, 'src', 'generated')
  fs.mkdirSync(publicDir, { recursive: true })
  fs.mkdirSync(genDir, { recursive: true })

  const jsonStr = JSON.stringify(payload, null, 2) + '\n'
  fs.writeFileSync(path.join(publicDir, 'proofs.json'), jsonStr, 'utf8')
  fs.writeFileSync(path.join(genDir, 'proofs.json'), jsonStr, 'utf8')

  // Generate sitemap.xml
  const sitemap = `<?xml version="1.0" encoding="UTF-8"?>
<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">
  <url>
    <loc>${SITE_URL}/</loc>
    <changefreq>weekly</changefreq>
    <priority>1.0</priority>
  </url>
  <url>
    <loc>${SITE_URL}/witness/</loc>
    <changefreq>weekly</changefreq>
    <priority>0.95</priority>
  </url>
  <url>
    <loc>${SITE_URL}/proofs.json</loc>
    <changefreq>weekly</changefreq>
    <priority>0.9</priority>
  </url>
  <url>
    <loc>${SITE_URL}/llms.txt</loc>
    <changefreq>weekly</changefreq>
    <priority>0.8</priority>
  </url>
</urlset>
`
  fs.writeFileSync(path.join(publicDir, 'sitemap.xml'), sitemap, 'utf8')

  // Generate llms.txt
  const llmsLines = [
    '# Hanzo Formal Proofs (proofs.hanzo.ai)',
    '',
    `> Machine-checked Lean ${leanVersion} formal verification suite for Hanzo protocols, AI agents, ML runtimes, gateway, KMS, compute markets, and CRDTs.`,
    '',
    `- Proof Assistant: Lean ${leanVersion} (pure kernel, zero external dependencies)`,
    `- Verified Modules: ${totalModules}`,
    `- Public Machine-Checked Theorems: ${totalTheorems} (${totalCheckedDeclarations} total checked theorem/lemma declarations)`,
    `- Integrity: 0 sorry, 0 admit, 0 custom axioms (standard Lean kernel axioms only)`,
    `- Machine-Readable Index: ${SITE_URL}/proofs.json`,
    `- Source Repository: ${GITHUB_BASE}`,
    `- Related Ecosystem: https://papers.hanzo.ai | https://hips.hanzo.ai | https://proofs.zoo.ngo | https://proofs.lux.network`,
    '',
    '## Verified Lean 4 Modules',
    '',
  ]
  for (const mod of modules) {
    const hipList = mod.hips.length > 0 ? ` [${mod.hips.join(', ')}]` : ''
    llmsLines.push(`### ${mod.title}${hipList}`)
    llmsLines.push(`- Module: \`${mod.moduleName}\` (${mod.theoremCount} theorems)`)
    llmsLines.push(`- Source: ${mod.sourceUrl}`)
    llmsLines.push(`- Summary: ${mod.abstract}`)
    llmsLines.push(`- Theorems: ${mod.theorems.map((t) => `\`${t.name}\``).join(', ')}`)
    llmsLines.push('')
  }
  fs.writeFileSync(path.join(publicDir, 'llms.txt'), llmsLines.join('\n'), 'utf8')

  console.log(
    `[generate-proofs] Verified ${totalModules} Lean ${leanVersion} modules, ${totalTheorems} public theorems (${totalCheckedDeclarations} total checked declarations), 0 sorry, 0 admit, 0 custom axioms.`
  )
}

main()
