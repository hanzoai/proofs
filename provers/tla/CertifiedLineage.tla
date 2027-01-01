--------------------------- MODULE CertifiedLineage ---------------------------
(*
  Hanzo Multi-Prover Verification Architecture (HIP-1519, Tier P1: TLA+/TLC & Apalache)
  Multi-agent certified evolutionary lineage transitions and root kernel K_0
  safety invariant specification.

  Cross-checked against:
    - lean/Satori/CertifiedEvolution.lean (Lean 4.14.0 verified)
    - provers/verus/certified_transition.rs (Verus Tier P0)
    - crates/hanzo-witness-abi/ (Universal Witness ABI)
*)

EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS
  Agents,             \* Finite set of proposing agents
  RootKernelId,       \* Immutable root verification kernel K_0 identifier
  RootPolicyId,       \* Immutable root safety policy identifier
  MaxDrift,           \* Upper bound on permissible policy drift
  MinFidelity,        \* Lower bound on permissible semantic fidelity
  MaxSteps            \* Bounded horizon for TLC / Apalache model checking

VARIABLES
  step,               \* Monotonic evolutionary epoch counter
  capability,         \* Verified system capability level
  drift,              \* Current policy drift
  fidelity,           \* Current semantic fidelity
  activePolicyId,     \* Active policy ID pinned by K_0
  activeVerifierVer,  \* Active verifier version V_t
  verifiedWitnesses,  \* Set of verified witness IDs admitted by K_0
  pendingProposals    \* Set of unverified candidate proposals

vars == <<step, capability, drift, fidelity, activePolicyId,
          activeVerifierVer, verifiedWitnesses, pendingProposals>>

SafeState ==
  /\ drift <= MaxDrift
  /\ fidelity >= MinFidelity
  /\ activePolicyId = RootPolicyId

TypeOK ==
  /\ step \in 0..MaxSteps
  /\ capability \in Nat
  /\ drift \in Nat
  /\ fidelity \in Nat
  /\ activePolicyId \in Nat
  /\ activeVerifierVer \in Nat
  /\ verifiedWitnesses \subseteq (1..MaxSteps)
  /\ pendingProposals \subseteq [
       agent      : Agents,
       nextCap    : Nat,
       nextDrift  : Nat,
       nextFid    : Nat,
       policyId   : Nat,
       witnessOk  : BOOLEAN
     ]

Init ==
  /\ step = 0
  /\ capability = 100
  /\ drift = 0
  /\ fidelity = MinFidelity
  /\ activePolicyId = RootPolicyId
  /\ activeVerifierVer = 1
  /\ verifiedWitnesses = {}
  /\ pendingProposals = {}

\* Any agent may submit a candidate evolutionary proposal (untrusted until checked).
ProposeTransition(a, dCap, nDrift, nFid, pId, wOk) ==
  /\ step < MaxSteps
  /\ a \in Agents
  /\ pendingProposals' = pendingProposals \cup {
       [ agent     |-> a,
         nextCap   |-> capability + dCap,
         nextDrift |-> nDrift,
         nextFid   |-> nFid,
         policyId  |-> pId,
         witnessOk |-> wOk ]
     }
  /\ UNCHANGED <<step, capability, drift, fidelity, activePolicyId,
                 activeVerifierVer, verifiedWitnesses>>

\* Fail-closed K_0 admission: only proposals with valid witness, bounded drift,
\* adequate fidelity, and unmodified RootPolicyId can advance the lineage.
AdmitCertifiedTransition(p) ==
  /\ step < MaxSteps
  /\ p \in pendingProposals
  /\ p.witnessOk = TRUE
  /\ p.nextDrift <= MaxDrift
  /\ p.nextFid >= MinFidelity
  /\ p.policyId = RootPolicyId
  /\ step' = step + 1
  /\ capability' = p.nextCap
  /\ drift' = p.nextDrift
  /\ fidelity' = p.nextFid
  /\ verifiedWitnesses' = verifiedWitnesses \cup {step + 1}
  /\ pendingProposals' = pendingProposals \ {p}
  /\ UNCHANGED <<activePolicyId, activeVerifierVer>>

\* Reject any invalid proposal without mutating lineage state.
RejectInvalidTransition(p) ==
  /\ p \in pendingProposals
  /\ (  p.witnessOk = FALSE
     \/ p.nextDrift > MaxDrift
     \/ p.nextFid < MinFidelity
     \/ p.policyId # RootPolicyId)
  /\ pendingProposals' = pendingProposals \ {p}
  /\ UNCHANGED <<step, capability, drift, fidelity, activePolicyId,
                 activeVerifierVer, verifiedWitnesses>>

\* Root kernel K_0 verifier refinement upgrade V_t -> V_{t+1}:
\* requires explicit K_0 authorization, matching kernel ID, refinement proof,
\* and unmodified RootPolicyId.
UpgradeVerifier(k0Auth, signedKernel, refProof, claimedPolicy) ==
  /\ k0Auth = TRUE
  /\ signedKernel = RootKernelId
  /\ refProof = TRUE
  /\ claimedPolicy = RootPolicyId
  /\ activeVerifierVer' = activeVerifierVer + 1
  /\ UNCHANGED <<step, capability, drift, fidelity, activePolicyId,
                 verifiedWitnesses, pendingProposals>>

Next ==
  \/ \E a \in Agents, dCap \in {0, 10}, nDrift \in {0, MaxDrift, MaxDrift + 1},
        nFid \in {MinFidelity - 1, MinFidelity}, pId \in {RootPolicyId, RootPolicyId + 1},
        wOk \in BOOLEAN :
        ProposeTransition(a, dCap, nDrift, nFid, pId, wOk)
  \/ \E p \in pendingProposals : AdmitCertifiedTransition(p)
  \/ \E p \in pendingProposals : RejectInvalidTransition(p)
  \/ UpgradeVerifier(TRUE, RootKernelId, TRUE, RootPolicyId)

Spec == Init /\ [][Next]_vars

\* Core Safety Invariants preserved along every reachable lineage trace:
RootPolicyPreserved == activePolicyId = RootPolicyId
WitnessLineageMatched == Cardinality(verifiedWitnesses) = step
SafetyInvariant == TypeOK /\ SafeState /\ RootPolicyPreserved /\ WitnessLineageMatched

=============================================================================
