/-
  Proof of AI (PoAI) — Hanzo Native Consensus (HIP-0001, HIP-0024, HIP-0096, HIP-0101)

  $AI is the native currency on hanzo.network (chain ID 36963).
  Minted via Proof of Compute mining on the sovereign L1.
  Teleportable across chains via threshold lock-and-mint bridge.
-/

namespace Compute.PoAI

/-- Chain identifier -/
structure ChainId where
  id : Nat
  deriving DecidableEq, Repr

/-- Hanzo canonical chain (chain ID 36963) -/
def hanzoChain : ChainId := ⟨36963⟩

/-- Compute attestation from TEE (SGX/SEV/Blackwell CC) -/
structure ComputeProof where
  provider : Nat          -- validator/miner public key
  computeUnits : Nat      -- normalized GPU-hours
  taskHash : Nat          -- task specification hash
  resultHash : Nat        -- Merkle root of outputs
  teeAttestation : Bool   -- hardware attestation (NVIDIA CC, Intel SGX, AMD SEV)
  qualityScore : Nat      -- 0-1000 basis points
  chain : ChainId         -- which chain this was computed on
  deriving DecidableEq, Repr

/-- Quality threshold for mining reward -/
def miningThreshold : Nat := 500

/-- Is compute proof eligible for $AI mining? -/
def isMineable (p : ComputeProof) : Bool :=
  p.teeAttestation && decide (p.qualityScore ≥ miningThreshold)

/-- Mining reward calculation (purely accretive) -/
def miningReward (p : ComputeProof) (rewardRate : Nat) : Nat :=
  if isMineable p then p.computeUnits * rewardRate * p.qualityScore / 1000000
  else 0

/-- $AI supply state across all chains -/
structure AISupply where
  hanzoMinted : Nat        -- total minted on canonical chain
  totalTeleported : Nat    -- total teleported to other chains
  burned : Nat             -- burned during teleport-back
  deriving DecidableEq, Repr

/-- TEE REQUIRED: No attestation → no mining reward -/
theorem no_tee_no_mining (p : ComputeProof) (rate : Nat)
    (h : p.teeAttestation = false) :
    miningReward p rate = 0 := by
  simp [miningReward, isMineable, h]

/-- LOW QUALITY REJECTED: Below threshold → no mining reward -/
theorem low_quality_no_mining (p : ComputeProof) (rate : Nat)
    (h : p.qualityScore < miningThreshold) :
    miningReward p rate = 0 := by
  have hnot : ¬ (p.qualityScore ≥ miningThreshold) := by omega
  simp [miningReward, isMineable, hnot]

/-- REWARD BOUNDED: Reward scales with compute and never exceeds `computeUnits`
    when `rate ≤ 1000` and `qualityScore ≤ 1000`. -/
theorem reward_bounded (p : ComputeProof) (rate : Nat)
    (h : rate ≤ 1000) (hq : p.qualityScore ≤ 1000) :
    miningReward p rate ≤ p.computeUnits := by
  unfold miningReward
  split
  · have hrq : rate * p.qualityScore ≤ 1000000 :=
      Nat.le_trans (Nat.mul_le_mul h hq) (by decide)
    have hbound : p.computeUnits * rate * p.qualityScore ≤ 1000000 * p.computeUnits := by
      rw [Nat.mul_assoc, Nat.mul_comm 1000000 p.computeUnits]
      exact Nat.mul_le_mul_left p.computeUnits hrq
    exact Nat.div_le_of_le_mul hbound
  · exact Nat.zero_le _

/-- Teleport state: burn on source, mint on dest -/
structure TeleportOp where
  sourceChain : ChainId
  destChain : ChainId
  amount : Nat
  bridgeSigs : Nat        -- threshold signatures (7-of-11 per HIP-0101)
  bridgeThreshold : Nat   -- required threshold
  deriving DecidableEq, Repr

/-- Teleport is valid iff threshold signatures present and amount > 0 -/
def teleportValid (t : TeleportOp) : Bool :=
  decide (t.bridgeSigs ≥ t.bridgeThreshold) && decide (t.amount > 0)

/-- Apply a teleport to the supply -/
def applyTeleport (supply : AISupply) (t : TeleportOp) : AISupply :=
  if teleportValid t then
    { supply with totalTeleported := supply.totalTeleported + t.amount }
  else supply

/-- CONSERVATION: Teleport preserves total canonical minted supply -/
theorem teleport_conservation (supply : AISupply) (t : TeleportOp) :
    (applyTeleport supply t).hanzoMinted = supply.hanzoMinted := by
  unfold applyTeleport
  split <;> rfl

/-- THRESHOLD: Teleport requires sufficient bridge signatures -/
theorem teleport_needs_threshold (t : TeleportOp)
    (h : t.bridgeSigs < t.bridgeThreshold) :
    teleportValid t = false := by
  have hnot : ¬ (t.bridgeSigs ≥ t.bridgeThreshold) := by omega
  simp [teleportValid, hnot]

/-- Well-formed cross-chain supply invariant -/
def wellFormed (supply : AISupply) : Prop :=
  supply.totalTeleported + supply.burned ≤ supply.hanzoMinted

/-- CANONICAL ROOT: All teleported $AI is bounded by canonical minted supply minus burned -/
theorem canonical_root (supply : AISupply) (wf : wellFormed supply) :
    supply.totalTeleported ≤ supply.hanzoMinted - supply.burned := by
  unfold wellFormed at wf
  omega

/-- ZERO AMOUNT REJECTED -/
theorem zero_teleport_invalid (t : TeleportOp) (h : t.amount = 0) :
    teleportValid t = false := by
  simp [teleportValid, h]

end Compute.PoAI
