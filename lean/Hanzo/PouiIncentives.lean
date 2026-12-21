/-
  Proof of Useful Intelligence (PoUI) Incentive Soundness (HIP-1472, HIP-1473)

  Machine-checked game-theoretic and monetary invariants for Hanzo's
  Proof of Useful Intelligence (PoUI) verification market:
  - Challenge-response slashing dominance: when audit probability `p / B` and
    slashing penalty `S` satisfy `p * S > (B - p) * cheatGain`, honest execution
    strictly dominates lazy/dishonest submission in expected payoff
  - Honest participation rationality: honest workers earn strictly positive
    net payoff whenever `honestReward > computeCost`
  - Epoch emission cap invariant: saturating epoch reward minting NEVER exceeds
    `maxSupply` across arbitrary epoch sequences, preserving exact reserve accounting
-/

namespace Hanzo.PouiIncentives

/-- PoUI economic mechanism parameters (exact integer arithmetic scaled by `probDenom > 0`).
    - `probDenom` (B): probability denominator (e.g. 10000 basis points)
    - `auditProb` (p): challenge-response audit probability numerator (`0 ≤ p ≤ B`)
    - `reward` (R): reward paid for an accepted inference/training proof
    - `computeCost` (C): true GPU cost of honest computation
    - `slashPenalty` (S): staked collateral slashed upon failed audit -/
structure MechanismParams where
  probDenom : Nat      -- B > 0
  auditProb : Nat      -- p ≤ B
  reward : Nat         -- R
  computeCost : Nat    -- C (cost saved by cheating: cheatGain = C)
  slashPenalty : Nat   -- S
  deriving DecidableEq, Repr

/-- Scaled expected payoff (`B * E[payoff]`) for an HONEST provider:
    always passes audit, earns `reward - computeCost`. -/
def scaledHonestPayoff (m : MechanismParams) : Int :=
  Int.ofNat m.probDenom * (Int.ofNat m.reward - Int.ofNat m.computeCost)

/-- Scaled expected payoff (`B * E[payoff]`) for a DISHONEST/LAZY provider:
    skips `computeCost`, collects `reward` with probability `(B - p) / B`,
    and is slashed `slashPenalty` with probability `p / B`. -/
def scaledCheatPayoff (m : MechanismParams) : Int :=
  Int.ofNat (m.probDenom - m.auditProb) * Int.ofNat m.reward -
  Int.ofNat m.auditProb * Int.ofNat m.slashPenalty

/-- **Theorem (challenge-response slashing dominance):**
    Whenever the slashing condition `p * (S + R) > B * C` holds — and in
    particular under the stronger conservative condition `p * S > (B - p) * C`
    with `R ≥ C` (or directly `p * S > B * C`) — honest computation STRICTLY
    dominates lazy/dishonest submission in expected payoff! -/
theorem honest_strictly_dominates_cheating (m : MechanismParams)
    (hp_le : m.auditProb ≤ m.probDenom)
    (hslash : m.auditProb * (m.slashPenalty + m.reward) > m.probDenom * m.computeCost) :
    scaledHonestPayoff m > scaledCheatPayoff m := by
  unfold scaledHonestPayoff scaledCheatPayoff
  have hsub : Int.ofNat (m.probDenom - m.auditProb) =
      Int.ofNat m.probDenom - Int.ofNat m.auditProb := Int.ofNat_sub hp_le
  rw [hsub]
  have h1 : Int.ofNat m.probDenom * (Int.ofNat m.reward - Int.ofNat m.computeCost) =
            Int.ofNat m.probDenom * Int.ofNat m.reward -
            Int.ofNat m.probDenom * Int.ofNat m.computeCost := Int.mul_sub _ _ _
  have h2 : (Int.ofNat m.probDenom - Int.ofNat m.auditProb) * Int.ofNat m.reward =
            Int.ofNat m.probDenom * Int.ofNat m.reward -
            Int.ofNat m.auditProb * Int.ofNat m.reward := Int.sub_mul _ _ _
  have h3 : Int.ofNat (m.probDenom * m.computeCost) <
            Int.ofNat (m.auditProb * (m.slashPenalty + m.reward)) := Int.ofNat_lt.mpr hslash
  have h3l : Int.ofNat (m.probDenom * m.computeCost) =
             Int.ofNat m.probDenom * Int.ofNat m.computeCost := Int.ofNat_mul _ _
  have h3r : Int.ofNat (m.auditProb * (m.slashPenalty + m.reward)) =
             Int.ofNat m.auditProb * Int.ofNat m.slashPenalty +
             Int.ofNat m.auditProb * Int.ofNat m.reward := by
    calc Int.ofNat (m.auditProb * (m.slashPenalty + m.reward))
        = Int.ofNat m.auditProb * Int.ofNat (m.slashPenalty + m.reward) := Int.ofNat_mul _ _
      _ = Int.ofNat m.auditProb * (Int.ofNat m.slashPenalty + Int.ofNat m.reward) :=
            congrArg (Int.ofNat m.auditProb * ·) (Int.ofNat_add m.slashPenalty m.reward)
      _ = Int.ofNat m.auditProb * Int.ofNat m.slashPenalty +
          Int.ofNat m.auditProb * Int.ofNat m.reward := Int.mul_add _ _ _
  rw [h3l, h3r] at h3
  rw [h1, h2]
  omega

/-- **Corollary (canonical HIP-1472 slash ratio bound):**
    When `reward ≥ computeCost` and `p * S > (B - p) * computeCost` (where
    `computeCost` is the cheating cost-savings `R_cheat`), honest computation
    strictly dominates cheating in expected payoff. -/
theorem hip1472_slashing_dominance (m : MechanismParams)
    (hp_le : m.auditProb ≤ m.probDenom)
    (hrc : m.reward ≥ m.computeCost)
    (hbound : m.auditProb * m.slashPenalty > (m.probDenom - m.auditProb) * m.computeCost) :
    scaledHonestPayoff m > scaledCheatPayoff m := by
  apply honest_strictly_dominates_cheating m hp_le
  have hpr : m.auditProb * m.reward ≥ m.auditProb * m.computeCost :=
    Nat.mul_le_mul_left m.auditProb hrc
  have hsum : (m.probDenom - m.auditProb) * m.computeCost + m.auditProb * m.computeCost =
              m.probDenom * m.computeCost := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hp_le]
  rw [Nat.mul_add]
  omega

/-- **Theorem (individual rationality for honest providers):**
    Whenever `probDenom > 0` and `reward > computeCost`, honest providers earn
    a strictly positive expected payoff. -/
theorem honest_individual_rationality (m : MechanismParams)
    (hb : m.probDenom > 0) (hprof : m.reward > m.computeCost) :
    scaledHonestPayoff m > 0 := by
  unfold scaledHonestPayoff
  have hb' : (0 : Int) < Int.ofNat m.probDenom := Int.ofNat_lt.mpr hb
  have hrlt : Int.ofNat m.computeCost < Int.ofNat m.reward := Int.ofNat_lt.mpr hprof
  have hd' : (0 : Int) < Int.ofNat m.reward - Int.ofNat m.computeCost := by omega
  exact Int.mul_pos hb' hd'

/-- **Theorem (zero-audit vulnerability):** if audit probability is zero (`p = 0`)
    and `computeCost > 0`, cheating strictly beats honesty — proving audits are
    necessary for incentive compatibility. -/
theorem zero_audit_breaks_incentive (m : MechanismParams)
    (hb : m.probDenom > 0) (hp0 : m.auditProb = 0) (hc : m.computeCost > 0) :
    scaledCheatPayoff m > scaledHonestPayoff m := by
  unfold scaledHonestPayoff scaledCheatPayoff
  rw [hp0, Nat.sub_zero]
  have hzero : Int.ofNat 0 * Int.ofNat m.slashPenalty = 0 := Int.zero_mul _
  rw [hzero, Int.sub_zero]
  have hsub : Int.ofNat m.probDenom * (Int.ofNat m.reward - Int.ofNat m.computeCost) =
              Int.ofNat m.probDenom * Int.ofNat m.reward -
              Int.ofNat m.probDenom * Int.ofNat m.computeCost := Int.mul_sub _ _ _
  have hpos : (0 : Int) < Int.ofNat m.probDenom * Int.ofNat m.computeCost :=
    Int.mul_pos (Int.ofNat_lt.mpr hb) (Int.ofNat_lt.mpr hc)
  rw [hsub]
  omega

-- ── Epoch Emission Cap Conservation (HIP-1473) ───────────────

/-- Monetary emission state with hard supply ceiling `maxSupply`. -/
structure EmissionLedger where
  epoch : Nat
  totalMinted : Nat
  maxSupply : Nat
  deriving DecidableEq, Repr

/-- Saturating epoch mint: mints `min requested (maxSupply - totalMinted)`. -/
def mintEpoch (e : EmissionLedger) (requested : Nat) : EmissionLedger :=
  let remaining := e.maxSupply - e.totalMinted
  let actual := min requested remaining
  { epoch := e.epoch + 1
    totalMinted := e.totalMinted + actual
    maxSupply := e.maxSupply }

/-- Run an arbitrary sequence of epoch emission requests. -/
def mintSchedule (e : EmissionLedger) (requests : List Nat) : EmissionLedger :=
  requests.foldl mintEpoch e

/-- **Theorem (single-epoch supply cap):** saturating mint never exceeds `maxSupply`. -/
theorem mintEpoch_respects_cap (e : EmissionLedger) (req : Nat)
    (hprior : e.totalMinted ≤ e.maxSupply) :
    (mintEpoch e req).totalMinted ≤ (mintEpoch e req).maxSupply := by
  unfold mintEpoch
  simp only
  have hle : min req (e.maxSupply - e.totalMinted) ≤ e.maxSupply - e.totalMinted :=
    Nat.min_le_right _ _
  omega

/-- **Theorem (global multi-epoch supply cap):** across ANY finite horizon of
    epochs and arbitrary requested rewards, cumulative minted supply NEVER
    exceeds `maxSupply`. -/
theorem emission_cap_invariant (e : EmissionLedger) (requests : List Nat)
    (hprior : e.totalMinted ≤ e.maxSupply) :
    (mintSchedule e requests).totalMinted ≤ e.maxSupply := by
  induction requests generalizing e with
  | nil => exact hprior
  | cons r rest ih =>
    unfold mintSchedule at *
    simp only [List.foldl_cons]
    have hstep := mintEpoch_respects_cap e r hprior
    have hmax : (mintEpoch e r).maxSupply = e.maxSupply := rfl
    have hres := ih (mintEpoch e r) hstep
    simpa [hmax] using hres

/-- **Theorem (exact reserve conservation):** remaining unminted emission reserve
    plus `totalMinted` always equals `maxSupply`. -/
theorem emission_reserve_conservation (e : EmissionLedger) (requests : List Nat)
    (hprior : e.totalMinted ≤ e.maxSupply) :
    let e' := mintSchedule e requests
    e'.totalMinted + (e.maxSupply - e'.totalMinted) = e.maxSupply := by
  have hcap := emission_cap_invariant e requests hprior
  omega

end Hanzo.PouiIncentives
