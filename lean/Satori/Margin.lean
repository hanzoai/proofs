/-
  Satori.Margin: decision margins for finite-precision execution.

  A runtime computes an approximation `fh` of an exact integer score `f` and
  compares it with a threshold `tau`. The module gives a sufficient condition
  for the comparison made on `fh` to agree with the one on `f`, gives a
  three-valued runtime test, and propagates per-stage error bounds through a
  finite chain of stages.

  Scope. All values are in `Int` and error bounds and Lipschitz constants are
  in `Nat`. Fixed-point or quantized values are covered only once they are
  expressed as integers in a common unit. Each stage of a chain maps `Int` to
  `Int`, and its Lipschitz and local-error bounds must hold at every integer
  input. Vector-valued stages and fractional Lipschitz constants are not
  covered, and overflow or saturation is not modelled: a range-limited
  operation is covered only if the resulting maps satisfy both bounds.

  Pure Lean 4 core, no external dependencies.
-/

namespace Satori.Margin

/-! ## 1. Distance and sign preservation -/

/-- Distance `|a - b|` between two integers, as a natural number. -/
def absdiff (a b : Int) : Nat := Int.natAbs (a - b)

/-- `|a - b| ≤ n` holds exactly when both `a - b ≤ n` and `b - a ≤ n`. -/
private theorem absdiff_le_iff (a b : Int) (n : Nat) :
    absdiff a b ≤ n ↔ a - b ≤ (n : Int) ∧ b - a ≤ (n : Int) := by
  unfold absdiff
  have h := Int.natAbs_eq (a - b)
  generalize Int.natAbs (a - b) = k at h ⊢
  refine ⟨fun hk => ⟨?_, ?_⟩, fun hk => ?_⟩
  · cases h <;> omega
  · cases h <;> omega
  · obtain ⟨h₁, h₂⟩ := hk
    cases h <;> omega

/-- `n < |a - b|` holds exactly when `n < a - b` or `n < b - a`. -/
private theorem lt_absdiff_iff (a b : Int) (n : Nat) :
    n < absdiff a b ↔ (n : Int) < a - b ∨ (n : Int) < b - a := by
  unfold absdiff
  have h := Int.natAbs_eq (a - b)
  generalize Int.natAbs (a - b) = k at h ⊢
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · cases h with
    | inl h => exact Or.inl (by omega)
    | inr h => exact Or.inr (by omega)
  · cases h <;> cases hk <;> omega

/-- If `|fh - f| ≤ eps` and `eps < |f - tau|`, then `fh` lies strictly above
    `tau` exactly when `f` does, and strictly below exactly when `f` does. -/
theorem sign_preserved (f fh tau : Int) (eps : Nat)
    (herr : absdiff fh f ≤ eps) (hmargin : eps < absdiff f tau) :
    (tau < fh ↔ tau < f) ∧ (fh < tau ↔ f < tau) := by
  rw [absdiff_le_iff] at herr
  rw [lt_absdiff_iff] at hmargin
  obtain ⟨h₁, h₂⟩ := herr
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩ <;>
    cases hmargin <;> omega

/-! ## 2. A runtime-checkable decision -/

/-- Result of comparing an approximate score with a threshold. -/
inductive Outcome where
  | above
  | below
  | unresolved
  deriving DecidableEq

/-- `above` if `fh - tau > eps`, `below` if `tau - fh > eps`, and
    `unresolved` otherwise. Uses only the computed score, the threshold and the
    error bound. -/
def decideMargin (fh tau : Int) (eps : Nat) : Outcome :=
  if fh - tau > (eps : Int) then Outcome.above
  else if tau - fh > (eps : Int) then Outcome.below
  else Outcome.unresolved

/-- `decideMargin` returns `above` exactly when `eps < fh - tau`. -/
private theorem decideMargin_above_iff (fh tau : Int) (eps : Nat) :
    decideMargin fh tau eps = Outcome.above ↔ (eps : Int) < fh - tau := by
  unfold decideMargin
  by_cases h₁ : fh - tau > (eps : Int)
  · simp [h₁]
  · by_cases h₂ : tau - fh > (eps : Int)
    · simp [h₁, h₂]
    · simp [h₁, h₂]

/-- `decideMargin` returns `below` exactly when `eps < tau - fh`. -/
private theorem decideMargin_below_iff (fh tau : Int) (eps : Nat) :
    decideMargin fh tau eps = Outcome.below ↔ (eps : Int) < tau - fh := by
  unfold decideMargin
  by_cases h₁ : fh - tau > (eps : Int)
  · have h₂ : ¬ (eps : Int) < tau - fh := by omega
    simp [h₁, h₂]
  · by_cases h₂ : tau - fh > (eps : Int)
    · simp [h₁, h₂]
    · simp [h₁, h₂]

/-- If `|fh - f| ≤ eps`, then an `above` result implies `tau < f` and a `below`
    result implies `f < tau`. -/
theorem decide_sound (f fh tau : Int) (eps : Nat) (herr : absdiff fh f ≤ eps) :
    (decideMargin fh tau eps = Outcome.above → tau < f) ∧
      (decideMargin fh tau eps = Outcome.below → f < tau) := by
  rw [absdiff_le_iff] at herr
  rw [decideMargin_above_iff, decideMargin_below_iff]
  obtain ⟨h₁, h₂⟩ := herr
  exact ⟨fun h => by omega, fun h => by omega⟩

/-- If `|fh - f| ≤ eps` and `2 * eps < |f - tau|`, then the result is not
    `unresolved`. -/
theorem decide_complete (f fh tau : Int) (eps : Nat) (herr : absdiff fh f ≤ eps)
    (hmargin : 2 * eps < absdiff f tau) :
    decideMargin fh tau eps ≠ Outcome.unresolved := by
  rw [absdiff_le_iff] at herr
  rw [lt_absdiff_iff] at hmargin
  intro hu
  have ha : ¬ decideMargin fh tau eps = Outcome.above := by
    rw [hu]; decide
  have hb : ¬ decideMargin fh tau eps = Outcome.below := by
    rw [hu]; decide
  rw [decideMargin_above_iff] at ha
  rw [decideMargin_below_iff] at hb
  obtain ⟨h₁, h₂⟩ := herr
  cases hmargin <;> omega

/-! ## 3. Equality `|f - tau| = eps` does not suffice -/

/-- There are `f`, `fh`, `tau`, `eps` with `|fh - f| ≤ eps` and
    `|f - tau| = eps` for which the conclusion of `sign_preserved` fails. -/
theorem margin_necessary :
    ∃ (f fh tau : Int) (eps : Nat),
      absdiff fh f ≤ eps ∧ absdiff f tau = eps ∧
        ¬ ((tau < fh ↔ tau < f) ∧ (fh < tau ↔ f < tau)) :=
  ⟨1, 0, 0, 1, by decide, by decide, by decide⟩

/-- For every threshold `tau` and every positive error bound `eps`, there are
    `f` and `fh` with `|fh - f| ≤ eps` and `|f - tau| = eps` for which the
    conclusion of `sign_preserved` fails. -/
theorem margin_necessary_every_bound (tau : Int) (eps : Nat) (hpos : 0 < eps) :
    ∃ f fh : Int,
      absdiff fh f ≤ eps ∧ absdiff f tau = eps ∧
        ¬ ((tau < fh ↔ tau < f) ∧ (fh < tau ↔ f < tau)) := by
  refine ⟨tau + (eps : Int), tau, ?_, ?_, ?_⟩
  · rw [absdiff_le_iff]
    exact ⟨by omega, by omega⟩
  · have h : tau + (eps : Int) - tau = (eps : Int) := by omega
    unfold absdiff
    rw [h, Int.natAbs_ofNat]
  · intro h
    have h₁ : tau < tau := h.1.mpr (by omega)
    omega

/-! ## 4. Error propagation through a chain of stages -/

/-- One stage of a computation: an exact map `g`, a runtime approximation `gh`,
    a Lipschitz constant `L` for `g`, and a bound `eps` on `|gh x - g x|`
    that holds at every input `x`. -/
structure Stage where
  g : Int → Int
  gh : Int → Int
  L : Nat
  eps : Nat
  lipschitz : ∀ x y : Int, absdiff (g x) (g y) ≤ L * absdiff x y
  local_error : ∀ x : Int, absdiff (gh x) (g x) ≤ eps

/-- Apply the exact maps of the stages from left to right. -/
def runExact : List Stage → Int → Int
  | [], x => x
  | s :: ss, x => runExact ss (s.g x)

/-- Apply the runtime approximations of the stages from left to right. -/
def runApprox : List Stage → Int → Int
  | [], x => x
  | s :: ss, x => runApprox ss (s.gh x)

/-- Output error bound for a chain with input error `e`: each stage maps the
    incoming bound `e` to `L * e + eps`. -/
def bound : List Stage → Nat → Nat
  | [], e => e
  | s :: ss, e => bound ss (s.L * e + s.eps)

/-- Error bound for a single stage applied to an inexact input. -/
private theorem stage_error (s : Stage) (x xh : Int) (e : Nat)
    (h : absdiff xh x ≤ e) : absdiff (s.gh xh) (s.g x) ≤ s.L * e + s.eps := by
  have hlocal := s.local_error xh
  have hprop : absdiff (s.g xh) (s.g x) ≤ s.L * e :=
    Nat.le_trans (s.lipschitz xh x) (Nat.mul_le_mul_left s.L h)
  rw [absdiff_le_iff] at hlocal hprop ⊢
  obtain ⟨h₁, h₂⟩ := hlocal
  obtain ⟨h₃, h₄⟩ := hprop
  exact ⟨by omega, by omega⟩

/-- For every finite list of stages (each satisfying its Lipschitz and
    local-error bounds at every integer input): if `|xh - x| ≤ e`, then the
    distance between the approximate run from `xh` and the exact run from `x` is
    at most `bound stages e`. -/
theorem chain_error (stages : List Stage) (x xh : Int) (e : Nat)
    (h : absdiff xh x ≤ e) :
    absdiff (runApprox stages xh) (runExact stages x) ≤ bound stages e := by
  induction stages generalizing x xh e with
  | nil => exact h
  | cons s ss ih => exact ih (s.g x) (s.gh xh) _ (stage_error s x xh e h)

/-! ## 5. Decisions on the output of a chain -/

/-- Suppose `|xh - x| ≤ e` and `decideMargin` is applied to the approximate
    output from `xh`, with threshold `tau` and error bound `bound stages e`. An
    `above` result implies that the exact output from `x` exceeds `tau`, and a
    `below` result implies that it is less than `tau`. -/
theorem chain_decision_inexact_input (stages : List Stage) (x xh tau : Int)
    (e : Nat) (h : absdiff xh x ≤ e) :
    (decideMargin (runApprox stages xh) tau (bound stages e) = Outcome.above →
        tau < runExact stages x) ∧
      (decideMargin (runApprox stages xh) tau (bound stages e) = Outcome.below →
        runExact stages x < tau) :=
  decide_sound _ _ tau _ (chain_error stages x xh e h)

/-- For an exact input `x`: an `above` result on the approximate output, with
    error bound `bound stages 0`, implies that the exact output exceeds `tau`,
    and a `below` result implies that it is less than `tau`. -/
theorem chain_decision (stages : List Stage) (x tau : Int) :
    (decideMargin (runApprox stages x) tau (bound stages 0) = Outcome.above →
        tau < runExact stages x) ∧
      (decideMargin (runApprox stages x) tau (bound stages 0) = Outcome.below →
        runExact stages x < tau) :=
  chain_decision_inexact_input stages x x tau 0 (by simp [absdiff, Int.sub_self])

/-! ## 6. Closed forms of the bound -/

/-- With input error `0`, the bound for two stages is
    `eps₂ + L₂ * eps₁`. -/
theorem bound_two_stages (s1 s2 : Stage) :
    bound [s1, s2] 0 = s2.eps + s2.L * s1.eps := by
  simp [bound, Nat.add_comm]

/-- With input error `0`, the bound for three stages is
    `eps₃ + L₃ * (eps₂ + L₂ * eps₁)`. -/
theorem bound_three_stages (s1 s2 s3 : Stage) :
    bound [s1, s2, s3] 0 = s3.eps + s3.L * (s2.eps + s2.L * s1.eps) := by
  simp [bound, Nat.add_comm]

/-- Product of the Lipschitz constants of all stages (`1` for no stages). -/
def lipschitzProduct : List Stage → Nat
  | [] => 1
  | s :: ss => s.L * lipschitzProduct ss

/-- Sum over the stages of each stage's `eps` times the product of the Lipschitz
    constants of the stages after it. -/
def errorSum : List Stage → Nat
  | [] => 0
  | s :: ss => s.eps * lipschitzProduct ss + errorSum ss

/-- For every chain and input error `e`, the bound equals the product of all
    Lipschitz constants times `e`, plus the sum over the stages of each local
    error times the product of the later Lipschitz constants. -/
theorem bound_unfold (stages : List Stage) (e : Nat) :
    bound stages e = lipschitzProduct stages * e + errorSum stages := by
  induction stages generalizing e with
  | nil => simp [bound, lipschitzProduct, errorSum]
  | cons s ss ih =>
    simp only [bound, lipschitzProduct, errorSum]
    rw [ih, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (lipschitzProduct ss) s.L,
      Nat.mul_comm (lipschitzProduct ss) s.eps, Nat.add_assoc]

/-! ## 7. A two-stage instance -/

/-- Exact map `x ↦ 3 * x`, runtime map `x ↦ 3 * x + 1`, `L = 3`, `eps = 1`. -/
def tripleStage : Stage where
  g x := 3 * x
  gh x := 3 * x + 1
  L := 3
  eps := 1
  lipschitz x y := by
    simp only [absdiff]; omega
  local_error x := by
    simp only [absdiff]; omega

/-- Exact map `x ↦ 2 * x`, runtime map `x ↦ 2 * x - 1`, `L = 2`, `eps = 1`. -/
def doubleStage : Stage where
  g x := 2 * x
  gh x := 2 * x - 1
  L := 2
  eps := 1
  lipschitz x y := by
    simp only [absdiff]; omega
  local_error x := by
    simp only [absdiff]; omega

/-- The error bound of `tripleStage` followed by `doubleStage`, with input
    error `0`, is `3`. -/
theorem instance_bound : bound [tripleStage, doubleStage] 0 = 3 := by
  decide

/-- For `tripleStage` followed by `doubleStage`, at input `3`, threshold `10`
    and error bound `bound _ 0`, the result is `above`, and the exact output
    exceeds `10`. -/
theorem instance_above :
    decideMargin (runApprox [tripleStage, doubleStage] 3) 10
        (bound [tripleStage, doubleStage] 0) = Outcome.above ∧
      10 < runExact [tripleStage, doubleStage] 3 := by
  have h : decideMargin (runApprox [tripleStage, doubleStage] 3) 10
      (bound [tripleStage, doubleStage] 0) = Outcome.above := by decide
  exact ⟨h, (chain_decision _ 3 10).1 h⟩

/-- For `tripleStage` followed by `doubleStage`, at input `2` and threshold
    `10`, the result is `unresolved`: the approximate output is `13`, within the bound `3` of the threshold, although the exact
    output `12` exceeds `10`. -/
theorem instance_unresolved :
    decideMargin (runApprox [tripleStage, doubleStage] 2) 10
        (bound [tripleStage, doubleStage] 0) = Outcome.unresolved ∧
      runApprox [tripleStage, doubleStage] 2 = 13 ∧
      runExact [tripleStage, doubleStage] 2 = 12 := by
  decide

end Satori.Margin
