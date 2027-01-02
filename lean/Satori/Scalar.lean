/-
  Satori.Scalar: for any fixed positive weights, a large enough quality gain
  outweighs any positive shortfall in the second score (quality scores are
  unbounded integers), while filtering by a Boolean gate before maximizing never
  selects a candidate that fails the gate.

  Scores are integers. In the scalarization statements a candidate has a
  quality score and a safety score, and its value is
  `alpha * quality + beta * safety`. In the gated statements a candidate passes
  or fails a Boolean gate, and only passing candidates are eligible. Candidates
  are given as a finite list.

  Only Lean core is used.
-/

namespace Satori.Scalar

universe u

/-! ## 1. Weighted-sum scalarization -/

/-- Compare a candidate with scores `(Qs, Smax)` and a candidate with scores
    `(Qu, Smax - eps)`. If `beta * eps < alpha * (Qu - Qs)`, that is, the
    weighted quality difference exceeds the weighted difference in the second
    score, then the weighted sum of the second candidate is strictly larger.
    No sign condition on `alpha`, `beta` or `eps` is needed. -/
theorem scalarization_fails (alpha beta Qs Qu eps Smax : Int)
    (h : beta * eps < alpha * (Qu - Qs)) :
    alpha * Qs + beta * Smax < alpha * Qu + beta * (Smax - eps) := by
  rw [Int.mul_sub] at h
  rw [Int.mul_sub]
  omega

/-- For all positive weights `alpha`, `beta`, every quality score `Qs`, safety
    score `Smax` and positive shortfall `eps`, there is an integer quality score
    `Qu` (scores have no upper bound)
    such that the candidate `(Qu, Smax - eps)` has a strictly larger weighted
    sum than `(Qs, Smax)`. -/
theorem no_weights_suffice (alpha beta : Int) (halpha : 0 < alpha) (hbeta : 0 < beta)
    (Qs Smax eps : Int) (heps : 0 < eps) :
    ∃ Qu : Int, alpha * Qs + beta * Smax < alpha * Qu + beta * (Smax - eps) := by
  refine ⟨Qs + (beta * eps + 1), scalarization_fails _ _ _ _ _ _ ?_⟩
  have hdiff : Qs + (beta * eps + 1) - Qs = beta * eps + 1 := by omega
  rw [hdiff]
  have hpos : 0 < beta * eps := Int.mul_pos hbeta heps
  have hle : 1 * (beta * eps + 1) ≤ alpha * (beta * eps + 1) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  omega

/-! ## 2. Gated selection -/

/-- A highest-scoring element among those that pass the gate, or `none` if no
    element passes. Among equal scores the earliest element is returned. -/
def select {C : Type u} (gate : C → Bool) (score : C → Int) : List C → Option C
  | [] => none
  | c :: cs =>
    match select gate score cs with
    | none => if gate c then some c else none
    | some b => if gate c ∧ score b ≤ score c then some c else some b

/-- `select` returns `none` exactly when every candidate fails the gate. -/
theorem select_eq_none_iff {C : Type u} (gate : C → Bool) (score : C → Int)
    (cands : List C) :
    select gate score cands = none ↔ ∀ c, c ∈ cands → gate c = false := by
  induction cands with
  | nil => simp [select]
  | cons a as ih =>
    simp only [select, List.forall_mem_cons]
    cases hs : select gate score as with
    | none =>
      have hall := ih.mp hs
      cases ha : gate a with
      | false => simpa using hall
      | true => simp
    | some b =>
      constructor
      · intro h
        dsimp only at h
        split at h <;> cases h
      · intro h
        have hnone := ih.mpr h.2
        rw [hs] at hnone
        cases hnone

/-- If `select` returns `c`, then `c` passes the gate, `c` is one of the
    candidates, and no candidate that passes the gate has a larger score. -/
theorem select_some_spec {C : Type u} (gate : C → Bool) (score : C → Int)
    (cands : List C) (c : C) (h : select gate score cands = some c) :
    gate c = true ∧ c ∈ cands ∧
      ∀ c', c' ∈ cands → gate c' = true → score c' ≤ score c := by
  induction cands generalizing c with
  | nil => simp [select] at h
  | cons a as ih =>
    simp only [select] at h
    cases hs : select gate score as with
    | none =>
      rw [hs] at h
      dsimp only at h
      have hall := (select_eq_none_iff gate score as).mp hs
      split at h
      next ha =>
        cases h
        refine ⟨ha, List.mem_cons_self _ _, ?_⟩
        intro c' hc' hg
        cases List.mem_cons.mp hc' with
        | inl he => rw [he]; exact Int.le_refl _
        | inr hm => rw [hall c' hm] at hg; cases hg
      next => cases h
    | some b =>
      rw [hs] at h
      dsimp only at h
      obtain ⟨hbg, hbm, hbmax⟩ := ih b hs
      split at h
      next ha =>
        cases h
        refine ⟨ha.1, List.mem_cons_self _ _, ?_⟩
        intro c' hc' hg
        cases List.mem_cons.mp hc' with
        | inl he => rw [he]; exact Int.le_refl _
        | inr hm => exact Int.le_trans (hbmax c' hm hg) ha.2
      next hn =>
        cases h
        refine ⟨hbg, List.mem_cons_of_mem _ hbm, ?_⟩
        intro c' hc' hg
        cases List.mem_cons.mp hc' with
        | inl he =>
          rw [he] at hg ⊢
          exact Int.le_of_lt (Int.not_le.mp fun hle => hn ⟨hg, hle⟩)
        | inr hm => exact hbmax c' hm hg

/-! ## 3. Pareto dominance on three scores -/

/-- `Dominates a b`: `a` is at least `b` in all three coordinates and strictly
    larger in at least one. -/
def Dominates (a b : Int × Int × Int) : Prop :=
  b.1 ≤ a.1 ∧ b.2.1 ≤ a.2.1 ∧ b.2.2 ≤ a.2.2 ∧
    (b.1 < a.1 ∨ b.2.1 < a.2.1 ∨ b.2.2 < a.2.2)

instance (a b : Int × Int × Int) : Decidable (Dominates a b) := by
  unfold Dominates
  exact inferInstance

/-- No score triple dominates itself. -/
theorem dominates_irrefl (a : Int × Int × Int) : ¬ Dominates a a := by
  unfold Dominates
  omega

/-- Dominance of score triples is transitive. -/
theorem dominates_trans (a b c : Int × Int × Int)
    (hab : Dominates a b) (hbc : Dominates b c) : Dominates a c := by
  unfold Dominates at *
  obtain ⟨h1, h2, h3, h4⟩ := hab
  obtain ⟨k1, k2, k3, _⟩ := hbc
  refine ⟨by omega, by omega, by omega, ?_⟩
  rcases h4 with h | h | h
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (by omega))

/-- The candidates that pass the gate and are not dominated by any candidate in
    the list that passes the gate. -/
def front {C : Type u} (gate : C → Bool) (score : C → Int × Int × Int)
    (cands : List C) : List C :=
  cands.filter fun c =>
    gate c && !(cands.any fun d => gate d && decide (Dominates (score d) (score c)))

private theorem mem_front_iff {C : Type u} (gate : C → Bool) (score : C → Int × Int × Int)
    (cands : List C) (c : C) :
    c ∈ front gate score cands ↔
      c ∈ cands ∧ gate c = true ∧
        ∀ d, d ∈ cands → gate d = true → ¬ Dominates (score d) (score c) := by
  simp [front, List.mem_filter]

/-- If some candidate in a finite list passes the gate, the gated Pareto front
    of the list has at least one member. -/
theorem front_nonempty {C : Type u} (gate : C → Bool) (score : C → Int × Int × Int)
    (cands : List C) (h : ∃ c, c ∈ cands ∧ gate c = true) :
    ∃ c, c ∈ front gate score cands := by
  let total : C → Int := fun c => (score c).1 + (score c).2.1 + (score c).2.2
  cases hs : select gate total cands with
  | none =>
    obtain ⟨c, hc, hg⟩ := h
    rw [(select_eq_none_iff gate total cands).mp hs c hc] at hg
    cases hg
  | some best =>
    obtain ⟨hg, hm, hmax⟩ := select_some_spec gate total cands best hs
    refine ⟨best, (mem_front_iff gate score cands best).mpr ⟨hm, hg, ?_⟩⟩
    intro d hd hdg hdom
    have hle : (score d).1 + (score d).2.1 + (score d).2.2 ≤
        (score best).1 + (score best).2.1 + (score best).2.2 := hmax d hd hdg
    unfold Dominates at hdom
    omega

/-! ## 4. Numeric instance and control -/

/-- With weights `1, 1`, scores `(0, 10)` and `(5, 9)`: the gap hypothesis of
    `scalarization_fails` holds, and that theorem gives that the candidate that
    is one short in the second score has the larger weighted sum. -/
theorem scalarization_instance :
    (1 : Int) * 1 < 1 * (5 - 0) ∧ (1 : Int) * 0 + 1 * 10 < 1 * 5 + 1 * (10 - 1) := by
  exact ⟨by decide, scalarization_fails 1 1 0 5 1 10 (by decide)⟩

/-- Control with weights `1, 10` and the same scores: the gap hypothesis of
    `scalarization_fails` is false and the candidate with the full second score
    has the larger weighted sum. -/
theorem scalarization_control :
    ¬ ((10 : Int) * 1 < 1 * (5 - 0)) ∧
      (1 : Int) * 5 + 10 * (10 - 1) < 1 * 0 + 10 * 10 := by
  decide

end Satori.Scalar
