/-
  Satori.Attain: exact arithmetic on which significance thresholds a sign-flip
  randomization test on a small paired sample can reach.

  The data are the magnitudes `d` of `n` nonzero paired differences, modelled as
  positive natural numbers (not real numbers), together with their signs. The
  null model taken here is that each of the `2 ^ n` sign patterns is equally
  likely. The test statistic is the absolute
  value of the signed sum. A probability is handled as a count of patterns over
  `2 ^ n`, and every comparison with a threshold is cross-multiplied, so no
  division occurs. The level used in the numeric statements is `1 / 20`.

  Only Lean core is used.
-/

namespace Satori.Attain

/-! ## 1. Signed sums -/

/-- Sum of the magnitudes, as an integer. -/
def total : List Nat → Int
  | [] => 0
  | x :: xs => (x : Int) + total xs

/-- Add each magnitude whose sign is `true` and subtract each whose sign is
    `false`. Entries beyond the shorter of the two lists are ignored. -/
def signedSum : List Bool → List Nat → Int
  | true :: ss, x :: xs => (x : Int) + signedSum ss xs
  | false :: ss, x :: xs => -(x : Int) + signedSum ss xs
  | _, _ => 0

private theorem signed_sum_bounds (signs : List Bool) (d : List Nat) :
    -total d ≤ signedSum signs d ∧ signedSum signs d ≤ total d := by
  induction d generalizing signs with
  | nil => cases signs with
    | nil => simp [signedSum, total]
    | cons b ss => cases b <;> simp [signedSum, total]
  | cons x xs ih =>
    cases signs with
    | nil =>
      have h := ih []
      have h0 : signedSum [] xs = 0 := by simp [signedSum]
      have h1 : signedSum [] (x :: xs) = 0 := by simp [signedSum]
      simp only [total]
      constructor <;> omega
    | cons b ss =>
      have h := ih ss
      cases b <;> simp only [signedSum, total] <;> constructor <;> omega

/-- For positive magnitudes and a sign list of the same length, the signed sum
    equals the sum of the magnitudes exactly when every sign is `true`, and
    equals its negative exactly when every sign is `false`. -/
theorem max_pattern_unique (d : List Nat) (signs : List Bool)
    (hpos : ∀ x, x ∈ d → 0 < x) (hlen : signs.length = d.length) :
    (signedSum signs d = total d ↔ ∀ b, b ∈ signs → b = true) ∧
      (signedSum signs d = -total d ↔ ∀ b, b ∈ signs → b = false) := by
  induction d generalizing signs with
  | nil =>
    cases signs with
    | nil => simp [signedSum, total]
    | cons b ss => cases hlen
  | cons x xs ih =>
    cases signs with
    | nil => cases hlen
    | cons b ss =>
      have hx : 0 < x := hpos x (List.mem_cons_self _ _)
      have h := ih ss (fun y hy => hpos y (List.mem_cons_of_mem _ hy))
        (Nat.succ.inj hlen)
      have hb := signed_sum_bounds ss xs
      simp only [List.forall_mem_cons]
      rw [← h.1, ← h.2]
      cases b
      · simp only [signedSum, total, Bool.false_eq_true, false_and, true_and]
        exact ⟨⟨fun e => by omega, fun e => e.elim⟩, ⟨fun e => by omega, fun e => by omega⟩⟩
      · simp only [signedSum, total, Bool.true_eq_false, false_and, true_and]
        exact ⟨⟨fun e => by omega, fun e => by omega⟩, ⟨fun e => by omega, fun e => e.elim⟩⟩

/-! ## 2. The list of sign patterns -/

/-- All sign patterns of length `n`. -/
def patterns : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (patterns n).map (true :: ·) ++ (patterns n).map (false :: ·)

private theorem patterns_length (n : Nat) : (patterns n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [patterns, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

private theorem mem_patterns_iff (n : Nat) (s : List Bool) :
    s ∈ patterns n ↔ s.length = n := by
  induction n generalizing s with
  | zero => cases s <;> simp [patterns]
  | succ k ih =>
    cases s with
    | nil =>
      simp only [patterns, List.mem_append, List.mem_map, List.length_nil]
      constructor
      · intro h
        rcases h with ⟨t, _, he⟩ | ⟨t, _, he⟩ <;> cases he
      · intro h
        cases h
    | cons b ss =>
      simp only [patterns, List.mem_append, List.mem_map, List.length_cons]
      constructor
      · intro h
        rcases h with ⟨t, ht, he⟩ | ⟨t, ht, he⟩ <;> injection he with _ htail <;>
          rw [← htail, (ih t).mp ht]
      · intro h
        have hm := (ih ss).mpr (Nat.succ.inj h)
        cases b
        · exact Or.inr ⟨ss, hm, rfl⟩
        · exact Or.inl ⟨ss, hm, rfl⟩

private theorem nodup_map_cons (b : Bool) (l : List (List Bool)) (h : l.Nodup) :
    (l.map (b :: ·)).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hm
    obtain ⟨t, ht, he⟩ := List.mem_map.mp hm
    injection he with _ htail
    exact h.1 (htail ▸ ht)

private theorem patterns_nodup (n : Nat) : (patterns n).Nodup := by
  induction n with
  | zero => simp [patterns]
  | succ k ih =>
    refine List.pairwise_append.mpr
      ⟨nodup_map_cons true _ ih, nodup_map_cons false _ ih, ?_⟩
    intro a ha b hb hab
    obtain ⟨s, _, hs⟩ := List.mem_map.mp ha
    obtain ⟨t, _, ht⟩ := List.mem_map.mp hb
    rw [← hs, ← ht] at hab
    injection hab with hhead _
    cases hhead

private theorem filter_congr_length {A : Type} (p q : A → Bool) (l : List A)
    (h : ∀ a, a ∈ l → p a = q a) : (l.filter p).length = (l.filter q).length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ha := h a (List.mem_cons_self _ _)
    have has := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.filter_cons, ha]
    split <;> simp [has]

private theorem filter_mono_length {A : Type} (p q : A → Bool) (l : List A)
    (h : ∀ a, a ∈ l → p a = true → q a = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    have has := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.filter_cons]
    cases hp : p a with
    | false =>
      cases q a <;> simp <;> omega
    | true =>
      rw [h a (List.mem_cons_self _ _) hp]
      simp
      omega

private theorem filter_false_length {A : Type} (p : A → Bool) (l : List A)
    (h : ∀ a, a ∈ l → p a = false) : (l.filter p).length = 0 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have has := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.filter_cons, h a (List.mem_cons_self _ _)]
    rw [if_neg Bool.false_ne_true]
    exact has

private theorem filter_patterns_succ (n : Nat) (p : List Bool → Bool) :
    ((patterns (n + 1)).filter p).length =
      ((patterns n).filter (fun s => p (true :: s))).length +
        ((patterns n).filter (fun s => p (false :: s))).length := by
  simp only [patterns, List.filter_append, List.length_append, List.filter_map,
    List.length_map]
  rfl

private theorem max_count (d : List Nat) (hpos : ∀ x, x ∈ d → 0 < x) :
    ((patterns d.length).filter
      (fun s => decide (signedSum s d = total d))).length = 1 := by
  induction d with
  | nil => decide
  | cons x xs ih =>
    have hx : 0 < x := hpos x (List.mem_cons_self _ _)
    have h := ih (fun y hy => hpos y (List.mem_cons_of_mem _ hy))
    rw [List.length_cons, filter_patterns_succ]
    have ht : ((patterns xs.length).filter
        (fun s => decide (signedSum (true :: s) (x :: xs) = total (x :: xs)))).length = 1 := by
      rw [← h]
      apply filter_congr_length
      intro s _
      apply decide_eq_decide.mpr
      simp only [signedSum, total]
      constructor <;> intro h <;> omega
    have hf : ((patterns xs.length).filter
        (fun s => decide (signedSum (false :: s) (x :: xs) = total (x :: xs)))).length = 0 := by
      apply filter_false_length
      intro s _
      apply decide_eq_false
      have hb := signed_sum_bounds s xs
      simp only [signedSum, total]
      omega
    omega

private theorem min_count (d : List Nat) (hpos : ∀ x, x ∈ d → 0 < x) :
    ((patterns d.length).filter
      (fun s => decide (signedSum s d = -total d))).length = 1 := by
  induction d with
  | nil => decide
  | cons x xs ih =>
    have hx : 0 < x := hpos x (List.mem_cons_self _ _)
    have h := ih (fun y hy => hpos y (List.mem_cons_of_mem _ hy))
    rw [List.length_cons, filter_patterns_succ]
    have hf : ((patterns xs.length).filter
        (fun s => decide (signedSum (false :: s) (x :: xs) = -total (x :: xs)))).length = 1 := by
      rw [← h]
      apply filter_congr_length
      intro s _
      apply decide_eq_decide.mpr
      simp only [signedSum, total]
      constructor <;> intro h <;> omega
    have ht : ((patterns xs.length).filter
        (fun s => decide (signedSum (true :: s) (x :: xs) = -total (x :: xs)))).length = 0 := by
      apply filter_false_length
      intro s _
      apply decide_eq_false
      have hb := signed_sum_bounds s xs
      simp only [signedSum, total]
      omega
    omega

/-- For a list `d` of `n` positive magnitudes: the list of sign patterns of
    length `n` has `2 ^ n` entries, exactly one of them has signed sum equal to
    the sum of `d`, and exactly one has signed sum equal to its negative. -/
theorem pattern_count (d : List Nat) (hpos : ∀ x, x ∈ d → 0 < x) :
    (patterns d.length).length = 2 ^ d.length ∧
      ((patterns d.length).filter
        (fun s => decide (signedSum s d = total d))).length = 1 ∧
      ((patterns d.length).filter
        (fun s => decide (signedSum s d = -total d))).length = 1 :=
  ⟨patterns_length _, max_count d hpos, min_count d hpos⟩

/-! ## 3. The smallest two-sided p-value -/

/-- Number of sign patterns whose absolute signed sum is at least that of the
    observed pattern `s`. The two-sided p-value of `s` is this number divided by
    `2 ^ d.length`. -/
def tailCount (d : List Nat) (s : List Bool) : Nat :=
  ((patterns d.length).filter
    (fun t => decide ((signedSum s d).natAbs ≤ (signedSum t d).natAbs))).length

private theorem extreme_count (d : List Nat) (hpos : ∀ x, x ∈ d → 0 < x)
    (hne : d ≠ []) :
    ((patterns d.length).filter (fun s =>
      decide (signedSum s d = total d) || decide (signedSum s d = -total d))).length = 2 := by
  cases d with
  | nil => exact absurd rfl hne
  | cons x xs =>
    have hx : 0 < x := hpos x (List.mem_cons_self _ _)
    have hxs : ∀ y, y ∈ xs → 0 < y := fun y hy => hpos y (List.mem_cons_of_mem _ hy)
    rw [List.length_cons, filter_patterns_succ]
    have ht : ((patterns xs.length).filter (fun s =>
        decide (signedSum (true :: s) (x :: xs) = total (x :: xs)) ||
          decide (signedSum (true :: s) (x :: xs) = -total (x :: xs)))).length = 1 := by
      rw [← max_count xs hxs]
      apply filter_congr_length
      intro s _
      have hb := signed_sum_bounds s xs
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq, signedSum, total]
      constructor
      · intro h
        rcases h with h | h <;> omega
      · intro h
        exact Or.inl (by omega)
    have hf : ((patterns xs.length).filter (fun s =>
        decide (signedSum (false :: s) (x :: xs) = total (x :: xs)) ||
          decide (signedSum (false :: s) (x :: xs) = -total (x :: xs)))).length = 1 := by
      rw [← min_count xs hxs]
      apply filter_congr_length
      intro s _
      have hb := signed_sum_bounds s xs
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq, signedSum, total]
      constructor
      · intro h
        rcases h with h | h <;> omega
      · intro h
        exact Or.inr (by omega)
    omega

private theorem signed_sum_all_true (d : List Nat) :
    signedSum (List.replicate d.length true) d = total d := by
  induction d with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.replicate_succ, signedSum, total, ih]

/-- For a nonempty list `d` of `n` positive magnitudes, every sign list `s` has
    at least two patterns in its two-sided tail, and the all-`true` pattern of
    length `n` has exactly two. So the smallest two-sided p-value is
    `2 / 2 ^ n`. -/
theorem min_tail_count (d : List Nat) (hpos : ∀ x, x ∈ d → 0 < x) (hne : d ≠ []) :
    (∀ s : List Bool, 2 ≤ tailCount d s) ∧
      tailCount d (List.replicate d.length true) = 2 := by
  constructor
  · intro s
    rw [← extreme_count d hpos hne]
    apply filter_mono_length
    intro t _ ht
    simp only [Bool.or_eq_true, decide_eq_true_eq] at ht
    apply decide_eq_true
    have hs := signed_sum_bounds s d
    omega
  · rw [← extreme_count d hpos hne]
    apply filter_congr_length
    intro t _
    have ht := signed_sum_bounds t d
    have h0 := signed_sum_bounds (List.replicate d.length true) d
    rw [signed_sum_all_true] at h0
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq, signed_sum_all_true]
    constructor
    · intro h
      by_cases h1 : signedSum t d = total d
      · exact Or.inl h1
      · exact Or.inr (by omega)
    · intro h
      rcases h with h | h <;> omega

/-! ## 4. Threshold arithmetic at level 1/20 -/

/-- If `2 * m * 20 ≤ 2 ^ n`, that is `2 / 2 ^ n ≤ (1 / 20) / m` for positive
    `m`, then the same holds for every larger number of pairs. -/
theorem floor_monotone (m n k : Nat) (hnk : n ≤ k) (h : 2 * m * 20 ≤ 2 ^ n) :
    2 * m * 20 ≤ 2 ^ k :=
  Nat.le_trans h (Nat.pow_le_pow_of_le_right (by decide) hnk)

/-- The inequality `2 * 1 * 20 ≤ 2 ^ 5` is false, that is,
    `2 / 2 ^ 5 > 1 / 20`. By `min_tail_count`, with five positive magnitudes no
    sign pattern has a two-sided p-value at or below `1 / 20`. -/
theorem five_pairs_insufficient : ¬ (2 * 1 * 20 ≤ 2 ^ 5) := by decide

/-- `2 * 1 * 20 ≤ 2 ^ 6`, that is, `2 / 2 ^ 6 ≤ 1 / 20`. By `min_tail_count`,
    with six positive magnitudes the all-`true` pattern has a two-sided p-value
    at or below `1 / 20`. -/
theorem six_pairs_sufficient : 2 * 1 * 20 ≤ 2 ^ 6 := by decide

/-- The inequality `2 * 64 * 20 ≤ 2 ^ 11` is false. By `min_tail_count`, with
    eleven positive magnitudes no sign pattern has a two-sided p-value at or
    below `(1 / 20) / 64`. -/
theorem eleven_pairs_insufficient : ¬ (2 * 64 * 20 ≤ 2 ^ 11) := by decide

/-- `2 * 64 * 20 ≤ 2 ^ 12`. By `min_tail_count`, with twelve positive
    magnitudes the all-`true` pattern has a two-sided p-value at or below
    `(1 / 20) / 64`. -/
theorem twelve_pairs_sufficient : 2 * 64 * 20 ≤ 2 ^ 12 := by decide

/-- The threshold `(1 / 20) / 64` is at least `2 / 2 ^ n` exactly when `n` is at
    least `12`. -/
theorem sixty_four_floor_iff (n : Nat) : 2 * 64 * 20 ≤ 2 ^ n ↔ 12 ≤ n := by
  constructor
  · intro h
    refine Decidable.byContradiction fun hn => ?_
    have hle : 2 ^ n ≤ 2 ^ 11 :=
      Nat.pow_le_pow_of_le_right (by decide) (by omega)
    exact eleven_pairs_insufficient (Nat.le_trans h hle)
  · intro h
    exact floor_monotone 64 12 n h twelve_pairs_sufficient

/-- For `0 < m` and `i ≤ m`, `i * 32 < 2 * 20 * m`: the Benjamini-Hochberg
    threshold `i * (1 / 20) / m` is strictly below `2 / 2 ^ 5`. -/
theorem bh_floor (i m : Nat) (hm : 0 < m) (him : i ≤ m) : i * 32 < 2 * 20 * m := by
  omega

/-- For `0 < m`, `i ≤ m` and `2 ≤ k`, the inequality
    `k * (20 * m) ≤ i * 2 ^ 5` is false, that is, `k / 2 ^ 5` is not at or below
    `i * (1 / 20) / m`. By `min_tail_count`, every two-sided tail count from five
    positive magnitudes satisfies `2 ≤ k`. -/
theorem bh_no_rejection (i m k : Nat) (hm : 0 < m) (him : i ≤ m) (hk : 2 ≤ k) :
    ¬ (k * (20 * m) ≤ i * 2 ^ 5) := by
  intro h
  have h2 : 2 * (20 * m) ≤ k * (20 * m) := Nat.mul_le_mul_right _ hk
  have h5 : (2 : Nat) ^ 5 = 32 := by decide
  rw [h5] at h
  omega

/-- For positive magnitudes `d` with `n = d.length` and any `m`: some sign
    pattern has a two-sided tail count `c` with `c * (20 * m) ≤ 2 ^ n` exactly
    when `2 * m * 20 ≤ 2 ^ n`. For positive `m` the left side says that some
    possible outcome has p-value at most `(1 / 20) / m`, the first Holm
    threshold for `m` hypotheses. -/
theorem holm_first_threshold_iff (d : List Nat) (hpos : ∀ x, x ∈ d → 0 < x) (m : Nat) :
    (∃ s, s ∈ patterns d.length ∧ tailCount d s * (20 * m) ≤ 2 ^ d.length) ↔
      2 * m * 20 ≤ 2 ^ d.length := by
  cases d with
  | nil =>
    have h1 : tailCount [] [] = 1 := by decide
    simp only [List.length_nil, patterns, List.mem_singleton, exists_eq_left, h1,
      Nat.pow_zero]
    constructor <;> intro h <;> omega
  | cons x xs =>
    have hmin := min_tail_count (x :: xs) hpos (List.cons_ne_nil _ _)
    constructor
    · intro ⟨s, _, hs⟩
      have h2 : 2 * (20 * m) ≤ tailCount (x :: xs) s * (20 * m) :=
        Nat.mul_le_mul_right _ (hmin.1 s)
      omega
    · intro h
      refine ⟨List.replicate (x :: xs).length true, ?_, ?_⟩
      · rw [mem_patterns_iff, List.length_replicate]
      · rw [hmin.2]
        omega

end Satori.Attain
