/-
  Satori.Merge: guarded merge of partial lexicons.

  A partial lexicon assigns to some keys a value. This module states exactly
  when two lexicons have a common extension (they agree wherever both are
  defined), shows that the left-biased merge is then their least common
  extension, and gives a computable check over a list of keys that returns the
  first conflicting key together with its two values.

  Lean 4.14.0 core only. Builds on Satori.CategoryTopology.
-/
import Satori.CategoryTopology

namespace Satori.Merge

open Satori.CategoryTopology

universe u v

variable {K : Type u} {V : Type v}

/-! ## 1. Extension is a partial order -/

/-- Every lexicon extends itself. -/
theorem extends_refl (A : PartialLex K V) : Extends A A :=
  fun _ _ h => h

/-- If `B` extends `A` and `C` extends `B`, then `C` extends `A`. -/
theorem extends_trans {A B C : PartialLex K V}
    (hAB : Extends A B) (hBC : Extends B C) : Extends A C :=
  fun k v h => hBC k v (hAB k v h)

/-- Two lexicons that extend each other are equal as functions. -/
theorem extends_antisymm {A B : PartialLex K V}
    (hAB : Extends A B) (hBA : Extends B A) : A = B := by
  funext k
  cases hA : A k with
  | some v => exact (hAB k v hA).symm
  | none =>
    cases hB : B k with
    | none => rfl
    | some v =>
      have h := hBA k v hB
      rw [hA] at h
      cases h

/-! ## 2. The merge and the existence criterion -/

/-- The left-biased merge `pushoutMerge L1 L2` extends `L1`, with no
    hypothesis on `L1` and `L2`. -/
theorem merge_extends_left (L1 L2 : PartialLex K V) :
    Extends L1 (pushoutMerge L1 L2) := by
  intro k v h
  simp only [pushoutMerge, h]

/-- The left-biased merge `pushoutMerge L1 L2` extends `L2` if and only if
    `L1` and `L2` agree at every key where both are defined. -/
theorem merge_extends_right_iff (L1 L2 : PartialLex K V) :
    Extends L2 (pushoutMerge L1 L2) ↔ LexCompatible L1 L2 := by
  constructor
  · intro h k v1 v2 h1 h2
    have a := merge_extends_left L1 L2 k v1 h1
    have b := h k v2 h2
    exact Option.some.inj (a.symm.trans b)
  · intro hc k v h2
    cases h1 : L1 k with
    | none => simp only [pushoutMerge, h1]; exact h2
    | some w =>
      have e : w = v := hc k w v h1 h2
      simp only [pushoutMerge, h1, e]

/-- Every common extension `M` of `L1` and `L2` extends `pushoutMerge L1 L2`.
    No compatibility hypothesis is needed for this direction. -/
theorem merge_least {L1 L2 M : PartialLex K V}
    (h1 : Extends L1 M) (h2 : Extends L2 M) :
    Extends (pushoutMerge L1 L2) M := by
  intro k v h
  cases hL : L1 k with
  | none =>
    simp only [pushoutMerge, hL] at h
    exact h2 k v h
  | some w =>
    simp only [pushoutMerge, hL] at h
    cases h
    exact h1 k v hL

/-- Two partial lexicons have a common extension if and only if they agree at
    every key where both are defined. -/
theorem merge_exists_iff (L1 L2 : PartialLex K V) :
    (∃ M : PartialLex K V, Extends L1 M ∧ Extends L2 M) ↔ LexCompatible L1 L2 := by
  constructor
  · rintro ⟨M, h1, h2⟩ k v1 v2 a b
    exact Option.some.inj ((h1 k v1 a).symm.trans (h2 k v2 b))
  · intro hc
    exact ⟨pushoutMerge L1 L2, merge_extends_left L1 L2,
      (merge_extends_right_iff L1 L2).mpr hc⟩

/-! ## 3. Least upper bound and algebraic laws -/

/-- If `L1` and `L2` are compatible, `pushoutMerge L1 L2` is their least upper
    bound for the extension order: it extends both, and every lexicon that
    extends both also extends it. -/
theorem merge_least_upper_bound {L1 L2 : PartialLex K V}
    (hc : LexCompatible L1 L2) :
    Extends L1 (pushoutMerge L1 L2) ∧
    Extends L2 (pushoutMerge L1 L2) ∧
    (∀ M : PartialLex K V, Extends L1 M → Extends L2 M →
      Extends (pushoutMerge L1 L2) M) :=
  ⟨merge_extends_left L1 L2, (merge_extends_right_iff L1 L2).mpr hc,
    fun _ h1 h2 => merge_least h1 h2⟩

/-- The two orders of merging give the same lexicon if and only if `L1` and
    `L2` are compatible. -/
theorem merge_comm_iff (L1 L2 : PartialLex K V) :
    pushoutMerge L1 L2 = pushoutMerge L2 L1 ↔ LexCompatible L1 L2 := by
  constructor
  · intro e
    apply (merge_extends_right_iff L1 L2).mp
    rw [e]
    exact merge_extends_left L2 L1
  · intro hc
    have hc' : LexCompatible L2 L1 := fun k v1 v2 a b => (hc k v2 v1 b a).symm
    exact extends_antisymm
      (merge_least ((merge_extends_right_iff L2 L1).mpr hc') (merge_extends_left L2 L1))
      (merge_least ((merge_extends_right_iff L1 L2).mpr hc) (merge_extends_left L1 L2))

/-- For compatible lexicons `L1` and `L2`, merging is commutative. -/
theorem merge_comm {L1 L2 : PartialLex K V} (hc : LexCompatible L1 L2) :
    pushoutMerge L1 L2 = pushoutMerge L2 L1 :=
  (merge_comm_iff L1 L2).mpr hc

/-- Merging a lexicon with itself returns it. -/
theorem merge_self (L : PartialLex K V) : pushoutMerge L L = L := by
  funext k
  cases h : L k <;> simp only [pushoutMerge, h]

/-- The left-biased merge is associative for all lexicons; in particular it is
    associative for pairwise compatible ones. -/
theorem merge_assoc (L1 L2 L3 : PartialLex K V) :
    pushoutMerge (pushoutMerge L1 L2) L3 = pushoutMerge L1 (pushoutMerge L2 L3) := by
  funext k
  cases h : L1 k <;> simp only [pushoutMerge, h]

/-! ## 4. A computable conflict check -/

/-- Scan `keys` in order and return `some (k, v1, v2)` for the first key `k` at
    which `L1 k = some v1`, `L2 k = some v2` and `v1 ≠ v2`; return `none` if
    there is no such key in the list. -/
def conflictAt [DecidableEq V] (L1 L2 : PartialLex K V) :
    List K → Option (K × V × V)
  | [] => none
  | k :: ks =>
    match L1 k, L2 k with
    | some v1, some v2 =>
      if v1 = v2 then conflictAt L1 L2 ks else some (k, v1, v2)
    | _, _ => conflictAt L1 L2 ks

/-- A reported triple `(k, v1, v2)` is a real conflict: `L1 k = some v1`,
    `L2 k = some v2` and `v1 ≠ v2`. -/
theorem conflict_witness_sound [DecidableEq V] {L1 L2 : PartialLex K V}
    {keys : List K} {k : K} {v1 v2 : V}
    (h : conflictAt L1 L2 keys = some (k, v1, v2)) :
    L1 k = some v1 ∧ L2 k = some v2 ∧ v1 ≠ v2 := by
  induction keys with
  | nil => simp only [conflictAt] at h; cases h
  | cons a as ih =>
    unfold conflictAt at h
    split at h
    · rename_i w1 w2 h1 h2
      split at h
      · exact ih h
      · rename_i hne
        cases h
        exact ⟨h1, h2, hne⟩
    · exact ih h

/-- A reported conflict is at the first conflicting position of the list: the
    list splits as `pre ++ k :: post` where `L1` and `L2` agree at every key of
    `pre` at which both are defined. -/
theorem conflict_witness_first [DecidableEq V] {L1 L2 : PartialLex K V}
    {keys : List K} {k : K} {v1 v2 : V}
    (h : conflictAt L1 L2 keys = some (k, v1, v2)) :
    ∃ pre post : List K, keys = pre ++ k :: post ∧
      ∀ k', k' ∈ pre → ∀ a b, L1 k' = some a → L2 k' = some b → a = b := by
  induction keys with
  | nil => simp only [conflictAt] at h; cases h
  | cons x xs ih =>
    have step : conflictAt L1 L2 xs = some (k, v1, v2) →
        (∀ a b, L1 x = some a → L2 x = some b → a = b) →
        ∃ pre post : List K, x :: xs = pre ++ k :: post ∧
          ∀ k', k' ∈ pre → ∀ a b, L1 k' = some a → L2 k' = some b → a = b := by
      intro hxs hx
      obtain ⟨pre, post, e, hp⟩ := ih hxs
      refine ⟨x :: pre, post, ?_, ?_⟩
      · rw [e, List.cons_append]
      · intro k' hk'
        cases List.mem_cons.mp hk' with
        | inl ex => rw [ex]; exact hx
        | inr hm => exact hp k' hm
    unfold conflictAt at h
    split at h
    · rename_i w1 w2 h1 h2
      split at h
      · rename_i heq
        apply step h
        intro a b ha hb
        rw [h1] at ha
        rw [h2] at hb
        cases ha
        cases hb
        exact heq
      · cases h
        exact ⟨[], xs, rfl, fun _ hm => nomatch hm⟩
    · rename_i hnot
      apply step h
      intro a b ha hb
      exact (hnot a b ha hb).elim

/-- The check returns `none` if and only if `L1` and `L2` agree at every listed
    key at which both are defined. -/
theorem conflict_none_iff_agree [DecidableEq V] (L1 L2 : PartialLex K V)
    (keys : List K) :
    conflictAt L1 L2 keys = none ↔
      ∀ k, k ∈ keys → ∀ v1 v2, L1 k = some v1 → L2 k = some v2 → v1 = v2 := by
  induction keys with
  | nil =>
    constructor
    · intro _ k hk
      cases hk
    · intro _
      rfl
  | cons x xs ih =>
    constructor
    · intro h k hk v1 v2 a b
      unfold conflictAt at h
      split at h
      · rename_i w1 w2 h1 h2
        split at h
        · rename_i heq
          cases List.mem_cons.mp hk with
          | inl ex =>
            rw [ex, h1] at a
            rw [ex, h2] at b
            cases a
            cases b
            exact heq
          | inr hm => exact ih.mp h k hm v1 v2 a b
        · cases h
      · rename_i hnot
        cases List.mem_cons.mp hk with
        | inl ex =>
          rw [ex] at a b
          exact (hnot v1 v2 a b).elim
        | inr hm => exact ih.mp h k hm v1 v2 a b
    · intro h
      have hxs : conflictAt L1 L2 xs = none :=
        ih.mpr (fun k hk => h k (List.mem_cons_of_mem x hk))
      unfold conflictAt
      split
      · rename_i w1 w2 h1 h2
        have e : w1 = w2 := h x (List.mem_cons_self x xs) w1 w2 h1 h2
        rw [if_pos e]
        exact hxs
      · exact hxs

/-- If `keys` contains every key at which `L1` is defined, then the check
    returns `none` if and only if `L1` and `L2` are compatible. -/
theorem conflict_none_iff_compatible [DecidableEq V] (L1 L2 : PartialLex K V)
    (keys : List K) (hcover : ∀ k v, L1 k = some v → k ∈ keys) :
    conflictAt L1 L2 keys = none ↔ LexCompatible L1 L2 := by
  constructor
  · intro h k v1 v2 a b
    exact (conflict_none_iff_agree L1 L2 keys).mp h k (hcover k v1 a) v1 v2 a b
  · intro hc
    exact (conflict_none_iff_agree L1 L2 keys).mpr (fun k _ => hc k)

/-- If `keys` contains every key at which `L1` is defined, then the check
    returns `none` if and only if `L1` and `L2` have a common extension. -/
theorem conflict_none_iff_merge_exists [DecidableEq V] (L1 L2 : PartialLex K V)
    (keys : List K) (hcover : ∀ k v, L1 k = some v → k ∈ keys) :
    conflictAt L1 L2 keys = none ↔
      ∃ M : PartialLex K V, Extends L1 M ∧ Extends L2 M :=
  (conflict_none_iff_compatible L1 L2 keys hcover).trans (merge_exists_iff L1 L2).symm

/-- If the check reports a conflict for any list of keys, then `L1` and `L2`
    have no common extension. -/
theorem conflict_some_no_merge [DecidableEq V] {L1 L2 : PartialLex K V}
    {keys : List K} {w : K × V × V} (h : conflictAt L1 L2 keys = some w) :
    ¬ ∃ M : PartialLex K V, Extends L1 M ∧ Extends L2 M := by
  obtain ⟨k, v1, v2⟩ := w
  intro hM
  obtain ⟨a, b, hne⟩ := conflict_witness_sound h
  exact hne ((merge_exists_iff L1 L2).mp hM k v1 v2 a b)

/-! ## 5. Conflicts relative to a common base -/

/-- If `L1` and `L2` both extend `L0` and assign different values to `k`, then
    `L0` is undefined at `k`. -/
theorem conflicts_outside_base {L0 L1 L2 : PartialLex K V} {k : K} {v1 v2 : V}
    (h01 : Extends L0 L1) (h02 : Extends L0 L2)
    (h1 : L1 k = some v1) (h2 : L2 k = some v2) (hne : v1 ≠ v2) :
    L0 k = none := by
  cases h0 : L0 k with
  | none => rfl
  | some w =>
    have a : w = v1 := Option.some.inj ((h01 k w h0).symm.trans h1)
    have b : w = v2 := Option.some.inj ((h02 k w h0).symm.trans h2)
    exact (hne (a.symm.trans b)).elim

/-! ## 6. Instances -/

/-- On the keys `[0, 1, 2]` the check applied to `conflictEdit1` and
    `conflictEdit2` reports key `0` with values `1` and `2`. -/
theorem conflict_edits_witness :
    conflictAt conflictEdit1 conflictEdit2 [0, 1, 2] = some (0, 1, 2) := by
  decide

/-- `conflictEdit1` and `conflictEdit2` have no common extension. -/
theorem conflict_edits_no_merge :
    ¬ ∃ M : PartialLex Nat Int, Extends conflictEdit1 M ∧ Extends conflictEdit2 M :=
  conflict_some_no_merge conflict_edits_witness

/-- The hypothesis that the key list covers the domain cannot be dropped: on
    the keys `[1, 2]` the check applied to `conflictEdit1` and `conflictEdit2`
    returns `none`, although the two lexicons are not compatible. -/
theorem uncovered_keys_miss_conflict :
    conflictAt conflictEdit1 conflictEdit2 [1, 2] = none ∧
    ¬ LexCompatible conflictEdit1 conflictEdit2 :=
  ⟨by decide, fun hc =>
    conflict_edits_no_merge ((merge_exists_iff _ _).mpr hc)⟩

/-- The lexicon defined at `0 ↦ 1` and `1 ↦ 10` only. -/
def compatibleEdit1 : PartialLex Nat Int :=
  fun k => if k = 0 then some 1 else if k = 1 then some 10 else none

/-- The lexicon defined at `0 ↦ 1` and `2 ↦ 20` only. -/
def compatibleEdit2 : PartialLex Nat Int :=
  fun k => if k = 0 then some 1 else if k = 2 then some 20 else none

/-- `compatibleEdit1` and `compatibleEdit2` are compatible. -/
theorem compatible_edits_compatible :
    LexCompatible compatibleEdit1 compatibleEdit2 := by
  have hcover : ∀ k v, compatibleEdit1 k = some v → k ∈ [0, 1] := by
    intro k v h
    unfold compatibleEdit1 at h
    split at h
    · rename_i e
      rw [e]
      decide
    · split at h
      · rename_i e
        rw [e]
        decide
      · cases h
  exact (conflict_none_iff_compatible _ _ [0, 1] hcover).mp (by decide)

/-- The merge of `compatibleEdit1` and `compatibleEdit2` takes the values `1`,
    `10` and `20` at the keys `0`, `1` and `2`. -/
theorem compatible_edits_merge_values :
    pushoutMerge compatibleEdit1 compatibleEdit2 0 = some 1 ∧
    pushoutMerge compatibleEdit1 compatibleEdit2 1 = some 10 ∧
    pushoutMerge compatibleEdit1 compatibleEdit2 2 = some 20 := by
  decide

end Satori.Merge
