/-
  Approximate witness capacity under a distortion tolerance.

  A finite list `A` holds the reachable representations, `D` gives the meaning
  of each one, and `eta` is the migration. A witness is one of `n` codes stored
  next to `eta a`. The decoder returns a permitted value, which must be within
  distortion `eps` of the meaning `D a`.

  This module shows the following. If equality on representations and on
  migrated values is decidable, some value is permitted and `n > 0`, then `n`
  codes are enough if and only if, for every migrated value `b`, the meanings
  of the members of `A` that migrate to `b` can be covered by `n` permitted
  centers of radius `eps`. The necessity of covering needs none of these
  hypotheses.

  The distortion `dist` is any function into `Nat`. No metric axioms are used;
  only the comparison with exact recovery assumes that distortion zero means
  equality.

  Pure Lean 4.14.0 core.
-/

namespace Satori.Covering

universe u v w

/-! ## Definitions -/

/-- There are a code assignment `w` with `n` codes and a decoder `dec` taking
    only permitted values such that, for every `a` in `A`, the value decoded
    from `eta a` and `w a` is within distortion `eps` of `D a`. -/
def ApproxRecovers {α : Type u} {β : Type v} {M : Type w}
    (A : List α) (D : α → M) (eta : α → β) (dist : M → M → Nat)
    (Permitted : M → Prop) (eps n : Nat) : Prop :=
  ∃ (w : α → Fin n) (dec : β → Fin n → M),
    (∀ b i, Permitted (dec b i)) ∧
    ∀ a, a ∈ A → dist (dec (eta a) (w a)) (D a) ≤ eps

/-- There are `n` permitted centers such that the meaning of every `a` in `A`
    with `eta a = b` is within distortion `eps` of one of them. -/
def Covered {α : Type u} {β : Type v} {M : Type w}
    (A : List α) (D : α → M) (eta : α → β) (dist : M → M → Nat)
    (Permitted : M → Prop) (eps n : Nat) (b : β) : Prop :=
  ∃ centers : Fin n → M,
    (∀ i, Permitted (centers i)) ∧
    ∀ a, a ∈ A → eta a = b → ∃ i, dist (centers i) (D a) ≤ eps

/-! ## Choice over a finite list -/

/-- Choice over a list: if every member `a` of `l` has some `i` with `Q a i`,
    then there is one function `f` with `Q a (f a)` for every member `a`.
    The codomain must have a given element, and equality on the domain must be
    decidable. The proof is by induction on `l`. -/
private theorem finite_choice {γ : Type u} {ι : Type v} [DecidableEq γ]
    (default : ι) (Q : γ → ι → Prop) (l : List γ)
    (h : ∀ a, a ∈ l → ∃ i, Q a i) :
    ∃ f : γ → ι, ∀ a, a ∈ l → Q a (f a) := by
  induction l with
  | nil => exact ⟨fun _ => default, fun a ha => nomatch ha⟩
  | cons x xs ih =>
    cases ih (fun a ha => h a (List.Mem.tail x ha)) with
    | intro f hf =>
      cases h x (List.Mem.head xs) with
      | intro i hi =>
        refine ⟨fun a => if a = x then i else f a, fun a ha => ?_⟩
        show Q a (if a = x then i else f a)
        by_cases hax : a = x
        · rw [if_pos hax, hax]
          exact hi
        · rw [if_neg hax]
          cases ha with
          | head => exact absurd rfl hax
          | tail _ hTail => exact hf a hTail

/-! ## Lower and upper bounds -/

/-- Lower bound: if `n` codes recover every meaning within `eps`, then every
    migrated value `b` is covered by `n` permitted centers of radius `eps`.
    The centers are the decoded values at `b`. -/
theorem approx_lower {α : Type u} {β : Type v} {M : Type w}
    {A : List α} {D : α → M} {eta : α → β} {dist : M → M → Nat}
    {Permitted : M → Prop} {eps n : Nat}
    (h : ApproxRecovers A D eta dist Permitted eps n) :
    ∀ b, Covered A D eta dist Permitted eps n b := by
  intro b
  obtain ⟨code, dec, hPerm, hRec⟩ := h
  refine ⟨dec b, hPerm b, fun a ha hab => ⟨code a, ?_⟩⟩
  rw [← hab]
  exact hRec a ha

/-- Upper bound: suppose equality on representations and on migrated values is
    decidable, `n > 0`, some value is permitted, and every migrated value is
    covered by `n` permitted centers of radius `eps`. Then `n` codes recover
    every meaning within `eps`. -/
theorem approx_upper {α : Type u} {β : Type v} {M : Type w}
    [DecidableEq α] [DecidableEq β]
    {A : List α} {D : α → M} {eta : α → β} {dist : M → M → Nat}
    {Permitted : M → Prop} {eps n : Nat}
    (hn : 0 < n) (hm : ∃ m0, Permitted m0)
    (h : ∀ b, Covered A D eta dist Permitted eps n b) :
    ApproxRecovers A D eta dist Permitted eps n := by
  obtain ⟨m0, hm0⟩ := hm
  -- One family of centers for each migrated value that occurs.
  obtain ⟨centers, hCenters⟩ :=
    finite_choice (fun _ : Fin n => m0)
      (fun (b : β) (c : Fin n → M) =>
        (∀ i, Permitted (c i)) ∧
        ∀ a, a ∈ A → eta a = b → ∃ i, dist (c i) (D a) ≤ eps)
      (A.map eta) (fun b _ => h b)
  -- One code for each member of `A`.
  obtain ⟨code, hCode⟩ :=
    finite_choice (⟨0, hn⟩ : Fin n)
      (fun (a : α) (i : Fin n) => dist (centers (eta a) i) (D a) ≤ eps)
      A (fun a ha =>
        (hCenters (eta a) (List.mem_map_of_mem eta ha)).2 a ha rfl)
  refine ⟨code, fun b i => if b ∈ A.map eta then centers b i else m0, ?_, ?_⟩
  · intro b i
    show Permitted (if b ∈ A.map eta then centers b i else m0)
    by_cases hb : b ∈ A.map eta
    · rw [if_pos hb]
      exact (hCenters b hb).1 i
    · rw [if_neg hb]
      exact hm0
  · intro a ha
    show dist (if eta a ∈ A.map eta then centers (eta a) (code a) else m0)
      (D a) ≤ eps
    rw [if_pos (List.mem_map_of_mem eta ha)]
    exact hCode a ha

/-- Exact characterization: if equality on representations and on migrated
    values is decidable, `n > 0` and some value is permitted, then `n` codes
    recover every meaning within `eps` if and only if every migrated value is
    covered by `n` permitted centers of radius `eps`. -/
theorem approx_exact {α : Type u} {β : Type v} {M : Type w}
    [DecidableEq α] [DecidableEq β]
    {A : List α} {D : α → M} {eta : α → β} {dist : M → M → Nat}
    {Permitted : M → Prop} {eps n : Nat}
    (hn : 0 < n) (hm : ∃ m0, Permitted m0) :
    ApproxRecovers A D eta dist Permitted eps n ↔
      ∀ b, Covered A D eta dist Permitted eps n b :=
  ⟨approx_lower, approx_upper hn hm⟩

/-- Bit form of the characterization: if equality on representations and on
    migrated values is decidable and some value is permitted, then `k` bits
    (`2 ^ k` codes) recover every meaning within `eps` if and only if every
    migrated value is covered by `2 ^ k` permitted centers of radius `eps`. -/
theorem approx_exact_bits {α : Type u} {β : Type v} {M : Type w}
    [DecidableEq α] [DecidableEq β]
    {A : List α} {D : α → M} {eta : α → β} {dist : M → M → Nat}
    {Permitted : M → Prop} {eps k : Nat}
    (hm : ∃ m0, Permitted m0) :
    ApproxRecovers A D eta dist Permitted eps (2 ^ k) ↔
      ∀ b, Covered A D eta dist Permitted eps (2 ^ k) b :=
  approx_exact (Nat.two_pow_pos k) hm

/-! ## Monotonicity -/

/-- If `eps ≤ eps'` and `n` codes recover every meaning within `eps`, then `n`
    codes recover every meaning within `eps'`. -/
theorem approx_mono_eps {α : Type u} {β : Type v} {M : Type w}
    {A : List α} {D : α → M} {eta : α → β} {dist : M → M → Nat}
    {Permitted : M → Prop} {eps eps' n : Nat} (hle : eps ≤ eps')
    (h : ApproxRecovers A D eta dist Permitted eps n) :
    ApproxRecovers A D eta dist Permitted eps' n := by
  obtain ⟨code, dec, hPerm, hRec⟩ := h
  exact ⟨code, dec, hPerm, fun a ha => Nat.le_trans (hRec a ha) hle⟩

/-- If `n ≤ n'`, and `n > 0` or some value is permitted, and `n` codes recover
    every meaning within `eps`, then `n'` codes do too. This side condition is
    sufficient; it is not claimed to be necessary. It cannot simply be dropped:
    see `approx_mono_codes_needs_condition`. -/
theorem approx_mono_codes {α : Type u} {β : Type v} {M : Type w}
    {A : List α} {D : α → M} {eta : α → β} {dist : M → M → Nat}
    {Permitted : M → Prop} {eps n n' : Nat} (hle : n ≤ n')
    (hside : 0 < n ∨ ∃ m0, Permitted m0)
    (h : ApproxRecovers A D eta dist Permitted eps n) :
    ApproxRecovers A D eta dist Permitted eps n' := by
  obtain ⟨code, dec, hPerm, hRec⟩ := h
  by_cases hn : 0 < n
  · -- Codes beyond `n` decode like code `0`.
    refine ⟨fun a => ⟨(code a).val, Nat.lt_of_lt_of_le (code a).isLt hle⟩,
      fun b j => if hj : j.val < n then dec b ⟨j.val, hj⟩ else dec b ⟨0, hn⟩,
      ?_, ?_⟩
    · intro b j
      show Permitted
        (if hj : j.val < n then dec b ⟨j.val, hj⟩ else dec b ⟨0, hn⟩)
      by_cases hj : j.val < n
      · rw [dif_pos hj]
        exact hPerm _ _
      · rw [dif_neg hj]
        exact hPerm _ _
    · intro a ha
      show dist (if hj : (code a).val < n then dec (eta a) ⟨(code a).val, hj⟩
        else dec (eta a) ⟨0, hn⟩) (D a) ≤ eps
      rw [dif_pos (code a).isLt]
      exact hRec a ha
  · -- With no codes there is no `a` to encode.
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    have empty : α → False := fun a => by
      have hlt := (code a).isLt
      omega
    cases hside with
    | inl hpos => exact absurd hpos hn
    | inr hm =>
      obtain ⟨m0, hm0⟩ := hm
      exact ⟨fun a => (empty a).elim, fun _ _ => m0, fun _ _ => hm0,
        fun a _ => (empty a).elim⟩

/-- Monotonicity in the number of codes fails without a side condition. Take
    the empty list over the empty type, meanings in the empty type, one
    migrated value, distortion constantly zero and tolerance `0`. Then zero
    codes recover everything while one code does not, because a decoder with
    one code would have to return a value of the empty type. -/
theorem approx_mono_codes_needs_condition :
    ApproxRecovers ([] : List Empty) (fun a => a) (fun _ => ())
        (fun _ _ => 0) (fun _ => True) 0 0 ∧
      ¬ ApproxRecovers ([] : List Empty) (fun a => a) (fun _ => ())
        (fun _ _ => 0) (fun _ => True) 0 1 := by
  constructor
  · exact ⟨fun a => (nomatch a), fun _ i => absurd i.isLt (Nat.not_lt_zero _),
      fun _ i => absurd i.isLt (Nat.not_lt_zero _), fun a _ => nomatch a⟩
  · intro h
    obtain ⟨_, dec, _, _⟩ := h
    exact nomatch dec () ⟨0, Nat.one_pos⟩

/-! ## Link with exact recovery -/

/-- If `dist x y = 0` holds exactly when `x = y`, and every value is permitted,
    then `n` codes recover every meaning on `A` within tolerance `0` if and
    only if there are a code assignment `w` with `n` codes and a decoder `dec`
    with `dec (eta a) (w a) = D a` for every `a` in `A`. -/
theorem approx_zero_iff_exact {α : Type u} {β : Type v} {M : Type w}
    {A : List α} {D : α → M} {eta : α → β} {dist : M → M → Nat}
    {Permitted : M → Prop} {n : Nat}
    (hdist : ∀ x y, dist x y = 0 ↔ x = y) (hperm : ∀ m, Permitted m) :
    ApproxRecovers A D eta dist Permitted 0 n ↔
      ∃ (w : α → Fin n) (dec : β → Fin n → M),
        ∀ a, a ∈ A → dec (eta a) (w a) = D a := by
  constructor
  · intro h
    obtain ⟨code, dec, _, hRec⟩ := h
    exact ⟨code, dec, fun a ha =>
      (hdist _ _).mp (Nat.eq_zero_of_le_zero (hRec a ha))⟩
  · intro h
    obtain ⟨code, dec, hRec⟩ := h
    exact ⟨code, dec, fun _ _ => hperm _, fun a ha =>
      Nat.le_of_eq ((hdist _ _).mpr (hRec a ha))⟩

/-! ## Instance: five numbers in one fiber

The representations and meanings are the numbers `0, 1, 2, 10, 11`, all of
which migrate to the same value. Distortion is the absolute difference and
every number is a permitted reconstruction. -/

/-- Absolute difference of two natural numbers. -/
def natDist (x y : Nat) : Nat := (x - y) + (y - x)

/-- The meanings `0, 1, 2, 10, 11`. -/
def sampleList : List Nat := [0, 1, 2, 10, 11]

/-- Recovery for the sample: identity meaning, constant migration, absolute
    difference, every number permitted. -/
def SampleRecovers (eps n : Nat) : Prop :=
  ApproxRecovers sampleList (fun a => a) (fun _ => ()) natDist
    (fun _ => True) eps n

/-- The absolute difference is zero exactly on equal numbers. -/
private theorem natDist_eq_zero_iff (x y : Nat) : natDist x y = 0 ↔ x = y := by
  unfold natDist
  constructor
  · intro h
    exact Nat.le_antisymm (by omega) (by omega)
  · intro h
    rw [h, Nat.sub_self]

/-- With tolerance `1`, two codes suffice: the centers are `1` and `10`. -/
theorem sample_two_codes : SampleRecovers 1 2 := by
  refine ⟨fun a => if a ≤ 2 then 0 else 1,
    fun _ i => if i = 0 then 1 else 10, fun _ _ => True.intro, ?_⟩
  intro a ha
  simp only [sampleList, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide

/- The general upper bound applies to the sample: covering by the centers `1`
   and `10` gives recovery with two codes. -/
example : SampleRecovers 1 2 := by
  refine approx_upper (by decide) ⟨0, True.intro⟩ (fun _ => ?_)
  refine ⟨fun i => if i = 0 then 1 else 10, fun _ => True.intro,
    fun a ha _ => ?_⟩
  simp only [sampleList, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨1, by decide⟩

/-- With tolerance `1`, one code does not suffice: one value cannot be within
    `1` of both `0` and `11`. -/
theorem sample_one_code_insufficient : ¬ SampleRecovers 1 1 := by
  intro h
  obtain ⟨code, dec, _, hRec⟩ := h
  have h0 : natDist (dec () (code 0)) 0 ≤ 1 := hRec 0 (by decide)
  have h11 : natDist (dec () (code 11)) 11 ≤ 1 := hRec 11 (by decide)
  have hc : code 0 = code 11 := Fin.ext (by omega)
  rw [hc] at h0
  unfold natDist at h0 h11
  omega

/-- With tolerance `0`, five codes suffice. -/
theorem sample_five_codes : SampleRecovers 0 5 := by
  refine ⟨fun a => if a = 0 then 0 else if a = 1 then 1 else
      if a = 2 then 2 else if a = 10 then 3 else 4,
    fun _ i => if i.val < 3 then i.val else i.val + 7,
    fun _ _ => True.intro, ?_⟩
  intro a ha
  simp only [sampleList, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide

/-- With tolerance `0`, four codes do not suffice: the five meanings would need
    five different codes. -/
theorem sample_four_codes_insufficient : ¬ SampleRecovers 0 4 := by
  intro h
  obtain ⟨code, dec, hRec⟩ :=
    (approx_zero_iff_exact natDist_eq_zero_iff (fun _ => True.intro)).mp h
  have distinct : ∀ a b, a ∈ sampleList → b ∈ sampleList → a ≠ b →
      (code a).val ≠ (code b).val := by
    intro a b ha hb hab hc
    have ea := hRec a ha
    have eb := hRec b hb
    rw [Fin.ext hc] at ea
    exact hab (ea.symm.trans eb)
  have d01 := distinct 0 1 (by decide) (by decide) (by decide)
  have d02 := distinct 0 2 (by decide) (by decide) (by decide)
  have d0a := distinct 0 10 (by decide) (by decide) (by decide)
  have d0b := distinct 0 11 (by decide) (by decide) (by decide)
  have d12 := distinct 1 2 (by decide) (by decide) (by decide)
  have d1a := distinct 1 10 (by decide) (by decide) (by decide)
  have d1b := distinct 1 11 (by decide) (by decide) (by decide)
  have d2a := distinct 2 10 (by decide) (by decide) (by decide)
  have d2b := distinct 2 11 (by decide) (by decide) (by decide)
  have dab := distinct 10 11 (by decide) (by decide) (by decide)
  have l0 := (code 0).isLt
  have l1 := (code 1).isLt
  have l2 := (code 2).isLt
  have la := (code 10).isLt
  have lb := (code 11).isLt
  omega

/-- With tolerance `1`, the sample is recoverable with `n` codes exactly when
    `n ≥ 2`. -/
theorem sample_capacity_tolerance_one (n : Nat) :
    SampleRecovers 1 n ↔ 2 ≤ n := by
  constructor
  · intro h
    by_cases hn : 2 ≤ n
    · exact hn
    · exact absurd
        (approx_mono_codes (n' := 1) (by omega)
          (Or.inr ⟨0, True.intro⟩) h)
        sample_one_code_insufficient
  · intro hn
    exact approx_mono_codes hn (Or.inl (by decide)) sample_two_codes

/-- With tolerance `0`, the sample is recoverable with `n` codes exactly when
    `n ≥ 5`. -/
theorem sample_capacity_tolerance_zero (n : Nat) :
    SampleRecovers 0 n ↔ 5 ≤ n := by
  constructor
  · intro h
    by_cases hn : 5 ≤ n
    · exact hn
    · exact absurd
        (approx_mono_codes (n' := 4) (by omega)
          (Or.inr ⟨0, True.intro⟩) h)
        sample_four_codes_insufficient
  · intro hn
    exact approx_mono_codes hn (Or.inl (by decide)) sample_five_codes

end Satori.Covering
