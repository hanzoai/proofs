/-
  Exact witness capacity of a migration.

  A finite list `A` holds the reachable representations, `D` gives the meaning
  of each one, and `eta` is the migration. A witness is one of `n` codes stored
  next to `eta a`. This module shows exactly how many codes are needed to
  recover every meaning: given a default meaning `m0 : M`, and with decidable
  equality on meanings and on migrated values, `n > 0` codes are enough if and
  only if no migrated value stands for more than `n` different meanings.

  This extends the lower bound on fibers in `Satori.WitnessEncoding` with the
  matching construction.

  Pure Lean 4.14.0 core.
-/

import Satori.WitnessEncoding

namespace Satori.Capacity

open Satori.WitnessEncoding

universe u v w

/-! ## Finite pigeonhole -/

/-- Remove the largest value `n` from a list over `Fin (n + 1)`. -/
private def removeTop {n : Nat} : List (Fin (n + 1)) → List (Fin n)
  | [] => []
  | x :: xs =>
    if h : x.val < n then
      ⟨x.val, h⟩ :: removeTop xs
    else
      removeTop xs

private theorem mem_of_mem_removeTop {n : Nat} {xs : List (Fin (n + 1))} {y : Fin n}
    (hy : y ∈ removeTop xs) :
    (⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ : Fin (n + 1)) ∈ xs := by
  induction xs with
  | nil => cases hy
  | cons x xs ih =>
    unfold removeTop at hy
    split at hy
    · cases hy with
      | head =>
        cases x
        exact List.Mem.head xs
      | tail _ hTail => exact List.Mem.tail x (ih hTail)
    · exact List.Mem.tail x (ih hy)

private theorem nodup_removeTop {n : Nat} {xs : List (Fin (n + 1))}
    (hNodup : NoDup xs) : NoDup (removeTop xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rcases hNodup with ⟨hxNotMem, hXsNodup⟩
    unfold removeTop
    split
    · refine ⟨?_, ih hXsNodup⟩
      intro hMem
      have hIn := mem_of_mem_removeTop hMem
      cases x
      exact hxNotMem hIn
    · exact ih hXsNodup

private theorem removeTop_length_eq_of_all_lt {n : Nat} {xs : List (Fin (n + 1))}
    (hAll : ∀ x, x ∈ xs → x.val < n) :
    (removeTop xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x.val < n := hAll x (List.Mem.head xs)
    unfold removeTop
    rw [dif_pos hx]
    simp only [List.length_cons]
    rw [ih (fun y hy => hAll y (List.Mem.tail x hy))]

private theorem length_le_removeTop_succ {n : Nat} {xs : List (Fin (n + 1))}
    (hNodup : NoDup xs) :
    xs.length ≤ (removeTop xs).length + 1 := by
  induction xs with
  | nil => exact Nat.zero_le 1
  | cons x xs ih =>
    rcases hNodup with ⟨hxNotMem, hXsNodup⟩
    unfold removeTop
    split
    · simp only [List.length_cons]
      have hSub := ih hXsNodup
      omega
    · rename_i hNotLt
      have hxEq : x.val = n := by
        have hLt := x.isLt
        omega
      have hAllLt : ∀ y, y ∈ xs → y.val < n := by
        intro y hy
        have hyLt := y.isLt
        by_cases hyn : y.val < n
        · exact hyn
        · have hyEq : y.val = n := by omega
          have hxy : x = y := Fin.ext (hxEq.trans hyEq.symm)
          subst hxy
          exact False.elim (hxNotMem hy)
      simp only [List.length_cons, removeTop_length_eq_of_all_lt hAllLt]
      exact Nat.le_refl _

/-- A duplicate-free list over `Fin n` has length at most `n`. -/
private theorem fin_nodup_length_le :
    ∀ (n : Nat) (xs : List (Fin n)), NoDup xs → xs.length ≤ n
  | 0, [], _ => Nat.le_refl 0
  | 0, x :: _, _ => False.elim (Nat.not_lt_zero x.val x.isLt)
  | n + 1, xs, hNodup =>
    Nat.le_trans (length_le_removeTop_succ hNodup)
      (Nat.succ_le_succ
        (fin_nodup_length_le n (removeTop xs) (nodup_removeTop hNodup)))

/-! ## List helpers -/

/-- If the values of `g` on `l` are duplicate-free, and `f` separates any two
    members that `g` separates, then the values of `f` on `l` are
    duplicate-free. -/
private theorem nodup_map_of_refines {α : Type u} {β : Type v} {γ : Type w}
    (f : α → β) (g : α → γ) (l : List α) (hg : NoDup (l.map g))
    (h : ∀ x, x ∈ l → ∀ y, y ∈ l → f x = f y → g x = g y) :
    NoDup (l.map f) := by
  induction l with
  | nil => trivial
  | cons a as ih =>
    rcases hg with ⟨haNot, has⟩
    refine ⟨?_, ih has (fun x hx y hy =>
      h x (List.Mem.tail a hx) y (List.Mem.tail a hy))⟩
    intro hMem
    rcases List.mem_map.mp hMem with ⟨y, hy, hfy⟩
    have hgy : g y = g a :=
      h y (List.Mem.tail a hy) a (List.Mem.head as) hfy
    exact haNot (List.mem_map.mpr ⟨y, hy, hgy⟩)

/-- Position of the first occurrence of `m`; the list length if absent. -/
private def position {M : Type v} [DecidableEq M] (m : M) : List M → Nat
  | [] => 0
  | x :: xs => if x = m then 0 else position m xs + 1

/-- The `i`-th entry of a list, or `d` when `i` is out of range. -/
private def entry {M : Type v} (d : M) : List M → Nat → M
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, i + 1 => entry d xs i

private theorem position_spec {M : Type v} [DecidableEq M] (d m : M) (l : List M)
    (h : m ∈ l) : position m l < l.length ∧ entry d l (position m l) = m := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    unfold position
    by_cases hx : x = m
    · rw [if_pos hx]
      exact ⟨Nat.succ_pos _, hx⟩
    · rw [if_neg hx]
      have hm : m ∈ xs := by
        cases h with
        | head => exact False.elim (hx rfl)
        | tail _ ht => exact ht
      exact ⟨Nat.succ_lt_succ (ih hm).1, (ih hm).2⟩

/-- A duplicate-free list whose members all lie in `ys` is no longer than
    `ys`. -/
private theorem nodup_length_le_of_subset {α : Type u} [DecidableEq α]
    (xs ys : List α) (hNodup : NoDup xs) (hSub : ∀ x, x ∈ xs → x ∈ ys) :
    xs.length ≤ ys.length := by
  cases ys with
  | nil =>
    cases xs with
    | nil => exact Nat.le_refl 0
    | cons x _ => exact nomatch (hSub x (List.Mem.head _))
  | cons d rest =>
    let f : α → Fin (d :: rest).length := fun x =>
      if h : position x (d :: rest) < (d :: rest).length then
        ⟨position x (d :: rest), h⟩
      else ⟨0, Nat.succ_pos _⟩
    have hval : ∀ x, x ∈ xs → (f x).val = position x (d :: rest) := by
      intro x hx
      have h := (position_spec d x (d :: rest) (hSub x hx)).1
      simp only [f, dif_pos h]
    have hId : NoDup (xs.map (fun x => x)) := by
      rw [List.map_id']
      exact hNodup
    have hMap : NoDup (xs.map f) := by
      refine nodup_map_of_refines f (fun x => x) xs hId ?_
      intro x hx y hy hxy
      have hp : position x (d :: rest) = position y (d :: rest) := by
        rw [← hval x hx, ← hval y hy, hxy]
      have ex := (position_spec d x (d :: rest) (hSub x hx)).2
      have ey := (position_spec d y (d :: rest) (hSub y hy)).2
      rw [hp] at ex
      exact ex.symm.trans ey
    have hLen := fin_nodup_length_le _ (xs.map f) hMap
    rw [List.length_map] at hLen
    exact hLen

/-- Keep one element for each distinct value of `key`. -/
private def keepOne {α : Type u} {M : Type v} [DecidableEq M] (key : α → M) :
    List α → List α
  | [] => []
  | a :: as =>
    if key a ∈ (keepOne key as).map key then keepOne key as
    else a :: keepOne key as

private theorem mem_of_mem_keepOne {α : Type u} {M : Type v} [DecidableEq M]
    (key : α → M) (l : List α) (x : α) (h : x ∈ keepOne key l) : x ∈ l := by
  induction l with
  | nil => exact h
  | cons a as ih =>
    unfold keepOne at h
    split at h
    · exact List.Mem.tail a (ih h)
    · cases h with
      | head => exact List.Mem.head as
      | tail _ ht => exact List.Mem.tail a (ih ht)

private theorem nodup_keys_keepOne {α : Type u} {M : Type v} [DecidableEq M]
    (key : α → M) (l : List α) : NoDup ((keepOne key l).map key) := by
  induction l with
  | nil => trivial
  | cons a as ih =>
    unfold keepOne
    split
    · exact ih
    · rename_i h
      exact ⟨h, ih⟩

private theorem keepOne_covers {α : Type u} {M : Type v} [DecidableEq M]
    (key : α → M) (l : List α) (x : α) (h : x ∈ l) :
    key x ∈ (keepOne key l).map key := by
  induction l with
  | nil => cases h
  | cons a as ih =>
    unfold keepOne
    split
    · rename_i hdup
      cases h with
      | head => exact hdup
      | tail _ ht => exact ih ht
    · cases h with
      | head => exact List.Mem.head _
      | tail _ ht => exact List.Mem.tail _ (ih ht)

/-! ## Recovery, representatives and multiplicity -/

section Definitions

variable {α : Type u} {M : Type v} {β : Type w}

/-- `n` witness codes suffice: there are a witness `w` and a decoder `dec` such
    that every reachable `a` has its meaning `D a` returned from `eta a` and
    `w a`. -/
def Recovers (A : List α) (D : α → M) (eta : α → β) (n : Nat) : Prop :=
  ∃ (w : α → Fin n) (dec : β → Fin n → M),
    ∀ a, a ∈ A → dec (eta a) (w a) = D a

variable [DecidableEq M] [DecidableEq β]

/-- One reachable element of the fiber over `b` for each distinct meaning. -/
def reps (A : List α) (D : α → M) (eta : α → β) (b : β) : List α :=
  keepOne D (A.filter (fun a => decide (eta a = b)))

/-- The number of distinct meanings among reachable elements that migrate to
    `b`. -/
def mult (A : List α) (D : α → M) (eta : α → β) (b : β) : Nat :=
  (reps A D eta b).length

/-- With decidable equality on meanings and on migrated values, every
    representative of the fiber over `b` is reachable and migrates to `b`. -/
theorem reps_mem (A : List α) (D : α → M) (eta : α → β) (b : β) (a : α)
    (h : a ∈ reps A D eta b) : a ∈ A ∧ eta a = b := by
  have hf := List.mem_filter.mp (mem_of_mem_keepOne D _ a h)
  exact ⟨hf.1, of_decide_eq_true hf.2⟩

/-- With decidable equality on meanings and on migrated values, the
    representatives of a fiber have pairwise distinct meanings. -/
theorem reps_distinct (A : List α) (D : α → M) (eta : α → β) (b : β) :
    NoDup ((reps A D eta b).map D) :=
  nodup_keys_keepOne D _

/-- With decidable equality on meanings and on migrated values, every
    reachable element migrating to `b` has a representative of that fiber with
    the same meaning. -/
theorem reps_cover (A : List α) (D : α → M) (eta : α → β) (b : β) (a : α)
    (ha : a ∈ A) (hb : eta a = b) :
    ∃ r, r ∈ reps A D eta b ∧ D r = D a := by
  have hf : a ∈ A.filter (fun a => decide (eta a = b)) :=
    List.mem_filter.mpr ⟨ha, decide_eq_true hb⟩
  exact List.mem_map.mp (keepOne_covers D _ a hf)

/-! ## Capacity -/

/-- Necessity: with decidable equality on meanings and on migrated values,
    if `n` codes suffice then every semantic multiplicity is at most `n`. -/
theorem capacity_lower (A : List α) (D : α → M) (eta : α → β) (n : Nat)
    (h : Recovers A D eta n) (b : β) : mult A D eta b ≤ n := by
  rcases h with ⟨w, dec, hdec⟩
  have hNodup : NoDup ((reps A D eta b).map w) := by
    refine nodup_map_of_refines w D _ (reps_distinct A D eta b) ?_
    intro x hx y hy hxy
    have mx := reps_mem A D eta b x hx
    have my := reps_mem A D eta b y hy
    rw [← hdec x mx.1, ← hdec y my.1, mx.2, my.2, hxy]
  have hLen := fin_nodup_length_le n _ hNodup
  rw [List.length_map] at hLen
  exact hLen

/-- Achievability: with decidable equality on meanings and on migrated
    values, given a default meaning `m0 : M`, if `n > 0` and every semantic
    multiplicity is at most `n`, then `n` codes suffice. The value `m0` fills
    decoder inputs that no reachable element produces. -/
theorem capacity_upper (A : List α) (D : α → M) (eta : α → β) (n : Nat)
    (m0 : M) (hn : 0 < n) (h : ∀ b, mult A D eta b ≤ n) :
    Recovers A D eta n := by
  refine ⟨fun a =>
      if hi : position (D a) ((reps A D eta (eta a)).map D) < n then
        ⟨position (D a) ((reps A D eta (eta a)).map D), hi⟩
      else ⟨0, hn⟩,
    fun b i => entry m0 ((reps A D eta b).map D) i.val, ?_⟩
  intro a ha
  have hmem : D a ∈ (reps A D eta (eta a)).map D :=
    List.mem_map.mpr (reps_cover A D eta (eta a) a ha rfl)
  have hs := position_spec m0 (D a) _ hmem
  have hlt : position (D a) ((reps A D eta (eta a)).map D) < n := by
    have h1 := hs.1
    rw [List.length_map] at h1
    exact Nat.lt_of_lt_of_le h1 (h (eta a))
  simp only [dif_pos hlt]
  exact hs.2

/-- Exact capacity: with decidable equality on meanings and on migrated
    values, given a default meaning `m0 : M` and `n > 0`, `n` codes suffice if
    and only if every semantic multiplicity is at most `n`. -/
theorem capacity_exact (A : List α) (D : α → M) (eta : α → β) (n : Nat)
    (m0 : M) (hn : 0 < n) :
    Recovers A D eta n ↔ ∀ b, mult A D eta b ≤ n :=
  ⟨fun h b => capacity_lower A D eta n h b,
    fun h => capacity_upper A D eta n m0 hn h⟩

/-- With decidable equality on meanings and on migrated values, and given a
    default meaning `m0 : M`, `2 ^ k` codes (`k` bits of witness) suffice if and
    only if every semantic multiplicity is at most `2 ^ k`. -/
theorem capacity_bits (A : List α) (D : α → M) (eta : α → β) (m0 : M)
    (k : Nat) :
    Recovers A D eta (2 ^ k) ↔ ∀ b, mult A D eta b ≤ 2 ^ k :=
  capacity_exact A D eta (2 ^ k) m0 (Nat.pos_pow_of_pos k (by decide))

/-- With decidable equality on meanings and on migrated values, and given a
    default meaning `m0 : M`, one code (that is, no witness information)
    suffices if and only if any two reachable elements with the same migrated
    value have the same meaning. -/
theorem witness_free_iff (A : List α) (D : α → M) (eta : α → β) (m0 : M) :
    Recovers A D eta 1 ↔
      ∀ a a', a ∈ A → a' ∈ A → eta a = eta a' → D a = D a' := by
  constructor
  · rintro ⟨w, dec, hdec⟩ a a' ha ha' he
    have hw : w a = w a' := by
      apply Fin.ext
      have h1 := (w a).isLt
      have h2 := (w a').isLt
      omega
    rw [← hdec a ha, ← hdec a' ha', he, hw]
  · intro h
    refine capacity_upper A D eta 1 m0 (by decide) ?_
    intro b
    have hm := reps_mem A D eta b
    have hd := reps_distinct A D eta b
    unfold mult
    match hr : reps A D eta b with
    | [] => exact Nat.zero_le 1
    | [_] => exact Nat.le_refl 1
    | x :: y :: rest =>
      rw [hr] at hm hd
      have mx := hm x (List.Mem.head _)
      have my := hm y (List.Mem.tail _ (List.Mem.head _))
      have hxy : D x = D y := h x y mx.1 my.1 (mx.2.trans my.2.symm)
      have hmem : D x ∈ D y :: rest.map D := by
        rw [hxy]
        exact List.Mem.head _
      exact False.elim (hd.1 hmem)

omit [DecidableEq M] [DecidableEq β] in
/-- `2 ^ k` codes suffice if and only if there are a witness with values in
    the `k`-bit vectors and a decoder recovering the meaning of every reachable
    element. -/
theorem recovers_bitvec_iff (A : List α) (D : α → M) (eta : α → β) (k : Nat) :
    Recovers A D eta (2 ^ k) ↔
      ∃ (w : α → BitVec k) (dec : β → BitVec k → M),
        ∀ a, a ∈ A → dec (eta a) (w a) = D a := by
  constructor
  · rintro ⟨w, dec, hdec⟩
    exact ⟨fun a => BitVec.ofFin (w a), fun b v => dec b v.toFin, hdec⟩
  · rintro ⟨w, dec, hdec⟩
    exact ⟨fun a => (w a).toFin, fun b i => dec b (BitVec.ofFin i), hdec⟩

end Definitions

/-! ## Identity semantics: every representation is its own meaning -/

section Identity

variable {α : Type u} {β : Type w} [DecidableEq α] [DecidableEq β]

/-- Take `D = id`, with decidable equality on representations and on migrated
    values. If a duplicate-free list `F` enumerates exactly the reachable
    elements migrating to `b`, then the multiplicity at `b` is the length of
    `F`. -/
theorem identity_mult_eq_length (A F : List α) (eta : α → β) (b : β)
    (hNodup : NoDup F) (hF : ∀ x, x ∈ F ↔ x ∈ A ∧ eta x = b) :
    mult A (fun a => a) eta b = F.length := by
  have hr : NoDup (reps A (fun a => a) eta b) := by
    have h := reps_distinct A (fun a => a) eta b
    rw [List.map_id'] at h
    exact h
  apply Nat.le_antisymm
  · exact nodup_length_le_of_subset _ _ hr
      (fun x hx => (hF x).mpr (reps_mem A _ eta b x hx))
  · refine nodup_length_le_of_subset _ _ hNodup (fun x hx => ?_)
    have h := (hF x).mp hx
    rcases reps_cover A (fun a => a) eta b x h.1 h.2 with ⟨r, hr', hrx⟩
    have e : r = x := hrx
    exact e ▸ hr'

/-- Take `D = id`, with decidable equality on representations and on migrated
    values. If `n` codes suffice on `A`, then any duplicate-free list of
    reachable elements lying in one fiber has length at most `n`. -/
theorem identity_fiber_lower (A F : List α) (eta : α → β) (b : β) (n : Nat)
    (h : Recovers A (fun a => a) eta n) (hNodup : NoDup F)
    (hA : ∀ x, x ∈ F → x ∈ A) (hb : ∀ x, x ∈ F → eta x = b) :
    F.length ≤ n := by
  refine Nat.le_trans (nodup_length_le_of_subset F
    (reps A (fun a => a) eta b) hNodup (fun x hx => ?_))
    (capacity_lower A _ eta n h b)
  rcases reps_cover A (fun a => a) eta b x (hA x hx) (hb x hx) with
    ⟨r, hr, hrx⟩
  have e : r = x := hrx
  exact e ▸ hr

/-- Take `D = id`, with decidable equality on representations and on migrated
    values, and let the reachable set be a duplicate-free list `F` lying in one
    fiber. Given a default representation `a0` and `n > 0`, `n` codes suffice if
    and only if `F` has at most `n` elements. -/
theorem identity_fiber_exact (F : List α) (eta : α → β) (b : β) (n : Nat)
    (a0 : α) (hn : 0 < n) (hNodup : NoDup F) (hb : ∀ x, x ∈ F → eta x = b) :
    Recovers F (fun a => a) eta n ↔ F.length ≤ n := by
  constructor
  · intro h
    exact identity_fiber_lower F F eta b n h hNodup (fun _ hx => hx) hb
  · intro hlen
    refine capacity_upper F _ eta n a0 hn (fun c => ?_)
    have hr : NoDup (reps F (fun a => a) eta c) := by
      have h := reps_distinct F (fun a => a) eta c
      rw [List.map_id'] at h
      exact h
    exact Nat.le_trans
      (nodup_length_le_of_subset _ F hr
        (fun x hx => (reps_mem F _ eta c x hx).1))
      hlen

omit [DecidableEq α] [DecidableEq β] in
/-- If a duplicate-free list `F` lies in one fiber of `eta` and has more than
    `2 ^ k` elements, then no `k`-bit witness and decoder recover every member
    of `F`. No decidable equality is needed. This implies the conclusion of
    `Satori.WitnessEncoding.offshell_witness_bits_impossible_below_fiber`, whose
    statement refutes recovery on the whole type, because recovery on the whole
    type includes recovery on `F`. -/
theorem identity_bits_impossible_below_fiber (F : List α) (eta : α → β)
    (b : β) (k : Nat) (hNodup : NoDup F) (hb : ∀ x, x ∈ F → eta x = b)
    (hLarge : 2 ^ k < F.length) :
    ¬ ∃ (w : α → BitVec k) (dec : β → BitVec k → α),
      ∀ a, a ∈ F → dec (eta a) (w a) = a := by
  rintro ⟨w, dec, hdec⟩
  have hId : NoDup (F.map (fun x => x)) := by
    rw [List.map_id']
    exact hNodup
  have hMap : NoDup (F.map (fun x => (w x).toFin)) := by
    refine nodup_map_of_refines _ (fun x => x) F hId (fun x hx y hy hxy => ?_)
    have hw : w x = w y := BitVec.eq_of_toFin_eq hxy
    rw [← hdec x hx, ← hdec y hy, hb x hx, hb y hy, hw]
  have hLen := fin_nodup_length_le _ _ hMap
  rw [List.length_map] at hLen
  exact Nat.not_lt.mpr hLen hLarge

end Identity

/-! ## Instances -/

/-- Reachable values `0, 1, 2, 3`, all migrating to one point, with meaning
    `a % 3`: the multiplicity is 3, smaller than the fiber size 4. -/
theorem three_meanings_mult :
    mult [0, 1, 2, 3] (fun a : Nat => a % 3) (fun _ => ()) () = 3 := by
  decide

/-- In that example two codes (one bit) do not suffice. -/
theorem three_meanings_two_codes_impossible :
    ¬ Recovers [0, 1, 2, 3] (fun a : Nat => a % 3) (fun _ => ()) 2 := by
  intro h
  have hle := capacity_lower _ _ _ _ h ()
  rw [three_meanings_mult] at hle
  exact absurd hle (by decide)

/-- In that example three codes suffice. -/
theorem three_meanings_three_codes :
    Recovers [0, 1, 2, 3] (fun a : Nat => a % 3) (fun _ => ()) 3 := by
  refine capacity_upper _ _ _ 3 0 (by decide) (fun b => ?_)
  cases b
  rw [three_meanings_mult]
  exact Nat.le_refl 3

/-- In that example one bit fails and two bits suffice. -/
theorem three_meanings_needs_two_bits :
    ¬ Recovers [0, 1, 2, 3] (fun a : Nat => a % 3) (fun _ => ()) (2 ^ 1) ∧
      Recovers [0, 1, 2, 3] (fun a : Nat => a % 3) (fun _ => ()) (2 ^ 2) := by
  refine ⟨three_meanings_two_codes_impossible, ?_⟩
  refine (capacity_bits _ _ _ 0 2).mpr (fun b => ?_)
  cases b
  rw [three_meanings_mult]
  decide

/-- For reachable values `0, 1, 2, 3`, migration `a ↦ a % 2` and meaning
    "`a` is even": the migration merges two distinct reachable values, and one
    code still recovers every meaning because merged values share it. -/
theorem merged_values_witness_free :
    (∃ a a' : Nat, a ∈ [0, 1, 2, 3] ∧ a' ∈ [0, 1, 2, 3] ∧ a ≠ a' ∧
        a % 2 = a' % 2) ∧
      Recovers [0, 1, 2, 3] (fun a : Nat => decide (a % 2 = 0))
        (fun a => a % 2) 1 := by
  refine ⟨⟨0, 2, by decide, by decide, by decide, rfl⟩, ?_⟩
  refine (witness_free_iff _ _ _ false).mpr (fun a a' _ _ h => ?_)
  have h' : a % 2 = a' % 2 := h
  show decide (a % 2 = 0) = decide (a' % 2 = 0)
  rw [h']

/-- The default meaning in `capacity_upper` cannot be dropped: with no
    reachable elements, an empty type of meanings and a one-point codomain of
    the migration, every multiplicity is at most 1, yet one code does not
    suffice because no decoder exists. -/
theorem default_meaning_needed :
    (∀ b, mult ([] : List Empty) (fun e => e) (fun _ => ()) b ≤ 1) ∧
      ¬ Recovers ([] : List Empty) (fun e => e) (fun _ => ()) 1 := by
  refine ⟨fun _ => Nat.zero_le 1, ?_⟩
  rintro ⟨_, dec, _⟩
  exact nomatch (dec () 0)

end Satori.Capacity
