/-
  Satori.Search: a semantics for the five horn outcomes.

  In `Satori.CertifiedEvolution` the outcomes `HornOutcome` are an enumeration,
  and `classifyHornSearch` takes a filler count and two Boolean flags supplied
  by the caller. Here a search result carries the fillers it found, a proof that
  each one passes the filler predicate, a proof that they are pairwise distinct,
  and, when it claims to be exhaustive, a proof that no filler is missing.
  The classifier reads only this record. Four outcomes are shown to imply a
  statement about the fillers of the predicate; `Unresolved` implies only that
  the record is empty and not exhaustive. For exhaustive records, three of the
  outcomes are characterised by how many fillers the predicate has. Building an
  exhaustive record from a candidate list needs decidable equality on the
  elements and a proof that the list contains every filler.
-/
import Satori.CertifiedEvolution

namespace Satori.Search

open Satori.CertifiedEvolution

/-! ## 1. Duplicate-free lists -/

/-- `NoDup l` holds when the entries of `l` are pairwise distinct. -/
def NoDup {F : Type} : List F → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDup xs

/-- For a type with decidable equality, remove repeated entries, keeping the
    last occurrence of each. -/
def dedup {F : Type} [DecidableEq F] : List F → List F
  | [] => []
  | x :: xs => if x ∈ dedup xs then dedup xs else x :: dedup xs

/-- With decidable equality, an element belongs to `dedup l` exactly when it
    belongs to `l`. -/
private theorem mem_dedup {F : Type} [DecidableEq F] (a : F) (l : List F) :
    a ∈ dedup l ↔ a ∈ l := by
  induction l with
  | nil => exact Iff.rfl
  | cons x xs ih =>
    unfold dedup
    by_cases h : x ∈ dedup xs
    · rw [if_pos h, List.mem_cons]
      constructor
      · intro ha
        exact Or.inr (ih.mp ha)
      · intro ha
        cases ha with
        | inl hax => rw [hax]; exact h
        | inr hxs => exact ih.mpr hxs
    · rw [if_neg h, List.mem_cons, List.mem_cons, ih]

/-- With decidable equality, the list `dedup l` has pairwise distinct
    entries. -/
private theorem nodup_dedup {F : Type} [DecidableEq F] (l : List F) : NoDup (dedup l) := by
  induction l with
  | nil => exact True.intro
  | cons x xs ih =>
    unfold dedup
    by_cases h : x ∈ dedup xs
    · rw [if_pos h]; exact ih
    · rw [if_neg h]; exact ⟨h, ih⟩

/-! ## 2. Search results and their classification -/

/-- The result of a search for fillers of the predicate `isFiller`.
    `found` lists pairwise distinct elements that satisfy the predicate.
    If `exhaustive = true`, then `exhaustive_cert` proves that every element
    satisfying the predicate is in `found`. -/
structure SearchResult (F : Type) (isFiller : F → Bool) where
  found : List F
  found_valid : ∀ f, f ∈ found → isFiller f = true
  found_nodup : NoDup found
  exhaustive : Bool
  exhaustive_cert : exhaustive = true → ∀ f, isFiller f = true → f ∈ found

/-- The horn outcome of a search result, determined by the number of fillers
    found (none, one, at least two) and, when fewer than two were found, the
    exhaustiveness flag. -/
def classify {F : Type} {isFiller : F → Bool}
    (r : SearchResult F isFiller) : HornOutcome :=
  match r.found, r.exhaustive with
  | [], true => .ProvenObstruction
  | [], false => .Unresolved
  | [_], true => .UniqueFillerProven
  | [_], false => .VerifiedFiller
  | _ :: _ :: _, _ => .MultipleFillers

/-! ## 3. Soundness of the classifier -/

/-- If a search result is classified `ProvenObstruction`, then no element
    satisfies the filler predicate. -/
theorem proven_obstruction_sound {F : Type} {isFiller : F → Bool}
    (r : SearchResult F isFiller)
    (h : classify r = HornOutcome.ProvenObstruction) :
    ¬ ∃ f, isFiller f = true := by
  rcases r with ⟨found, valid, nodup, ex, cert⟩
  rcases found with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> cases ex <;> simp [classify] at h
  intro hf
  cases hf with
  | intro f hf => exact List.not_mem_nil f (cert rfl f hf)

/-- If a search result is classified `UniqueFillerProven`, then there is an
    element satisfying the predicate, and every element satisfying the predicate
    equals it. -/
theorem unique_filler_sound {F : Type} {isFiller : F → Bool}
    (r : SearchResult F isFiller)
    (h : classify r = HornOutcome.UniqueFillerProven) :
    ∃ f, isFiller f = true ∧ ∀ g, isFiller g = true → g = f := by
  rcases r with ⟨found, valid, nodup, ex, cert⟩
  rcases found with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> cases ex <;> simp [classify] at h
  exact ⟨a, valid a (List.mem_cons_self a []),
    fun g hg => List.mem_singleton.mp (cert rfl g hg)⟩

/-- If a search result is classified `MultipleFillers`, then two distinct
    elements satisfy the filler predicate. -/
theorem multiple_fillers_sound {F : Type} {isFiller : F → Bool}
    (r : SearchResult F isFiller)
    (h : classify r = HornOutcome.MultipleFillers) :
    ∃ f g, f ≠ g ∧ isFiller f = true ∧ isFiller g = true := by
  rcases r with ⟨found, valid, nodup, ex, cert⟩
  rcases found with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> cases ex <;> simp [classify] at h
  all_goals
    refine ⟨a, b, ?_, valid a (List.mem_cons_self a _),
      valid b (List.mem_cons_of_mem a (List.mem_cons_self b t))⟩
    intro hab
    apply nodup.1
    rw [hab]
    exact List.mem_cons_self b t

/-- If a search result is classified `VerifiedFiller`, then some element
    satisfies the filler predicate. -/
theorem verified_filler_sound {F : Type} {isFiller : F → Bool}
    (r : SearchResult F isFiller)
    (h : classify r = HornOutcome.VerifiedFiller) :
    ∃ f, isFiller f = true := by
  rcases r with ⟨found, valid, nodup, ex, cert⟩
  rcases found with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> cases ex <;> simp [classify] at h
  exact ⟨a, valid a (List.mem_cons_self a [])⟩

/-- If a search result is classified `Unresolved`, then it found nothing and
    does not claim to be exhaustive. -/
theorem unresolved_empty_not_exhaustive {F : Type} {isFiller : F → Bool}
    (r : SearchResult F isFiller)
    (h : classify r = HornOutcome.Unresolved) :
    r.found = [] ∧ r.exhaustive = false := by
  rcases r with ⟨found, valid, nodup, ex, cert⟩
  rcases found with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> cases ex <;> simp [classify] at h
  exact ⟨rfl, rfl⟩

/-- The search result that found nothing and makes no exhaustiveness claim. It
    can be built over any filler predicate. -/
def emptyResult {F : Type} (isFiller : F → Bool) : SearchResult F isFiller where
  found := []
  found_valid := fun f hf => absurd hf (List.not_mem_nil f)
  found_nodup := True.intro
  exhaustive := false
  exhaustive_cert := fun h => Bool.noConfusion h

/-- Over every filler predicate, the empty non-exhaustive result is classified
    `Unresolved`. -/
private theorem empty_result_unresolved {F : Type} (isFiller : F → Bool) :
    classify (emptyResult isFiller) = HornOutcome.Unresolved :=
  rfl

/-- There are two search results over `Fin 4`, both classified `Unresolved`,
    such that the predicate of the first has a filler and the predicate of the
    second has none. Hence `Unresolved` decides neither existence nor
    non-existence of a filler. -/
theorem unresolved_not_obstruction_instances :
    ∃ (p q : Fin 4 → Bool)
      (r : SearchResult (Fin 4) p) (s : SearchResult (Fin 4) q),
      classify r = HornOutcome.Unresolved ∧
      classify s = HornOutcome.Unresolved ∧
      (∃ f, p f = true) ∧ ¬ ∃ f, q f = true :=
  ⟨fun f => f == 2, fun _ => false,
    emptyResult _, emptyResult _,
    empty_result_unresolved _, empty_result_unresolved _, ⟨2, rfl⟩,
    fun h => by cases h with | intro _ hf => exact Bool.noConfusion hf⟩

/-! ## 4. Exhaustive results decide the three complete outcomes -/

/-- An exhaustive search result is classified `ProvenObstruction` if and only if
    no element satisfies the filler predicate. -/
theorem exhaustive_obstruction_iff {F : Type} {isFiller : F → Bool}
    (r : SearchResult F isFiller) (hr : r.exhaustive = true) :
    classify r = HornOutcome.ProvenObstruction ↔ ¬ ∃ f, isFiller f = true := by
  refine ⟨proven_obstruction_sound r, fun hno => ?_⟩
  rcases r with ⟨found, valid, nodup, ex, cert⟩
  cases hr
  cases found with
  | nil => rfl
  | cons a t => exact absurd ⟨a, valid a (List.mem_cons_self a t)⟩ hno

/-- An exhaustive search result is classified `UniqueFillerProven` if and only
    if exactly one element satisfies the filler predicate. -/
theorem exhaustive_unique_iff {F : Type} {isFiller : F → Bool}
    (r : SearchResult F isFiller) (hr : r.exhaustive = true) :
    classify r = HornOutcome.UniqueFillerProven ↔
      ∃ f, isFiller f = true ∧ ∀ g, isFiller g = true → g = f := by
  refine ⟨unique_filler_sound r, fun huniq => ?_⟩
  rcases r with ⟨found, valid, nodup, ex, cert⟩
  cases hr
  cases huniq with
  | intro f hf =>
    rcases found with _ | ⟨a, _ | ⟨b, t⟩⟩
    · exact absurd (cert rfl f hf.1) (List.not_mem_nil f)
    · rfl
    · have ha : a = f := hf.2 a (valid a (List.mem_cons_self a _))
      have hb : b = f :=
        hf.2 b (valid b (List.mem_cons_of_mem a (List.mem_cons_self b t)))
      have hab : a = b := ha.trans hb.symm
      exact absurd (hab ▸ List.mem_cons_self b t) nodup.1

/-- An exhaustive search result is classified `MultipleFillers` if and only if
    two distinct elements satisfy the filler predicate. -/
theorem exhaustive_multiple_iff {F : Type} {isFiller : F → Bool}
    (r : SearchResult F isFiller) (hr : r.exhaustive = true) :
    classify r = HornOutcome.MultipleFillers ↔
      ∃ f g, f ≠ g ∧ isFiller f = true ∧ isFiller g = true := by
  refine ⟨multiple_fillers_sound r, fun htwo => ?_⟩
  rcases r with ⟨found, valid, nodup, ex, cert⟩
  cases hr
  cases htwo with
  | intro f htwo =>
    cases htwo with
    | intro g h =>
      have hfm := cert rfl f h.2.1
      have hgm := cert rfl g h.2.2
      rcases found with _ | ⟨a, _ | ⟨b, t⟩⟩
      · exact absurd hfm (List.not_mem_nil f)
      · have hfa : f = a := List.mem_singleton.mp hfm
        have hga : g = a := List.mem_singleton.mp hgm
        exact absurd (hfa.trans hga.symm) h.1
      · rfl

/-! ## 5. Exhaustive search over a complete candidate list -/

/-- For a type with decidable equality, the search result obtained from a list
    `cands` that contains every filler: keep the candidates that pass the
    predicate and remove repetitions. The completeness hypothesis is what
    certifies exhaustiveness. -/
def exhaustiveSearch {F : Type} [DecidableEq F] (isFiller : F → Bool)
    (cands : List F) (complete : ∀ f, isFiller f = true → f ∈ cands) :
    SearchResult F isFiller where
  found := dedup (cands.filter isFiller)
  found_valid := fun f hf =>
    (List.mem_filter.mp ((mem_dedup f _).mp hf)).2
  found_nodup := nodup_dedup _
  exhaustive := true
  exhaustive_cert := fun _ f hf =>
    (mem_dedup f _).mpr (List.mem_filter.mpr ⟨complete f hf, hf⟩)

/-- Let equality on `F` be decidable and let `cands` contain every element that
    satisfies the predicate. Then the exhaustive search over `cands` is
    classified `ProvenObstruction` if and only if no element satisfies the
    predicate. -/
theorem search_obstruction_iff {F : Type} [DecidableEq F] (isFiller : F → Bool)
    (cands : List F) (complete : ∀ f, isFiller f = true → f ∈ cands) :
    classify (exhaustiveSearch isFiller cands complete) =
        HornOutcome.ProvenObstruction ↔
      ¬ ∃ f, isFiller f = true :=
  exhaustive_obstruction_iff _ rfl

/-- Let equality on `F` be decidable and let `cands` contain every element that
    satisfies the predicate. Then the exhaustive search over `cands` is
    classified `UniqueFillerProven` if and only if exactly one element satisfies
    the predicate. -/
theorem search_unique_iff {F : Type} [DecidableEq F] (isFiller : F → Bool)
    (cands : List F) (complete : ∀ f, isFiller f = true → f ∈ cands) :
    classify (exhaustiveSearch isFiller cands complete) =
        HornOutcome.UniqueFillerProven ↔
      ∃ f, isFiller f = true ∧ ∀ g, isFiller g = true → g = f :=
  exhaustive_unique_iff _ rfl

/-- Let equality on `F` be decidable and let `cands` contain every element that
    satisfies the predicate. Then the exhaustive search over `cands` is
    classified `MultipleFillers` if and only if two distinct elements satisfy
    the predicate. -/
theorem search_multiple_iff {F : Type} [DecidableEq F] (isFiller : F → Bool)
    (cands : List F) (complete : ∀ f, isFiller f = true → f ∈ cands) :
    classify (exhaustiveSearch isFiller cands complete) =
        HornOutcome.MultipleFillers ↔
      ∃ f g, f ≠ g ∧ isFiller f = true ∧ isFiller g = true :=
  exhaustive_multiple_iff _ rfl

/-! ## 6. Agreement with the existing classifier -/

/-- For every search result `r`, `classify r` equals `classifyHornSearch`
    applied to the length of `r.found`, with the exhaustiveness flag of `r` used
    both as the uniqueness flag and as the obstruction flag. -/
theorem classify_eq_classifyHornSearch {F : Type} {isFiller : F → Bool}
    (r : SearchResult F isFiller) :
    classify r =
      classifyHornSearch r.found.length r.exhaustive r.exhaustive := by
  rcases r with ⟨found, valid, nodup, ex, cert⟩
  rcases found with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> cases ex <;> rfl

/-! ## 7. One instance of each outcome over `Fin 4` -/

/-- The predicate on `Fin 4` with no filler. -/
def noFiller : Fin 4 → Bool := fun _ => false

/-- The predicate on `Fin 4` whose only filler is `2`. -/
def oneFiller : Fin 4 → Bool := fun f => decide (f = 2)

/-- The predicate on `Fin 4` whose fillers are `1` and `2`. -/
def twoFillers : Fin 4 → Bool := fun f => decide (f = 1 ∨ f = 2)

/-- The list `0, 1, 2, 3` contains every element of `Fin 4`. -/
private theorem mem_fin_four : ∀ f : Fin 4, f ∈ ([0, 1, 2, 3] : List (Fin 4)) := by
  decide

/-- Exhaustive search for `noFiller`. -/
def obstructionResult : SearchResult (Fin 4) noFiller :=
  exhaustiveSearch noFiller [0, 1, 2, 3] (fun f _ => mem_fin_four f)

/-- Exhaustive search for `oneFiller`. -/
def uniqueResult : SearchResult (Fin 4) oneFiller :=
  exhaustiveSearch oneFiller [0, 1, 2, 3] (fun f _ => mem_fin_four f)

/-- A non-exhaustive result for `oneFiller` that found the filler `2`. -/
def verifiedResult : SearchResult (Fin 4) oneFiller where
  found := [2]
  found_valid := by decide
  found_nodup := ⟨List.not_mem_nil _, True.intro⟩
  exhaustive := false
  exhaustive_cert := fun h => Bool.noConfusion h

/-- Exhaustive search for `twoFillers`. -/
def multipleResult : SearchResult (Fin 4) twoFillers :=
  exhaustiveSearch twoFillers [0, 1, 2, 3] (fun f _ => mem_fin_four f)

/-- A non-exhaustive result for `oneFiller` that found nothing. -/
def unresolvedResult : SearchResult (Fin 4) oneFiller :=
  emptyResult oneFiller

/-- The exhaustive search over the list `0, 1, 2, 3` in `Fin 4` for the
    predicate with no filler is classified `ProvenObstruction`. -/
theorem obstruction_instance :
    classify obstructionResult = HornOutcome.ProvenObstruction := by
  decide

/-- The exhaustive search over the list `0, 1, 2, 3` in `Fin 4` for the
    predicate whose only filler is `2` is classified `UniqueFillerProven`. -/
theorem unique_instance :
    classify uniqueResult = HornOutcome.UniqueFillerProven := by
  decide

/-- The non-exhaustive result that found only `2`, for the predicate on `Fin 4`
    whose only filler is `2`, is classified `VerifiedFiller`. -/
theorem verified_instance :
    classify verifiedResult = HornOutcome.VerifiedFiller := by
  decide

/-- The exhaustive search over the list `0, 1, 2, 3` in `Fin 4` for the
    predicate whose fillers are `1` and `2` is classified `MultipleFillers`. -/
theorem multiple_instance :
    classify multipleResult = HornOutcome.MultipleFillers := by
  decide

/-- The empty non-exhaustive result for the predicate on `Fin 4` whose only
    filler is `2` is classified `Unresolved`, although that predicate has a
    filler. -/
theorem unresolved_instance :
    classify unresolvedResult = HornOutcome.Unresolved ∧
      ∃ f, oneFiller f = true :=
  ⟨empty_result_unresolved _, ⟨2, rfl⟩⟩

end Satori.Search
