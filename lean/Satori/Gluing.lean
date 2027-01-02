/-
  Satori — Gluing of local sections over a finite cover

  Pure Lean 4.14.0 (zero external dependencies).

  Part A: local data given by a chart and a section, glued into one global
  function. Pairwise agreement on overlaps is necessary, and it is sufficient
  when there is at least one function `X → V`.
  Part B: for two particular decoders on `Int`, the construction that records
  the chart in a tag decodes every integer, but no single function of the
  untagged representation recovers `x` on both charts, because one
  representation arises from two different points.
  Part C: the sign-valued transition data on the two-arc cover, classified up
  to per-chart sign changes.
-/

import Satori.HornDescent
import Satori.CertifiedEvolution
import Satori.CategoryTopology

namespace Satori.Gluing

open Satori.HornDescent
open Satori.CertifiedEvolution
open Satori.CategoryTopology

universe u v

/-! ## Part A. Local sections over a finite cover -/

/-- Every point lies in the chart of some member of the family. -/
def Cover {X : Type u} {V : Type v} (F : List ((X → Bool) × (X → V))) : Prop :=
  ∀ x, ∃ p, p ∈ F ∧ p.1 x = true

/-- Any two members of the family agree at every point lying in both charts. -/
def Compatible {X : Type u} {V : Type v} (F : List ((X → Bool) × (X → V))) : Prop :=
  ∀ p q, p ∈ F → q ∈ F → ∀ x, p.1 x = true → q.1 x = true → p.2 x = q.2 x

/-- The function `g` restricts on every chart to the section of that chart. -/
def Glues {X : Type u} {V : Type v} (F : List ((X → Bool) × (X → V)))
    (g : X → V) : Prop :=
  ∀ p, p ∈ F → ∀ x, p.1 x = true → g x = p.2 x

/-- The value at `x` of the section of the first chart containing `x`, and the
    default `d x` if no chart contains `x`. -/
def glue {X : Type u} {V : Type v} :
    List ((X → Bool) × (X → V)) → (X → V) → X → V
  | [], d, x => d x
  | p :: F, d, x => if p.1 x = true then p.2 x else glue F d x

/-- At a covered point, `glue` takes the value of some member whose chart
    contains the point. -/
private theorem glue_mem {X : Type u} {V : Type v} (d : X → V) (x : X) :
    ∀ F : List ((X → Bool) × (X → V)),
      (∃ p, p ∈ F ∧ p.1 x = true) →
      ∃ q, q ∈ F ∧ q.1 x = true ∧ glue F d x = q.2 x
  | [], h => by
      rcases h with ⟨p, hp, _⟩
      cases hp
  | a :: F, h => by
      by_cases ha : a.1 x = true
      · exact ⟨a, List.mem_cons_self a F, ha, if_pos ha⟩
      · have hF : ∃ p, p ∈ F ∧ p.1 x = true := by
          rcases h with ⟨p, hp, hx⟩
          cases List.mem_cons.mp hp with
          | inl e => exact absurd (e ▸ hx) ha
          | inr m => exact ⟨p, m, hx⟩
        rcases glue_mem d x F hF with ⟨q, hq, hqx, hv⟩
        exact ⟨q, List.mem_cons_of_mem a hq, hqx, (if_neg ha).trans hv⟩

/-- If the family is compatible, then for every default `d` the function
    `glue F d` restricts on every chart to the section of that chart. -/
theorem glue_glues {X : Type u} {V : Type v}
    {F : List ((X → Bool) × (X → V))} (d : X → V) (hC : Compatible F) :
    Glues F (glue F d) := by
  intro p hp x hx
  rcases glue_mem d x F ⟨p, hp, hx⟩ with ⟨q, hq, hqx, hv⟩
  exact hv.trans (hC q p hq hp x hqx hx)

/-- If the charts cover `X`, any two gluings of the family agree at every
    point. -/
theorem glue_unique {X : Type u} {V : Type v}
    {F : List ((X → Bool) × (X → V))} {g g' : X → V}
    (hCov : Cover F) (hg : Glues F g) (hg' : Glues F g') :
    ∀ x, g x = g' x := by
  intro x
  rcases hCov x with ⟨p, hp, hx⟩
  exact (hg p hp x hx).trans (hg' p hp x hx).symm

/-- A family that has a gluing is compatible. -/
theorem compatible_of_glues {X : Type u} {V : Type v}
    {F : List ((X → Bool) × (X → V))} {g : X → V} (hg : Glues F g) :
    Compatible F := by
  intro p q hp hq x hpx hqx
  exact (hg p hp x hpx).symm.trans (hg q hq x hqx)

/-- A gluing exists if and only if the family is compatible and there is at
    least one function `X → V`. The second condition cannot be dropped: see
    `empty_family_without_gluing`. -/
theorem glues_iff_compatible {X : Type u} {V : Type v}
    (F : List ((X → Bool) × (X → V))) :
    (∃ g, Glues F g) ↔ Compatible F ∧ Nonempty (X → V) := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨compatible_of_glues hg, ⟨g⟩⟩
  · rintro ⟨hC, ⟨d⟩⟩
    exact ⟨glue F d, glue_glues d hC⟩

/-- Given a default function `X → V`, a gluing exists if and only if the
    family is compatible. -/
theorem glues_iff_compatible_of_default {X : Type u} {V : Type v}
    (F : List ((X → Bool) × (X → V))) (d : X → V) :
    (∃ g, Glues F g) ↔ Compatible F :=
  ⟨fun ⟨_, hg⟩ => compatible_of_glues hg, fun hC => ⟨glue F d, glue_glues d hC⟩⟩

/-- For a family with at least one member, a gluing exists if and only if the
    family is compatible. -/
theorem glues_iff_compatible_of_ne_nil {X : Type u} {V : Type v}
    {F : List ((X → Bool) × (X → V))} (hF : F ≠ []) :
    (∃ g, Glues F g) ↔ Compatible F := by
  cases F with
  | nil => exact absurd rfl hF
  | cons p F => exact glues_iff_compatible_of_default (p :: F) p.2

/-- Over a one-point space with no values, the empty family is compatible but
    has no gluing. -/
theorem empty_family_without_gluing :
    Compatible ([] : List ((Unit → Bool) × (Unit → Empty))) ∧
    ¬ ∃ g, Glues ([] : List ((Unit → Bool) × (Unit → Empty))) g := by
  constructor
  · intro p _ hp
    cases hp
  · rintro ⟨g, _⟩
    exact (g ()).elim

/-- If two members take different values at a point lying in both charts, no
    gluing exists. -/
theorem overlap_obstruction {X : Type u} {V : Type v}
    {F : List ((X → Bool) × (X → V))} {p q : (X → Bool) × (X → V)} {x : X}
    (hp : p ∈ F) (hq : q ∈ F) (hpx : p.1 x = true) (hqx : q.1 x = true)
    (hne : p.2 x ≠ q.2 x) :
    ¬ ∃ g, Glues F g := by
  rintro ⟨g, hg⟩
  exact hne (compatible_of_glues hg p q hp hq x hpx hqx)

/-! ### The three-chart cover of four points -/

/-- Chart `{0, 1}` of `Fin 4`. -/
def chart1 (x : Fin 4) : Bool := decide (x = 0 ∨ x = 1)

/-- Chart `{1, 2}` of `Fin 4`. -/
def chart2 (x : Fin 4) : Bool := decide (x = 1 ∨ x = 2)

/-- Chart `{2, 3, 0}` of `Fin 4`. -/
def chart3 (x : Fin 4) : Bool := decide (x = 2 ∨ x = 3 ∨ x = 0)

/-- A local section on `{0, 1}` as a function on `Fin 4`. -/
def section1 (s : SecU1) (x : Fin 4) : SlotPair :=
  if x = 0 then s.u1_0 else s.u1_1

/-- A local section on `{1, 2}` as a function on `Fin 4`. -/
def section2 (s : SecU2) (x : Fin 4) : SlotPair :=
  if x = 1 then s.u2_1 else s.u2_2

/-- A local section on `{2, 3, 0}` as a function on `Fin 4`. -/
def section3 (s : SecU3) (x : Fin 4) : SlotPair :=
  if x = 2 then s.u3_2 else if x = 3 then s.u3_3 else s.u3_0

/-- The family of the three charts with their sections. -/
def threeCharts (s1 : SecU1) (s2 : SecU2) (s3 : SecU3) :
    List ((Fin 4 → Bool) × (Fin 4 → SlotPair)) :=
  [(chart1, section1 s1), (chart2, section2 s2), (chart3, section3 s3)]

/-- The four values of a function on `Fin 4` as a `Global4` record. -/
def toGlobal (g : Fin 4 → SlotPair) : Global4 := ⟨g 0, g 1, g 2, g 3⟩

private theorem fin4_cases : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  decide

/-- For any choice of the three sections, the charts of the three-chart family
    cover `Fin 4`. -/
theorem three_charts_cover (s1 : SecU1) (s2 : SecU2) (s3 : SecU3) :
    Cover (threeCharts s1 s2 s3) := by
  intro x
  rcases fin4_cases x with h | h | h | h <;> subst h
  · exact ⟨(chart1, section1 s1), List.Mem.head _, rfl⟩
  · exact ⟨(chart1, section1 s1), List.Mem.head _, rfl⟩
  · exact ⟨(chart2, section2 s2), List.Mem.tail _ (List.Mem.head _), rfl⟩
  · exact ⟨(chart3, section3 s3),
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), rfl⟩

/-- For any sections `s1`, `s2`, `s3` and any `g`, the function `g` glues the
    three-chart family exactly when its `Global4` record has restrictions `s1`,
    `s2`, `s3` in the sense of `HornDescent`. -/
theorem three_charts_glues_iff_restrictions
    (s1 : SecU1) (s2 : SecU2) (s3 : SecU3) (g : Fin 4 → SlotPair) :
    Glues (threeCharts s1 s2 s3) g ↔
      resU1 (toGlobal g) = s1 ∧ resU2 (toGlobal g) = s2 ∧
      resU3 (toGlobal g) = s3 := by
  constructor
  · intro h
    have h1 := h (chart1, section1 s1) (List.Mem.head _)
    have h2 := h (chart2, section2 s2) (List.Mem.tail _ (List.Mem.head _))
    have h3 := h (chart3, section3 s3)
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have a0 : g 0 = s1.u1_0 := h1 0 rfl
    have a1 : g 1 = s1.u1_1 := h1 1 rfl
    have b1 : g 1 = s2.u2_1 := h2 1 rfl
    have b2 : g 2 = s2.u2_2 := h2 2 rfl
    have c2 : g 2 = s3.u3_2 := h3 2 rfl
    have c3 : g 3 = s3.u3_3 := h3 3 rfl
    have c0 : g 0 = s3.u3_0 := h3 0 rfl
    cases s1
    cases s2
    cases s3
    simp only [resU1, resU2, resU3, toGlobal, SecU1.mk.injEq, SecU2.mk.injEq,
      SecU3.mk.injEq]
    exact ⟨⟨a0, a1⟩, ⟨b1, b2⟩, ⟨c2, c3, c0⟩⟩
  · rintro ⟨h1, h2, h3⟩ p hp x hx
    subst h1
    subst h2
    subst h3
    cases hp with
    | head =>
      rcases fin4_cases x with h | h | h | h <;> subst h <;>
        first | rfl | exact Bool.noConfusion hx
    | tail _ hp =>
      cases hp with
      | head =>
        rcases fin4_cases x with h | h | h | h <;> subst h <;>
          first | rfl | exact Bool.noConfusion hx
      | tail _ hp =>
        cases hp with
        | head =>
          rcases fin4_cases x with h | h | h | h <;> subst h <;>
            first | rfl | exact Bool.noConfusion hx
        | tail _ hp => cases hp

/-- For any sections `s1`, `s2`, `s3`, the three-chart family is compatible if
    and only if `CocycleCompatible s1 s2 s3` from `HornDescent` holds. -/
theorem three_charts_compatible_iff (s1 : SecU1) (s2 : SecU2) (s3 : SecU3) :
    Compatible (threeCharts s1 s2 s3) ↔ CocycleCompatible s1 s2 s3 := by
  constructor
  · intro hC
    rcases (glues_iff_compatible_of_default _ (section1 s1)).mpr hC with ⟨g, hg⟩
    rcases (three_charts_glues_iff_restrictions s1 s2 s3 g).mp hg with
      ⟨h1, h2, h3⟩
    subst h1
    subst h2
    subst h3
    exact ⟨rfl, rfl, rfl⟩
  · intro hC
    rcases sheaf_gluing_existence hC with ⟨h1, h2, h3⟩
    let G := canonicalGlue s1 s2 s3
    let g : Fin 4 → SlotPair := fun x =>
      if x = 0 then G.g0 else if x = 1 then G.g1 else
      if x = 2 then G.g2 else G.g3
    have hg : Glues (threeCharts s1 s2 s3) g :=
      (three_charts_glues_iff_restrictions s1 s2 s3 g).mpr ⟨h1, h2, h3⟩
    exact compatible_of_glues hg

/-- Take the section values of `HornDescent.descent_overlap_obstruction`:
    `((3,-1), (5,1))`, `((5,-1), (7,2))` and `((7,2), (9,-3), (3,-1))`. The
    first two disagree at the point `1`, so this three-chart family has no
    gluing. -/
theorem three_charts_obstruction :
    ¬ ∃ g, Glues
      (threeCharts ⟨(3, -1), (5, 1)⟩ ⟨(5, -1), (7, 2)⟩
        ⟨(7, 2), (9, -3), (3, -1)⟩) g :=
  overlap_obstruction
    (p := (chart1, section1 ⟨(3, -1), (5, 1)⟩))
    (q := (chart2, section2 ⟨(5, -1), (7, 2)⟩))
    (x := (1 : Fin 4))
    (List.Mem.head _) (List.Mem.tail _ (List.Mem.head _)) rfl rfl (by decide)

/-- For the particular sections `((3,-1), (5,1))`, `((5,1), (7,2))` and
    `((7,2), (9,-3), (3,-1))`, the three-chart family has a gluing, and any two
    of its gluings agree at every point. -/
theorem three_charts_compatible_instance :
    let F := threeCharts ⟨(3, -1), (5, 1)⟩ ⟨(5, 1), (7, 2)⟩
      ⟨(7, 2), (9, -3), (3, -1)⟩
    (∃ g, Glues F g) ∧
    (∀ g g', Glues F g → Glues F g' → ∀ x, g x = g' x) := by
  intro F
  have hC : Compatible F :=
    (three_charts_compatible_iff _ _ _).mpr ⟨rfl, rfl, rfl⟩
  exact ⟨⟨_, glue_glues (fun _ => (0, 0)) hC⟩,
    fun _ _ hg hg' => glue_unique (three_charts_cover _ _ _) hg hg'⟩

/-! ## Part B. Tagged selection is not gluing -/

/-- The optics `concreteOpticNeg` (`x ↦ x + 5`) on `x ≤ 0` and
    `concreteOpticNonNeg` (`x ↦ x - 9`) on `0 ≤ x` are each adequate on their
    chart, and the construction that records the chart in a Boolean tag decodes
    every integer correctly. -/
theorem tagged_selection_adequate :
    (∀ x : Int, x ≤ 0 →
      concreteOpticNeg.readout (concreteOpticNeg.project x) = x) ∧
    (∀ x : Int, 0 ≤ x →
      concreteOpticNonNeg.readout (concreteOpticNonNeg.project x) = x) ∧
    (∀ x : Int,
      (glueLocalOptics (fun y => decide (y ≤ 0))
          concreteOpticNeg concreteOpticNonNeg).readout
        ((glueLocalOptics (fun y => decide (y ≤ 0))
          concreteOpticNeg concreteOpticNonNeg).project x) = x) := by
  have h1 : ∀ x : Int, x ≤ 0 →
      concreteOpticNeg.readout (concreteOpticNeg.project x) = x := by
    intro x _
    show x + 5 - 5 = x
    omega
  have h2 : ∀ x : Int, 0 ≤ x →
      concreteOpticNonNeg.readout (concreteOpticNonNeg.project x) = x := by
    intro x _
    show x - 9 + 9 = x
    omega
  refine ⟨h1, h2, ?_⟩
  exact glued_local_optics_preserve_adequacy
    (fun x : Int => x ≤ 0) (fun x : Int => 0 ≤ x)
    (fun y => decide (y ≤ 0)) concreteOpticNeg concreteOpticNonNeg
    (fun _ h => of_decide_eq_true h)
    (fun x h => by
      have hn : ¬ x ≤ 0 := of_decide_eq_false h
      omega)
    ⟨h1⟩ ⟨h2⟩

/-- For the same two optics there is no single function `r : Int → Int`,
    receiving only the representation, that recovers `x` on both charts: the
    representation `5` comes from `x = 0` on the first chart and from `x = 14`
    on the second. -/
theorem no_untagged_decoder :
    ¬ ∃ r : Int → Int,
      (∀ x : Int, x ≤ 0 → r (concreteOpticNeg.project x) = x) ∧
      (∀ x : Int, 0 ≤ x → r (concreteOpticNonNeg.project x) = x) := by
  rintro ⟨r, h1, h2⟩
  have a : r 5 = 0 := h1 0 (by omega)
  have b : r 5 = 14 := h2 14 (by omega)
  omega

/-! ## Part C. Sign cocycles on the two-arc cover -/

/-- Both values of the cocycle are `1` or `-1`. Below, a sign cocycle means a
    cocycle with this property. -/
def IsUnitCocycle (tau : OverlapCocycle) : Prop :=
  IsUnitZ2 tau.tauP0 ∧ IsUnitZ2 tau.tauP1

/-- `tau'` is obtained from `tau` by multiplying both values by `hP * hM`,
    where `hP` and `hM` are signs, one for each chart. -/
def GaugeEquivalent (tau tau' : OverlapCocycle) : Prop :=
  ∃ hP hM : Int, IsUnitZ2 hP ∧ IsUnitZ2 hM ∧
    tau'.tauP0 = tau.tauP0 * (hP * hM) ∧
    tau'.tauP1 = tau.tauP1 * (hP * hM)

/-- Let both values of `tau` be `1` or `-1`. There are signs `hPlus`, `hMinus`
    with both values of `tau` equal to `hPlus * hMinus` if and only if the two
    values are equal. -/
theorem coboundary_iff (tau : OverlapCocycle)
    (h0 : IsUnitZ2 tau.tauP0) (_h1 : IsUnitZ2 tau.tauP1) :
    (∃ hPlus hMinus : Int, IsUnitZ2 hPlus ∧ IsUnitZ2 hMinus ∧
      tau.tauP0 = hPlus * hMinus ∧ tau.tauP1 = hPlus * hMinus) ↔
    tau.tauP0 = tau.tauP1 := by
  constructor
  · rintro ⟨_, _, _, _, a, b⟩
    exact a.trans b.symm
  · intro h
    exact ⟨tau.tauP0, 1, h0, Or.inl rfl, (Int.mul_one _).symm,
      h.symm.trans (Int.mul_one _).symm⟩

/-- Let both values of `tau` be `1` or `-1`. A global section in the sense of
    `IsGlobalSection` (on each of the two charts a constant section with value
    `1` or `-1`, the first equal to `tau` times the second at both overlap
    points) exists if and only if the two values of `tau` are equal. -/
theorem global_section_iff (tau : OverlapCocycle)
    (h0 : IsUnitZ2 tau.tauP0) (_h1 : IsUnitZ2 tau.tauP1) :
    (∃ sPlus sMinus, IsGlobalSection tau sPlus sMinus) ↔
    tau.tauP0 = tau.tauP1 := by
  constructor
  · rintro ⟨sP, sM, ⟨_, p0, p1⟩, ⟨hM, m0, m1⟩, g0, g1⟩
    rw [p0, m0] at g0
    rw [p1, m1] at g1
    have h := g0.symm.trans g1
    rcases hM with e | e <;> rw [e] at h <;> omega
  · intro h
    refine ⟨⟨tau.tauP0, tau.tauP0, tau.tauP0⟩, ⟨1, 1, 1⟩,
      ⟨h0, rfl, rfl⟩, ⟨Or.inl rfl, rfl, rfl⟩, ?_, ?_⟩
    · exact (Int.mul_one _).symm
    · exact h.trans (Int.mul_one _).symm

/-- Every cocycle is gauge equivalent to itself. -/
private theorem gauge_refl (tau : OverlapCocycle) : GaugeEquivalent tau tau :=
  ⟨1, 1, Or.inl rfl, Or.inl rfl, by omega, by omega⟩

/-- Gauge equivalence is symmetric. -/
private theorem gauge_symm {tau tau' : OverlapCocycle}
    (h : GaugeEquivalent tau tau') : GaugeEquivalent tau' tau := by
  rcases h with ⟨hP, hM, uP, uM, a, b⟩
  refine ⟨hP, hM, uP, uM, ?_, ?_⟩ <;>
    rcases uP with e | e <;> rcases uM with f | f <;> subst e <;> subst f <;>
    omega

/-- Gauge equivalence is transitive. -/
private theorem gauge_trans {tau tau' tau'' : OverlapCocycle}
    (h : GaugeEquivalent tau tau') (h' : GaugeEquivalent tau' tau'') :
    GaugeEquivalent tau tau'' := by
  rcases h with ⟨hP, hM, uP, uM, a, b⟩
  rcases h' with ⟨kP, kM, vP, vM, c, d⟩
  have hmul : ∀ x y : Int, IsUnitZ2 x → IsUnitZ2 y → IsUnitZ2 (x * y) := by
    intro x y hx hy
    rcases hx with e | e <;> rcases hy with f | f <;> subst e <;> subst f
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hswap : (hP * kP) * (hM * kM) = (hP * hM) * (kP * kM) := by
    rw [Int.mul_assoc, ← Int.mul_assoc kP, Int.mul_comm kP hM,
      Int.mul_assoc hM, ← Int.mul_assoc hP]
  refine ⟨hP * kP, hM * kM, hmul _ _ uP vP, hmul _ _ uM vM, ?_, ?_⟩
  · rw [c, a, hswap, Int.mul_assoc]
  · rw [d, b, hswap, Int.mul_assoc]

/-- Gauge equivalence is an equivalence relation on all cocycles with integer
    values: it is reflexive, symmetric and transitive. -/
theorem gauge_equivalence : Equivalence GaugeEquivalent :=
  ⟨gauge_refl, gauge_symm, gauge_trans⟩

/-- Two sign cocycles are gauge equivalent if and only if they have the same
    product of values. -/
theorem gauge_equivalent_iff_monodromy {tau tau' : OverlapCocycle}
    (h : IsUnitCocycle tau) (h' : IsUnitCocycle tau') :
    GaugeEquivalent tau tau' ↔
      tau.tauP0 * tau.tauP1 = tau'.tauP0 * tau'.tauP1 := by
  rcases tau with ⟨a, b⟩
  rcases tau' with ⟨c, d⟩
  rcases h with ⟨ha, hb⟩
  rcases h' with ⟨hc, hd⟩
  dsimp only [GaugeEquivalent] at *
  constructor
  · rintro ⟨hP, hM, uP, uM, x, y⟩
    subst x
    subst y
    rcases uP with e | e <;> rcases uM with f | f <;> subst e <;> subst f <;>
      rcases ha with i | i <;> rcases hb with j | j <;> subst i <;> subst j <;>
      rfl
  · intro hm
    have key : c = a * (c * a) ∧ d = b * (c * a) := by
      rcases ha with i | i <;> rcases hb with j | j <;>
        rcases hc with k | k <;> rcases hd with l | l <;>
        subst i <;> subst j <;> subst k <;> subst l <;> revert hm <;> decide
    have hu : IsUnitZ2 a := ha
    exact ⟨c, a, hc, hu, key.1, key.2⟩

/-- Every sign cocycle is gauge equivalent to `(1, 1)` or to `(1, -1)`, and not
    to both. -/
theorem two_classes (tau : OverlapCocycle) (h : IsUnitCocycle tau) :
    (GaugeEquivalent tau trivialCocycle ∨
      GaugeEquivalent tau hopfTwistCocycle) ∧
    ¬ (GaugeEquivalent tau trivialCocycle ∧
      GaugeEquivalent tau hopfTwistCocycle) := by
  have ht : IsUnitCocycle trivialCocycle := ⟨Or.inl rfl, Or.inl rfl⟩
  have hw : IsUnitCocycle hopfTwistCocycle := ⟨Or.inl rfl, Or.inr rfl⟩
  rw [gauge_equivalent_iff_monodromy h ht,
    gauge_equivalent_iff_monodromy h hw]
  have e1 : trivialCocycle.tauP0 * trivialCocycle.tauP1 = 1 := rfl
  have e2 : hopfTwistCocycle.tauP0 * hopfTwistCocycle.tauP1 = -1 := rfl
  rw [e1, e2]
  have hm : tau.tauP0 * tau.tauP1 = 1 ∨ tau.tauP0 * tau.tauP1 = -1 := by
    rcases h with ⟨h0 | h0, h1 | h1⟩ <;> rw [h0, h1] <;> decide
  refine ⟨hm, ?_⟩
  rintro ⟨a, b⟩
  exact absurd (a.symm.trans b) (by decide)

/-- The cocycles `(1, 1)` and `(1, -1)` are not gauge equivalent. -/
theorem representatives_inequivalent :
    ¬ GaugeEquivalent trivialCocycle hopfTwistCocycle := by
  intro hE
  have ht : IsUnitCocycle trivialCocycle := ⟨Or.inl rfl, Or.inl rfl⟩
  have hw : IsUnitCocycle hopfTwistCocycle := ⟨Or.inl rfl, Or.inr rfl⟩
  exact absurd ((gauge_equivalent_iff_monodromy ht hw).mp hE) (by decide)

/-- A sign cocycle has no global section if and only if the product of its two
    values is `-1`. -/
theorem no_global_section_iff_monodromy (tau : OverlapCocycle)
    (h : IsUnitCocycle tau) :
    (¬ ∃ sPlus sMinus, IsGlobalSection tau sPlus sMinus) ↔
    tau.tauP0 * tau.tauP1 = -1 := by
  rw [global_section_iff tau h.1 h.2]
  rcases h with ⟨h0 | h0, h1 | h1⟩ <;> rw [h0, h1] <;> decide

end Satori.Gluing
