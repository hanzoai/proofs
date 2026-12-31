/-
  Zen 8 / Satori — Finite 2-Simplex Horn Fillers & Sheaf-Like Collective Descent

  Formalizes Spec §6 (Horn-Filling Problem), §8 (Incompatible-Constraint Obstruction),
  and §16 (Collective Witness Assembly / Sheaf Gluing over Overlapping Covers).

  Cross-checked against Z3 5.5.0 SMT-LIB2 proofs:
  - satori/horns/fillers/finite_horn_filler_and_obstruction.smt2
  - satori/witnesses/transport/federated_descent_gluing.smt2
-/

import Mathlib.Data.Rat.Init
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Satori.WitnessEncoding

namespace Satori.HornDescent

open Satori.WitnessEncoding

/-! ## 1. Finite 2-Simplex Horn (Lambda^2_1 -> X) Fillers & Obstructions -/

/-- A witness-carrying 1-simplex morphism storing geometric displacement `delta`
    and off-shell residual transport `res`. -/
structure Edge where
  delta : Vec2
  res   : Vec2
  deriving DecidableEq

/-- Componentwise addition on `Vec2`. -/
def v2Add (a b : Vec2) : Vec2 := (a.1 + b.1, a.2 + b.2)

/-- Componentwise subtraction on `Vec2`. -/
def v2Sub (a b : Vec2) : Vec2 := (a.1 - b.1, a.2 - b.2)

/-- Edge compatibility between source and target semantic vectors. -/
def ValidEdge (src dst : Vec4) (f : Edge) : Prop :=
  v2Add (linearEnc src) f.delta = linearEnc dst ∧
  v2Add (linearWit src) f.res = linearWit dst

/-- 2-simplex filler predicate extending a `Lambda^2_1` horn `(f01, f12)` with
    missing face `f02` while enforcing cocycle composition and exact semantic
    reconstruction of target vertex `x2`. -/
def IsFiller (x0 x1 x2 : Vec4) (f01 f12 f02 : Edge) : Prop :=
  ValidEdge x0 x1 f01 ∧
  ValidEdge x1 x2 f12 ∧
  f02.delta = v2Add f01.delta f12.delta ∧
  f02.res = v2Add f01.res f12.res ∧
  linearDec (v2Add (linearEnc x0) f02.delta) (v2Add (linearWit x0) f02.res) = x2

/-- Canonical constructive 2-horn filler by cocycle composition. -/
def composeEdge (f01 f12 : Edge) : Edge :=
  { delta := v2Add f01.delta f12.delta
    res   := v2Add f01.res f12.res }

/-- **Theorem (Constructive 2-Horn Filler & Universal Semantic Fidelity):**
    Every valid `Lambda^2_1` horn admits the explicit filler `composeEdge f01 f12`,
    which exactly reconstructs the target vertex `x2`. -/
theorem constructive_horn_filler {x0 x1 x2 : Vec4} {f01 f12 : Edge}
    (h01 : ValidEdge x0 x1 f01) (h12 : ValidEdge x1 x2 f12) :
    IsFiller x0 x1 x2 f01 f12 (composeEdge f01 f12) := by
  refine ⟨h01, h12, rfl, rfl, ?_⟩
  rcases h01 with ⟨he01, hw01⟩
  rcases h12 with ⟨he12, hw12⟩
  have he : v2Add (linearEnc x0) (v2Add f01.delta f12.delta) = linearEnc x2 := by
    rw [← he12, ← he01]
    simp only [v2Add, Prod.mk.injEq]
    constructor <;> ring
  have hw : v2Add (linearWit x0) (v2Add f01.res f12.res) = linearWit x2 := by
    rw [← hw12, ← hw01]
    simp only [v2Add, Prod.mk.injEq]
    constructor <;> ring
  simp only [composeEdge, he, hw]
  exact witness_retraction x2

/-- **Theorem (Filler Uniqueness):** Any two coherent fillers of the same
    `Lambda^2_1` horn are identical. -/
theorem horn_filler_unique {x0 x1 x2 : Vec4} {f01 f12 f02a f02b : Edge}
    (ha : IsFiller x0 x1 x2 f01 f12 f02a)
    (hb : IsFiller x0 x1 x2 f01 f12 f02b) :
    f02a = f02b := by
  cases f02a
  cases f02b
  simp only [IsFiller] at ha hb
  congr
  · exact ha.2.2.1.trans hb.2.2.1.symm
  · exact ha.2.2.2.1.trans hb.2.2.2.1.symm

/-- **Theorem (Incompatible Semantic Constraint Obstruction):**
    When the geometric boundary forces `f02.delta.1 = 4` while a policy
    constraint requires `f02.delta.1 ≤ 2`, no coherent filler exists. -/
theorem incompatible_constraint_obstruction :
    let x0 : Vec4 := (1, 2, 3, 4)
    let x1 : Vec4 := (2, 1, 5, 2)
    let x2 : Vec4 := (4, 3, 6, 1)
    let f01 : Edge := ⟨v2Sub (linearEnc x1) (linearEnc x0), v2Sub (linearWit x1) (linearWit x0)⟩
    let f12 : Edge := ⟨v2Sub (linearEnc x2) (linearEnc x1), v2Sub (linearWit x2) (linearWit x1)⟩
    ¬ ∃ f02 : Edge, IsFiller x0 x1 x2 f01 f12 f02 ∧ f02.delta.1 ≤ 2 := by
  intro x0 x1 x2 f01 f12
  rintro ⟨f02, hFill, hBound⟩
  have hd : f02.delta.1 = 4 := by
    have hEq := congrArg Prod.fst hFill.2.2.1
    simp only [f01, f12, x0, x1, x2, linearEnc, v2Add, v2Sub] at hEq
    linarith
  linarith

/-! ## 2. Collective Witness Assembly: 3-Chart Sheaf Descent & Gluing (Spec §16) -/

/-- A witness-paired slot datum `(encoded, residual)`. -/
abbrev SlotPair := ℚ × ℚ

/-- Global 4-slot semantic witness state over `{0, 1, 2, 3}`. -/
structure Global4 where
  g0 : SlotPair
  g1 : SlotPair
  g2 : SlotPair
  g3 : SlotPair
  deriving DecidableEq

/-- Local section on chart `U1 = {0, 1}`. -/
structure SecU1 where
  u1_0 : SlotPair
  u1_1 : SlotPair
  deriving DecidableEq

/-- Local section on chart `U2 = {1, 2}`. -/
structure SecU2 where
  u2_1 : SlotPair
  u2_2 : SlotPair
  deriving DecidableEq

/-- Local section on chart `U3 = {2, 3, 0}`. -/
structure SecU3 where
  u3_2 : SlotPair
  u3_3 : SlotPair
  u3_0 : SlotPair
  deriving DecidableEq

def resU1 (g : Global4) : SecU1 := ⟨g.g0, g.g1⟩
def resU2 (g : Global4) : SecU2 := ⟨g.g1, g.g2⟩
def resU3 (g : Global4) : SecU3 := ⟨g.g2, g.g3, g.g0⟩

/-- Cech overlap cocycle compatibility across `U1 ∩ U2 = {1}`, `U2 ∩ U3 = {2}`,
    and `U3 ∩ U1 = {0}`. -/
def CocycleCompatible (s1 : SecU1) (s2 : SecU2) (s3 : SecU3) : Prop :=
  s1.u1_1 = s2.u2_1 ∧ s2.u2_2 = s3.u3_2 ∧ s3.u3_0 = s1.u1_0

/-- Canonical glued global witness from compatible local sections. -/
def canonicalGlue (s1 : SecU1) (s2 : SecU2) (s3 : SecU3) : Global4 :=
  ⟨s1.u1_0, s1.u1_1, s2.u2_2, s3.u3_3⟩

/-- **Theorem (Sheaf Locality / Uniqueness):** Two global witnesses with
    identical restrictions on the cover `{U1, U2, U3}` are equal. -/
theorem sheaf_locality {G1 G2 : Global4}
    (h1 : resU1 G1 = resU1 G2)
    (h2 : resU2 G1 = resU2 G2)
    (h3 : resU3 G1 = resU3 G2) : G1 = G2 := by
  cases G1
  cases G2
  simp only [resU1, resU2, resU3, SecU1.mk.injEq, SecU2.mk.injEq, SecU3.mk.injEq] at h1 h2 h3
  congr
  · exact h1.1
  · exact h1.2
  · exact h2.2
  · exact h3.2.1

/-- **Theorem (Sheaf Gluing under Cocycle Descent):** Compatible local witness
    sections glue uniquely to `canonicalGlue s1 s2 s3`. -/
theorem sheaf_gluing_existence {s1 : SecU1} {s2 : SecU2} {s3 : SecU3}
    (hC : CocycleCompatible s1 s2 s3) :
    resU1 (canonicalGlue s1 s2 s3) = s1 ∧
    resU2 (canonicalGlue s1 s2 s3) = s2 ∧
    resU3 (canonicalGlue s1 s2 s3) = s3 := by
  rcases hC with ⟨h12, h23, h31⟩
  cases s1
  cases s2
  cases s3
  simp only [resU1, resU2, resU3, canonicalGlue, SecU1.mk.injEq, SecU2.mk.injEq,
             SecU3.mk.injEq, true_and, and_true] at *
  exact ⟨h12, h23, h31.symm⟩

/-- **Theorem (Descent Overlap Obstruction):** If two agents agree on the
    projected coordinate on `U1 ∩ U2` (`5`) but disagree on the off-shell
    residual witness (`+1` vs `-1`), no global section can glue their charts. -/
theorem descent_overlap_obstruction :
    let s1 : SecU1 := ⟨(3, -1), (5, 1)⟩
    let s2 : SecU2 := ⟨(5, -1), (7, 2)⟩
    let s3 : SecU3 := ⟨(7, 2), (9, -3), (3, -1)⟩
    ¬ ∃ G : Global4, resU1 G = s1 ∧ resU2 G = s2 ∧ resU3 G = s3 := by
  intro s1 s2 s3
  rintro ⟨G, h1, h2, _⟩
  have hg1_a : G.g1 = (5, 1) := congrArg SecU1.u1_1 h1
  have hg1_b : G.g1 = (5, -1) := congrArg SecU2.u2_1 h2
  have hEq : ((5 : ℚ), (1 : ℚ)) = (5, -1) := hg1_a.symm.trans hg1_b
  have h1m1 : (1 : ℚ) = -1 := congrArg Prod.snd hEq
  norm_num at h1m1

end Satori.HornDescent
