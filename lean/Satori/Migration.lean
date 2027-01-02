/-
  Certified migrations between representation substrates

  A substrate codec encodes values of a type `L` into a representation type and
  decodes them back exactly. A certified migration is a map between two
  representation types that leaves the decoded value of every state unchanged.
  This module proves:

  * certified migrations satisfy the identity and associativity laws of a
    category;
  * along a sequence of representation types indexed by the natural numbers,
    with decoder-preserving one-step maps, every composite of steps preserves
    decoding;
  * the residual-dropping downgrade of `Satori.NetworkEvolution` admits no
    decoder, and any map applied to encodings that admits a decoder is
    injective on those encodings;
  * a certified migration may fail to be injective on states, but two states it
    identifies always have the same decoded value.

  Lean 4 core only.
-/

import Satori.NetworkEvolution

namespace Satori.Migration

open Satori.WitnessEncoding
open Satori.NetworkEvolution

universe u v w z t

/-! ## 1. Category laws -/

/-- For codecs `c1`, `c2` over the same type `L` and every certified migration
    `η` from `c1` to `c2`, composing `η` followed by the identity migration of
    `c2` equals `η`. -/
theorem comp_left_identity {L : Type u} {G1 : Type v} {G2 : Type w}
    {c1 : SubstrateCodec L G1} {c2 : SubstrateCodec L G2}
    (η : CertifiedMigration c1 c2) :
    (CertifiedMigration.id c2).comp η = η :=
  rfl

/-- For codecs `c1`, `c2` over the same type `L` and every certified migration
    `η` from `c1` to `c2`, composing the identity migration of `c1` followed by
    `η` equals `η`. -/
theorem comp_right_identity {L : Type u} {G1 : Type v} {G2 : Type w}
    {c1 : SubstrateCodec L G1} {c2 : SubstrateCodec L G2}
    (η : CertifiedMigration c1 c2) :
    η.comp (CertifiedMigration.id c1) = η :=
  rfl

/-- Composition of certified migrations is associative: for codecs `c1`, `c2`,
    `c3`, `c4` over the same type `L` and certified migrations
    `η12 : c1 → c2`, `η23 : c2 → c3`, `η34 : c3 → c4`, the two bracketings of
    the composite are equal. -/
theorem comp_associative {L : Type u} {G1 : Type v} {G2 : Type w} {G3 : Type z}
    {G4 : Type t}
    {c1 : SubstrateCodec L G1} {c2 : SubstrateCodec L G2}
    {c3 : SubstrateCodec L G3} {c4 : SubstrateCodec L G4}
    (η34 : CertifiedMigration c3 c4) (η23 : CertifiedMigration c2 c3)
    (η12 : CertifiedMigration c1 c2) :
    (η34.comp η23).comp η12 = η34.comp (η23.comp η12) :=
  rfl

/-! ## 2. Chains of representation types indexed by the natural numbers -/

/-- The composite of the first `n` one-step maps `eta 0, ..., eta (n - 1)`,
    sending a state of level `0` to a state of level `n`. -/
def up {G : Nat → Type v} (eta : (k : Nat) → G k → G (k + 1)) :
    (n : Nat) → G 0 → G n
  | 0, g => g
  | n + 1, g => eta n (up eta n g)

/-- The composite of the `j` one-step maps `eta m, ..., eta (m + j - 1)`,
    sending a state of level `m` to a state of level `m + j`. -/
def upFrom {G : Nat → Type v} (eta : (k : Nat) → G k → G (k + 1)) (m : Nat) :
    (j : Nat) → G m → G (m + j)
  | 0, g => g
  | j + 1, g => eta (m + j) (upFrom eta m j g)

/-- Suppose every level `k` has a decoder `D k : G k → L` and every one-step map
    `eta k` satisfies `D (k + 1) (eta k g) = D k g`. Then for all levels `m`,
    all `j` and every state `g` of level `m`, the composite from level `m` to
    level `m + j` preserves decoding: `D (m + j) (upFrom eta m j g) = D m g`. -/
theorem chain_decode_upFrom {L : Type u} {G : Nat → Type v}
    (D : (k : Nat) → G k → L) (eta : (k : Nat) → G k → G (k + 1))
    (coherent : ∀ (k : Nat) (g : G k), D (k + 1) (eta k g) = D k g)
    (m j : Nat) (g : G m) :
    D (m + j) (upFrom eta m j g) = D m g := by
  induction j with
  | zero => rfl
  | succ j ih => exact (coherent (m + j) (upFrom eta m j g)).trans ih

/-- Under the same one-step hypothesis `D (k + 1) (eta k g) = D k g`, for every
    level `n` and every state `g` of level `0`, `D n (up eta n g) = D 0 g`. -/
theorem chain_decode_up {L : Type u} {G : Nat → Type v}
    (D : (k : Nat) → G k → L) (eta : (k : Nat) → G k → G (k + 1))
    (coherent : ∀ (k : Nat) (g : G k), D (k + 1) (eta k g) = D k g)
    (n : Nat) (g : G 0) :
    D n (up eta n g) = D 0 g := by
  induction n with
  | zero => rfl
  | succ n ih => exact (coherent n (up eta n g)).trans ih

/-- Suppose in addition that `E : L → G 0` satisfies `D 0 (E x) = x` for all
    `x`. Then every value encoded at level `0` and carried to any level `n`
    decodes to itself: `D n (up eta n (E x)) = x`. -/
theorem chain_upgrade_preserves_meaning {L : Type u} {G : Nat → Type v}
    (D : (k : Nat) → G k → L) (eta : (k : Nat) → G k → G (k + 1))
    (coherent : ∀ (k : Nat) (g : G k), D (k + 1) (eta k g) = D k g)
    (E : L → G 0) (retraction : ∀ x : L, D 0 (E x) = x)
    (n : Nat) (x : L) :
    D n (up eta n (E x)) = x :=
  (chain_decode_up D eta coherent n (E x)).trans (retraction x)

/-- Carrying a level-`0` state to level `m` and then `j` further levels is the
    same as carrying it directly to level `m + j`. No hypothesis on the one-step
    maps is needed. -/
theorem upFrom_up {G : Nat → Type v} (eta : (k : Nat) → G k → G (k + 1))
    (m j : Nat) (g : G 0) :
    upFrom eta m j (up eta m g) = up eta (m + j) g := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (eta (m + j)) ih

/-- Under the one-step hypothesis, the states obtained from one level-`0` state
    `g` at any two levels `m` and `n` decode to the same value. -/
theorem chain_levels_agree {L : Type u} {G : Nat → Type v}
    (D : (k : Nat) → G k → L) (eta : (k : Nat) → G k → G (k + 1))
    (coherent : ∀ (k : Nat) (g : G k), D (k + 1) (eta k g) = D k g)
    (m n : Nat) (g : G 0) :
    D m (up eta m g) = D n (up eta n g) :=
  (chain_decode_up D eta coherent m g).trans
    (chain_decode_up D eta coherent n g).symm

/-- The substrate codec of level `k` of a chain: encode with `E` and carry the
    result to level `k`; decode with `D k`. -/
def levelCodec {L : Type u} {G : Nat → Type v}
    (D : (k : Nat) → G k → L) (eta : (k : Nat) → G k → G (k + 1))
    (coherent : ∀ (k : Nat) (g : G k), D (k + 1) (eta k g) = D k g)
    (E : L → G 0) (retraction : ∀ x : L, D 0 (E x) = x)
    (k : Nat) : SubstrateCodec L (G k) where
  encode     := fun x => up eta k (E x)
  decode     := D k
  retraction := chain_upgrade_preserves_meaning D eta coherent E retraction k

/-- The composite from level `m` to level `m + j`, as a certified migration
    between the codecs of those two levels. Its underlying map is
    `upFrom eta m j`. -/
def chainMigration {L : Type u} {G : Nat → Type v}
    (D : (k : Nat) → G k → L) (eta : (k : Nat) → G k → G (k + 1))
    (coherent : ∀ (k : Nat) (g : G k), D (k + 1) (eta k g) = D k g)
    (E : L → G 0) (retraction : ∀ x : L, D 0 (E x) = x)
    (m j : Nat) :
    CertifiedMigration (levelCodec D eta coherent E retraction m)
      (levelCodec D eta coherent E retraction (m + j)) where
  migrate  := upFrom eta m j
  coherent := chain_decode_upFrom D eta coherent m j

/-- Interoperability between any two versions `m` and `m + j` of a chain: a value
    `x` encoded at level `m` and migrated to level `m + j` is exactly the
    level-`(m + j)` encoding of `x`, and it decodes there to `x`. -/
theorem chain_interoperability {L : Type u} {G : Nat → Type v}
    (D : (k : Nat) → G k → L) (eta : (k : Nat) → G k → G (k + 1))
    (coherent : ∀ (k : Nat) (g : G k), D (k + 1) (eta k g) = D k g)
    (E : L → G 0) (retraction : ∀ x : L, D 0 (E x) = x)
    (m j : Nat) (x : L) :
    upFrom eta m j (up eta m (E x)) = up eta (m + j) (E x) ∧
    D (m + j) (upFrom eta m j (up eta m (E x))) = x :=
  ⟨upFrom_up eta m j (E x),
   (chain_decode_upFrom D eta coherent m j (up eta m (E x))).trans
     (chain_upgrade_preserves_meaning D eta coherent E retraction m x)⟩

/-! ## 3. Lossy maps applied to encodings -/

/-- Let `c` be a codec of `L` into `G` and `d : G → G'` any map. If some
    `Dx : G' → L` satisfies `Dx (d (c.encode x)) = x` for all `x`, then any two
    values `x`, `y` with `d (c.encode x) = d (c.encode y)` are equal. -/
theorem decoder_requires_injective {L : Type u} {G : Type v} {G' : Type w}
    (c : SubstrateCodec L G) (d : G → G')
    (h : ∃ Dx : G' → L, ∀ x : L, Dx (d (c.encode x)) = x)
    (x y : L) (hxy : d (c.encode x) = d (c.encode y)) :
    x = y := by
  cases h with
  | intro Dx hDx => rw [← hDx x, ← hDx y, hxy]

/-- The downgrade `uncertifiedLossyDowngrade`, which replaces the residual pair
    of a state by `(0, 0)`, sends the `codecV1` encodings of two distinct
    vectors to the same state; consequently there is no decoder `Dx` whatsoever
    with `Dx (uncertifiedLossyDowngrade (codecV1.encode z)) = z` for all `z`. -/
theorem lossy_downgrade_no_decoder :
    (∃ x y : Vec4, x ≠ y ∧
      uncertifiedLossyDowngrade (codecV1.encode x)
        = uncertifiedLossyDowngrade (codecV1.encode y)) ∧
    ¬ ∃ Dx : SubState → Vec4,
      ∀ z : Vec4, Dx (uncertifiedLossyDowngrade (codecV1.encode z)) = z := by
  have hne : ((1, 0, 0, 0) : Vec4) ≠ (0, 1, 0, 0) := by decide
  have heq : uncertifiedLossyDowngrade (codecV1.encode (1, 0, 0, 0))
      = uncertifiedLossyDowngrade (codecV1.encode (0, 1, 0, 0)) := by decide
  refine ⟨⟨_, _, hne, heq⟩, ?_⟩
  intro h
  exact hne (decoder_requires_injective codecV1 uncertifiedLossyDowngrade h _ _ heq)

/-! ## 4. What a certified migration can and cannot identify -/

/-- A certified migration reflects decoded values: if it sends two states `g`,
    `g'` of the source to the same target state, then `g` and `g'` have the same
    decoded value under the source codec. -/
theorem migration_reflects_meaning {L : Type u} {G1 : Type v} {G2 : Type w}
    {c1 : SubstrateCodec L G1} {c2 : SubstrateCodec L G2}
    (η : CertifiedMigration c1 c2) (g g' : G1)
    (h : η.migrate g = η.migrate g') :
    c1.decode g = c1.decode g' := by
  rw [← η.coherent g, ← η.coherent g', h]

/-- A certified migration is injective on encodings: if it sends the source
    encodings of `x` and `y` to the same target state, then `x = y`. -/
theorem migration_injective_on_encodings {L : Type u} {G1 : Type v} {G2 : Type w}
    {c1 : SubstrateCodec L G1} {c2 : SubstrateCodec L G2}
    (η : CertifiedMigration c1 c2) (x y : L)
    (h : η.migrate (c1.encode x) = η.migrate (c1.encode y)) :
    x = y := by
  have hm := migration_reflects_meaning η _ _ h
  rw [c1.retraction x, c1.retraction y] at hm
  exact hm

/-- A codec of the integers into pairs of integers: encode `x` as `(x, 0)`,
    decode by taking the first component. -/
def pairCodec : SubstrateCodec Int (Int × Int) where
  encode     := fun x => (x, 0)
  decode     := fun p => p.1
  retraction := fun _ => rfl

/-- The codec of the integers into themselves with identity encoder and
    decoder. -/
def intCodec : SubstrateCodec Int Int where
  encode     := fun x => x
  decode     := fun x => x
  retraction := fun _ => rfl

/-- The certified migration from `pairCodec` to `intCodec` that discards the
    second component. -/
def dropSecond : CertifiedMigration pairCodec intCodec where
  migrate  := fun p => p.1
  coherent := fun _ => rfl

/-- There exist codecs of the integers, `c1` into pairs of integers with a
    decoder that ignores the second component and `c2` into the integers, and a
    certified migration `η` from `c1` to `c2` such that `η` identifies two
    distinct states, although every state keeps its decoded value and every
    encoded integer is recovered after migration. -/
theorem lossy_on_representation_lossless_on_meaning :
    ∃ (c1 : SubstrateCodec Int (Int × Int)) (c2 : SubstrateCodec Int Int)
      (η : CertifiedMigration c1 c2),
      (∀ a b b' : Int, c1.decode (a, b) = c1.decode (a, b')) ∧
      (∃ g g' : Int × Int, g ≠ g' ∧ η.migrate g = η.migrate g') ∧
      (∀ g : Int × Int, c2.decode (η.migrate g) = c1.decode g) ∧
      (∀ x : Int, c2.decode (η.migrate (c1.encode x)) = x) :=
  ⟨pairCodec, intCodec, dropSecond,
   fun _ _ _ => rfl,
   ⟨(0, 0), (0, 1), by decide, rfl⟩,
   dropSecond.coherent,
   substrate_upgrade_preserves_knowledge pairCodec intCodec dropSecond⟩

/-- No certified migration from `codecV1` to itself has
    `uncertifiedLossyDowngrade` as its underlying map. -/
theorem lossy_downgrade_not_certified :
    ¬ ∃ η : CertifiedMigration codecV1 codecV1,
      η.migrate = uncertifiedLossyDowngrade := by
  intro h
  cases h with
  | intro η hη =>
    cases lossy_downgrade_no_decoder.1 with
    | intro x hx =>
      cases hx with
      | intro y hxy =>
        refine hxy.1 (migration_injective_on_encodings η x y ?_)
        rw [hη]
        exact hxy.2

end Satori.Migration
