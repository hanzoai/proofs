/-
  CRDT Merge Properties

  Every CRDT merge must satisfy the join-semilattice axioms:
    commutative:  merge(a, b) = merge(b, a)
    associative:  merge(merge(a, b), c) = merge(a, merge(b, c))
    idempotent:   merge(a, a) = a

  Guarantees strong eventual consistency across arbitrary replica orderings.
-/

namespace CRDT.Merge

-- ── GCounter ─────────────────────────────────────────────────
-- Each node tracks its own count. Merge takes the pointwise max.

abbrev GCounter := Nat → Nat

def gcMerge (a b : GCounter) : GCounter := fun n => max (a n) (b n)

theorem gc_comm (a b : GCounter) : gcMerge a b = gcMerge b a := by
  funext n
  unfold gcMerge
  omega

theorem gc_assoc (a b c : GCounter) :
    gcMerge (gcMerge a b) c = gcMerge a (gcMerge b c) := by
  funext n
  unfold gcMerge
  omega

theorem gc_idem (a : GCounter) : gcMerge a a = a := by
  funext n
  unfold gcMerge
  omega

-- ── PNCounter ────────────────────────────────────────────────
-- Two GCounters: one for increments, one for decrements.

structure PNCounter where
  pos : GCounter
  neg : GCounter

def pnMerge (a b : PNCounter) : PNCounter :=
  { pos := gcMerge a.pos b.pos, neg := gcMerge a.neg b.neg }

theorem pn_comm (a b : PNCounter) : pnMerge a b = pnMerge b a := by
  unfold pnMerge
  rw [gc_comm a.pos b.pos, gc_comm a.neg b.neg]

theorem pn_assoc (a b c : PNCounter) :
    pnMerge (pnMerge a b) c = pnMerge a (pnMerge b c) := by
  unfold pnMerge
  rw [gc_assoc a.pos b.pos c.pos, gc_assoc a.neg b.neg c.neg]

theorem pn_idem (a : PNCounter) : pnMerge a a = a := by
  cases a with
  | mk pos neg =>
    unfold pnMerge
    rw [gc_idem pos, gc_idem neg]

-- ── G-Set (grow-only set) ────────────────────────────────────
-- Represented as a characteristic function `Nat → Bool`. Merge = pointwise OR.

abbrev GSet := Nat → Bool

def gsetMerge (a b : GSet) : GSet := fun x => a x || b x

theorem set_comm (a b : GSet) : gsetMerge a b = gsetMerge b a := by
  funext x
  exact Bool.or_comm (a x) (b x)

theorem set_assoc (a b c : GSet) :
    gsetMerge (gsetMerge a b) c = gsetMerge a (gsetMerge b c) := by
  funext x
  exact Bool.or_assoc (a x) (b x) (c x)

theorem set_idem (a : GSet) : gsetMerge a a = a := by
  funext x
  exact Bool.or_self (a x)

-- ── Typeclass ────────────────────────────────────────────────
-- Any type whose merge commutes, associates, and is idempotent.

class Mergeable (α : Type) where
  merge : α → α → α
  comm  : ∀ a b, merge a b = merge b a
  assoc : ∀ a b c, merge (merge a b) c = merge a (merge b c)
  idem  : ∀ a, merge a a = a

instance : Mergeable GCounter where
  merge := gcMerge; comm := gc_comm; assoc := gc_assoc; idem := gc_idem

instance : Mergeable PNCounter where
  merge := pnMerge; comm := pn_comm; assoc := pn_assoc; idem := pn_idem

instance : Mergeable GSet where
  merge := gsetMerge; comm := set_comm; assoc := set_assoc; idem := set_idem

end CRDT.Merge
