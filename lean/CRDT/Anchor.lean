/-
  On-Chain Anchor

  The anchor precompile stores Merkle roots at (app, height).
  Heights are strictly monotonic — once height N is anchored, anything ≤ N
  is rejected, giving off-chain CRDT state a tamper-evident durability backstop.
-/

namespace CRDT.Anchor

abbrev App := Nat
abbrev Height := Nat
abbrev Root := Nat

/-- The on-chain store. `roots` maps (app, height) to the anchored
    Merkle root; `latest` tracks the highest height per app. -/
structure Store where
  roots  : App → Height → Option Root
  latest : App → Height

/-- Submit an anchor. Succeeds only when the new height strictly exceeds
    the current latest for that app. -/
def submit (s : Store) (app : App) (h : Height) (root : Root) : Option Store :=
  if h > s.latest app then
    some {
      roots := fun a ht => if a = app ∧ ht = h then some root else s.roots a ht,
      latest := fun a => if a = app then h else s.latest a,
    }
  else none

def get (s : Store) (app : App) (h : Height) : Option Root := s.roots app h

/-- A successful submit advances the latest height. -/
theorem submit_bumps (s s' : Store) (app : App) (h : Height) (root : Root)
    (ok : submit s app h root = some s') :
    s'.latest app = h ∧ h > s.latest app := by
  unfold submit at ok
  split at ok
  · rename_i hlt
    cases ok
    exact ⟨by simp, hlt⟩
  · cases ok

/-- Heights at or below the current latest are rejected. -/
theorem old_rejected (s : Store) (app : App) (h : Height) (root : Root)
    (low : h ≤ s.latest app) :
    submit s app h root = none := by
  have hnot : ¬ (h > s.latest app) := Nat.not_lt.mpr low
  simp [submit, hnot]

/-- The root is retrievable immediately after submitting it. -/
theorem read_after_write (s s' : Store) (app : App) (h : Height) (root : Root)
    (ok : submit s app h root = some s') :
    get s' app h = some root := by
  unfold submit at ok
  split at ok
  · cases ok
    simp [get]
  · cases ok

/-- Submitting for one app does not affect another app's anchors. -/
theorem apps_isolated (s s' : Store) (a₁ a₂ : App) (h₁ h₂ : Height) (root : Root)
    (ne : a₁ ≠ a₂) (ok : submit s a₁ h₁ root = some s') :
    get s' a₂ h₂ = get s a₂ h₂ := by
  unfold submit at ok
  split at ok
  · cases ok
    have ne' : a₂ ≠ a₁ := fun heq => ne heq.symm
    simp [get, ne']
  · cases ok

end CRDT.Anchor
