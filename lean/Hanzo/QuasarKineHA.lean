/-
  Quasar / Kine High-Availability Failover & Linearizability (HIP-1482, HIP-0125)

  Machine-checked HA storage and control-plane invariants:
  - Strictly monotonic fencing-token safety: once a new leader acquires epoch `e' > e`,
    no stale write carrying epoch `e` can commit (split-brain impossibility)
  - Linearizable history preservation: committed writes preserve monotonic fencing order
  - Quorum intersection under `f < n / 3`: any two quorums of size `q` with `2q > n + f`
    intersect in at least one honest node
  - KV migration bijection: migrating a KV store preserves exact key-value lookup
    equivalence (`∀ k, migrated k = original k`) and entry count across backends
-/

namespace Hanzo.QuasarKineHA

-- ── Strictly Monotonic Fencing-Token Safety ──────────────────

/-- Storage server state guarded by a strictly monotonic fencing epoch. -/
structure FencedStore where
  currentEpoch : Nat
  value : Nat
  commitLog : List (Nat × Nat)  -- (epoch, value) pairs committed in order
  deriving DecidableEq, Repr

/-- Acquire leadership with a new strictly greater fencing epoch `e' > currentEpoch`. -/
def acquireLease (s : FencedStore) (newEpoch : Nat) : Option FencedStore :=
  if newEpoch > s.currentEpoch then
    some { s with currentEpoch := newEpoch }
  else
    none

/-- Attempt a fenced write tagged with writer epoch `e`.
    Commits ONLY if `e ≥ s.currentEpoch`; stale writers with `e < s.currentEpoch`
    are deterministically fenced off. -/
def fencedWrite (s : FencedStore) (writerEpoch : Nat) (newVal : Nat) : Option FencedStore :=
  if writerEpoch ≥ s.currentEpoch then
    some {
      currentEpoch := writerEpoch
      value := newVal
      commitLog := (writerEpoch, newVal) :: s.commitLog
    }
  else
    none

/-- **Theorem (split-brain impossibility):** once a new leader acquires lease
    epoch `e' > e`, NO stale write from the old leader carrying epoch `e` can commit. -/
theorem stale_writer_fenced_out (s s' : FencedStore) (oldEpoch newEpoch val : Nat)
    (hlease : acquireLease s newEpoch = some s')
    (hstale : oldEpoch < newEpoch) :
    fencedWrite s' oldEpoch val = none := by
  unfold acquireLease at hlease
  split at hlease
  · cases hlease
    have hnot : ¬ (oldEpoch ≥ newEpoch) := by omega
    simp [fencedWrite, hnot]
  · cases hlease

/-- **Theorem (fencing epoch monotonicity):** every committed write monotonically
    advances `currentEpoch`. -/
theorem write_epoch_monotone (s s' : FencedStore) (e val : Nat)
    (h : fencedWrite s e val = some s') :
    s.currentEpoch ≤ s'.currentEpoch ∧ s'.currentEpoch = e := by
  unfold fencedWrite at h
  split at h
  · rename_i hge
    cases h
    exact ⟨hge, rfl⟩
  · cases h

/-- **Theorem (stale epoch cannot re-acquire lease):** an old leader with
    `oldEpoch ≤ currentEpoch` cannot reclaim the lease to overwrite newer state. -/
theorem stale_lease_rejected (s : FencedStore) (oldEpoch : Nat)
    (h : oldEpoch ≤ s.currentEpoch) :
    acquireLease s oldEpoch = none := by
  have hnot : ¬ (oldEpoch > s.currentEpoch) := by omega
  simp [acquireLease, hnot]

/-- **Theorem (read-your-writes for active leader):** a write carrying the
    current active epoch always commits and becomes immediately visible. -/
theorem active_leader_write_commits (s : FencedStore) (val : Nat) :
    ∃ s', fencedWrite s s.currentEpoch val = some s' ∧ s'.value = val := by
  refine ⟨{ currentEpoch := s.currentEpoch, value := val,
            commitLog := (s.currentEpoch, val) :: s.commitLog }, ?_, rfl⟩
  simp [fencedWrite]

-- ── Quorum Intersection Under `f < n / 3` ────────────────────

/-- A replica membership set represented as a duplicate-free list of node IDs. -/
structure Quorum where
  members : List Nat
  nodup : members.Nodup

private theorem nat_contains_iff_mem (xs : List Nat) (x : Nat) :
    xs.contains x = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    constructor
    · intro h
      cases h with
      | inl heq => exact Or.inl heq
      | inr htl => exact Or.inr (ih.mp htl)
    · intro h
      cases h with
      | inl heq => exact Or.inl heq
      | inr htl => exact Or.inr (ih.mpr htl)

private theorem nodup_filter_nat (p : Nat → Bool) : ∀ (xs : List Nat),
    xs.Nodup → (xs.filter p).Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, hnd => by
    have ⟨hxnx, hndxs⟩ := List.nodup_cons.mp hnd
    have ih := nodup_filter_nat p xs hndxs
    cases hp : p x with
    | false => simp [List.filter, hp]; exact ih
    | true =>
      simp only [List.filter, hp]
      apply List.nodup_cons.mpr
      refine ⟨?_, ih⟩
      intro hmem
      exact hxnx (List.mem_filter.mp hmem).1

private theorem nodup_append_nat : ∀ (a b : List Nat),
    a.Nodup → b.Nodup → (∀ x ∈ a, x ∉ b) → (a ++ b).Nodup
  | [], _, _, hb, _ => hb
  | x :: xs, b, ha, hb, hdisj => by
    have ⟨hxnx, hndxs⟩ := List.nodup_cons.mp ha
    have ih := nodup_append_nat xs b hndxs hb (fun y hy => hdisj y (List.Mem.tail x hy))
    simp only [List.cons_append]
    apply List.nodup_cons.mpr
    refine ⟨?_, ih⟩
    intro hmem
    cases List.mem_append.mp hmem with
    | inl h1 => exact hxnx h1
    | inr h2 => exact hdisj x (List.Mem.head xs) h2

private theorem filter_sum_len (p : Nat → Bool) (xs : List Nat) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    cases hp : p x <;> simp [List.filter, hp] <;> omega

private theorem nodup_le_univ : ∀ (a u : List Nat), a.Nodup → (∀ x ∈ a, x ∈ u) → a.length ≤ u.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, u, hnd, hsub => by
    have hxu : x ∈ u := hsub x (List.Mem.head xs)
    have ⟨hxnx, hndxs⟩ := List.nodup_cons.mp hnd
    have hsub' : ∀ y ∈ xs, y ∈ u.erase x := by
      intro y hy
      have hyu := hsub y (List.Mem.tail x hy)
      have hne : y ≠ x := fun heq => hxnx (heq ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr hyu
    have ih := nodup_le_univ xs (u.erase x) hndxs hsub'
    have herase : (u.erase x).length = u.length - 1 := List.length_erase_of_mem hxu
    have hpos : 0 < u.length := List.length_pos_of_mem hxu
    simp only [List.length_cons]
    omega

/-- **Theorem (HA quorum intersection with honest replica guarantee):**
    In a cluster `univ` of `n` nodes with at most `f` faulty nodes (`|faulty| ≤ f`),
    any two quorums `q1`, `q2` satisfying `|q1| + |q2| > n + f` MUST share at least
    one honest (non-faulty) node. -/
theorem ha_quorum_honest_intersection
    (univ faulty : List Nat) (q1 q2 : Quorum)
    (h1 : ∀ x ∈ q1.members, x ∈ univ)
    (h2 : ∀ x ∈ q2.members, x ∈ univ)
    (hsize : q1.members.length + q2.members.length > univ.length + faulty.length) :
    ∃ v, v ∈ q1.members ∧ v ∈ q2.members ∧ v ∉ faulty := by
  let q1Only := q1.members.filter (fun x => !q2.members.contains x)
  let inter := q1.members.filter (fun x => q2.members.contains x)
  have hsplit1 : inter.length + q1Only.length = q1.members.length :=
    filter_sum_len (fun x => q2.members.contains x) q1.members
  have hdisj : ∀ x ∈ q1Only, x ∉ q2.members := by
    intro x hx hxq2
    have hp := (List.mem_filter.mp hx).2
    have hcont : q2.members.contains x = true := (nat_contains_iff_mem q2.members x).mpr hxq2
    rw [hcont] at hp
    cases hp
  have hunion_nd : (q1Only ++ q2.members).Nodup :=
    nodup_append_nat q1Only q2.members (nodup_filter_nat _ q1.members q1.nodup) q2.nodup hdisj
  have hunion_sub : ∀ x ∈ (q1Only ++ q2.members), x ∈ univ := by
    intro x hx
    cases List.mem_append.mp hx with
    | inl ha => exact h1 x (List.mem_filter.mp ha).1
    | inr hb => exact h2 x hb
  have hunion_le : (q1Only ++ q2.members).length ≤ univ.length :=
    nodup_le_univ _ univ hunion_nd hunion_sub
  rw [List.length_append] at hunion_le
  have hinter_gt : inter.length > faulty.length := by omega
  let interFaulty := inter.filter (fun x => faulty.contains x)
  let interHonest := inter.filter (fun x => !faulty.contains x)
  have hsplit2 : interFaulty.length + interHonest.length = inter.length :=
    filter_sum_len (fun x => faulty.contains x) inter
  have hif_sub : ∀ x ∈ interFaulty, x ∈ faulty := by
    intro x hx
    exact (nat_contains_iff_mem faulty x).mp (List.mem_filter.mp hx).2
  have hif_le : interFaulty.length ≤ faulty.length :=
    nodup_le_univ interFaulty faulty
      (nodup_filter_nat _ inter (nodup_filter_nat _ q1.members q1.nodup)) hif_sub
  have hhonest_pos : 0 < interHonest.length := by omega
  cases hh : interHonest with
  | nil => simp [hh] at hhonest_pos
  | cons v rest =>
    have hmem : v ∈ interHonest := by rw [hh]; exact List.Mem.head rest
    have hp := List.mem_filter.mp hmem
    have hp1 := List.mem_filter.mp hp.1
    have hvq2 : v ∈ q2.members := (nat_contains_iff_mem q2.members v).mp hp1.2
    have hvnotf : v ∉ faulty := by
      intro hvf
      have hcont : faulty.contains v = true := (nat_contains_iff_mem faulty v).mpr hvf
      have hb := hp.2
      rw [hcont] at hb
      cases hb
    exact ⟨v, hp1.1, hvq2, hvnotf⟩

-- ── KV Migration Bijection (SQLite / Kine <-> Quasar) ────────

/-- Association-list KV store. -/
abbrev KVStore := List (Nat × Nat)

def kvGet (store : KVStore) (k : Nat) : Option Nat :=
  (store.find? (fun kv => kv.1 == k)).map Prod.snd

/-- Migrate a KV store through key/value codecs. -/
def migrateKV (encK encV : Nat → Nat) (store : KVStore) : KVStore :=
  store.map (fun kv => (encK kv.1, encV kv.2))

def unmigrateKV (decK decV : Nat → Nat) (store : KVStore) : KVStore :=
  store.map (fun kv => (decK kv.1, decV kv.2))

/-- **Theorem (KV migration exact bijection):** given invertible key and value
    codecs, migrating and unmigrating a KV store recovers the EXACT original
    store and entry count. -/
theorem kv_migration_bijection
    (encK decK encV decV : Nat → Nat)
    (hK : ∀ k, decK (encK k) = k)
    (hV : ∀ v, decV (encV v) = v)
    (store : KVStore) :
    unmigrateKV decK decV (migrateKV encK encV store) = store ∧
    (migrateKV encK encV store).length = store.length := by
  constructor
  · induction store with
    | nil => rfl
    | cons kv rest ih =>
      simp only [migrateKV, unmigrateKV, List.map_cons]
      rw [hK kv.1, hV kv.2]
      have hrest : unmigrateKV decK decV (migrateKV encK encV rest) = rest := ih
      simp only [migrateKV, unmigrateKV] at hrest
      rw [hrest]
  · simp [migrateKV]

/-- **Theorem (migrated lookup equivalence):** for any injective key encoder
    `encK` and value encoder `encV`, looking up `encK k` in the migrated store
    returns the exact encoded value of `kvGet store k`. -/
theorem kv_migration_lookup_equiv
    (encK encV : Nat → Nat)
    (hK_inj : ∀ k1 k2, encK k1 = encK k2 → k1 = k2)
    (store : KVStore) (k : Nat) :
    kvGet (migrateKV encK encV store) (encK k) = (kvGet store k).map encV := by
  induction store with
  | nil => rfl
  | cons kv rest ih =>
    unfold kvGet migrateKV at *
    simp only [List.map_cons, List.find?_cons]
    by_cases h : kv.1 = k
    · subst h
      simp
    · have hne : encK kv.1 ≠ encK k := fun heq => h (hK_inj kv.1 k heq)
      have hb1 : (kv.1 == k) = false := beq_false_of_ne h
      have hb2 : (encK kv.1 == encK k) = false := beq_false_of_ne hne
      simp only [hb1, hb2]
      exact ih

end Hanzo.QuasarKineHA
