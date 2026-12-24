/-
  Hanzo AI HA Zero-Downtime Grid — 3-Node Quasar Architecture

  Machine-checked safety and liveness invariants for the 3-node Quasar HA Grid:
  1. Quasar majority quorum intersection and single-node fault tolerance (`N = 3, Q = 2, f = 1`)
  2. Active-standby writer lease mutual exclusion with self-fencing safety margin (`δ > 0`)
     and bounded clock-skew protection
  3. S3 canonical linearizability, write-through durability (`HEAD`-verify before KV bump),
     lazy scratch hydration consistency, and bounded LRU eviction durability
  4. Direct `EndpointAddress.NodeName` DNS resolution eliminating asynchronous
     sidecar label-controller convergence lag (`lag = 0` vs `lag > 0`)
  5. Zero OCI bootstrap deadlock under local forge-image pinning during single-node rotation
-/

namespace Platform.HAGrid

-- ── Shared Duplicate-Free Finite Node Set Machinery ──────────

/-- A finite duplicate-free set of cluster node identifiers. -/
structure NodeSet where
  nodes : List Nat
  nodup : nodes.Nodup

/-- Intersection of two node lists (elements of `a` also present in `b`). -/
def inter (a b : List Nat) : List Nat :=
  a.filter (fun x => b.contains x)

/-- Surviving live nodes in cluster `univ` excluding any node in `failed`. -/
def liveNodes (univ failed : List Nat) : List Nat :=
  univ.filter (fun x => !failed.contains x)

private theorem contains_iff_mem (xs : List Nat) (x : Nat) :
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

private theorem nodup_filter (p : Nat → Bool) : ∀ (xs : List Nat),
    xs.Nodup → (xs.filter p).Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, hnd => by
    have ⟨hxnx, hndxs⟩ := List.nodup_cons.mp hnd
    have ih := nodup_filter p xs hndxs
    cases hp : p x with
    | false => simp [List.filter, hp]; exact ih
    | true =>
      simp only [List.filter, hp]
      apply List.nodup_cons.mpr
      refine ⟨?_, ih⟩
      intro hmem
      exact hxnx (List.mem_filter.mp hmem).1

private theorem nodup_append_disj : ∀ (a b : List Nat),
    a.Nodup → b.Nodup → (∀ x ∈ a, x ∉ b) → (a ++ b).Nodup
  | [], _, _, hb, _ => hb
  | x :: xs, b, ha, hb, hdisj => by
    have ⟨hxnx, hndxs⟩ := List.nodup_cons.mp ha
    have ih := nodup_append_disj xs b hndxs hb (fun y hy => hdisj y (List.Mem.tail x hy))
    simp only [List.cons_append]
    apply List.nodup_cons.mpr
    refine ⟨?_, ih⟩
    intro hmem
    cases List.mem_append.mp hmem with
    | inl h1 => exact hxnx h1
    | inr h2 => exact hdisj x (List.Mem.head xs) h2

private theorem filter_split_length (p : Nat → Bool) (xs : List Nat) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    cases hp : p hd <;> simp [List.filter, hp] <;> omega

private theorem nodup_subset_length :
    ∀ (a u : List Nat), a.Nodup → (∀ x ∈ a, x ∈ u) → a.length ≤ u.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, u, hnd, hsub => by
    have hxu : x ∈ u := hsub x (List.Mem.head xs)
    have ⟨hxnx, hndxs⟩ := List.nodup_cons.mp hnd
    have hsub' : ∀ y ∈ xs, y ∈ u.erase x := by
      intro y hy
      have hyu : y ∈ u := hsub y (List.Mem.tail x hy)
      have hne : y ≠ x := fun heq => hxnx (heq ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr hyu
    have ih := nodup_subset_length xs (u.erase x) hndxs hsub'
    have hlen : (u.erase x).length = u.length - 1 := List.length_erase_of_mem hxu
    have hpos : 0 < u.length := List.length_pos_of_mem hxu
    simp only [List.length_cons]
    omega

private theorem inter_count_bound (univ a b : NodeSet)
    (ha_sub : ∀ x ∈ a.nodes, x ∈ univ.nodes)
    (hb_sub : ∀ x ∈ b.nodes, x ∈ univ.nodes) :
    a.nodes.length + b.nodes.length ≤ univ.nodes.length + (inter a.nodes b.nodes).length := by
  let aOnly := a.nodes.filter (fun x => !b.nodes.contains x)
  have hsplit : (inter a.nodes b.nodes).length + aOnly.length = a.nodes.length :=
    filter_split_length (fun x => b.nodes.contains x) a.nodes
  have haOnly_nd : aOnly.Nodup := nodup_filter _ a.nodes a.nodup
  have hdisj : ∀ x ∈ aOnly, x ∉ b.nodes := by
    intro x hx hxb
    have hfilt := (List.mem_filter.mp hx).2
    have hcont : b.nodes.contains x = true := (contains_iff_mem b.nodes x).mpr hxb
    rw [hcont] at hfilt
    cases hfilt
  have hunion_nd : (aOnly ++ b.nodes).Nodup :=
    nodup_append_disj aOnly b.nodes haOnly_nd b.nodup hdisj
  have hunion_sub : ∀ x ∈ (aOnly ++ b.nodes), x ∈ univ.nodes := by
    intro x hx
    cases List.mem_append.mp hx with
    | inl h1 => exact ha_sub x (List.mem_filter.mp h1).1
    | inr h2 => exact hb_sub x h2
  have hlen : (aOnly ++ b.nodes).length ≤ univ.nodes.length :=
    nodup_subset_length (aOnly ++ b.nodes) univ.nodes hunion_nd hunion_sub
  rw [List.length_append] at hlen
  omega

private theorem live_nodes_exact_count (univ failed : NodeSet)
    (hfail_sub : ∀ x ∈ failed.nodes, x ∈ univ.nodes) :
    (liveNodes univ.nodes failed.nodes).length + failed.nodes.length = univ.nodes.length := by
  let present := univ.nodes.filter (fun x => failed.nodes.contains x)
  have hsplit : present.length + (liveNodes univ.nodes failed.nodes).length = univ.nodes.length :=
    filter_split_length (fun x => failed.nodes.contains x) univ.nodes
  have hle1 : present.length ≤ failed.nodes.length := by
    apply nodup_subset_length present failed.nodes (nodup_filter _ univ.nodes univ.nodup)
    intro x hx
    exact (contains_iff_mem failed.nodes x).mp (List.mem_filter.mp hx).2
  have hle2 : failed.nodes.length ≤ present.length := by
    apply nodup_subset_length failed.nodes present failed.nodup
    intro x hx
    exact List.mem_filter.mpr ⟨hfail_sub x hx, (contains_iff_mem failed.nodes x).mpr hx⟩
  omega

private theorem filter_eq_self_of_all {α : Type} (p : α → Bool) (xs : List α)
    (hall : ∀ x ∈ xs, p x = true) :
    xs.filter p = xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    have hhd : p hd = true := hall hd (List.Mem.head tl)
    simp only [List.filter, hhd]
    congr 1
    exact ih (fun y hy => hall y (List.Mem.tail hd hy))

-- ── Theorem 1: Quasar Majority Quorum Intersection & 1-Fault Tolerance ──

/-- **Theorem 1 (`quasar_quorum_intersection`):**
    On an `N`-node cluster `univ` with strict majority quorum `Q` (`2 * Q > N`),
    1. Any two quorums `A, B ⊆ univ` of size `≥ Q` intersect in at least one node
       (`|A ∩ B| ≥ 1` and `∃ v, v ∈ A ∧ v ∈ B`); and
    2. Any single-node failure (`|failed| ≤ 1`) on a cluster with `N ≥ Q + 1`
       leaves a surviving live quorum of size `≥ Q`. -/
theorem quasar_quorum_intersection
    (univ A B failed : NodeSet) (Q : Nat)
    (hA_sub : ∀ x ∈ A.nodes, x ∈ univ.nodes)
    (hB_sub : ∀ x ∈ B.nodes, x ∈ univ.nodes)
    (hQ_maj : 2 * Q > univ.nodes.length)
    (hA_size : A.nodes.length ≥ Q)
    (hB_size : B.nodes.length ≥ Q)
    (hF_le : failed.nodes.length ≤ 1)
    (hN_tol : univ.nodes.length ≥ Q + 1) :
    (inter A.nodes B.nodes).length ≥ 1 ∧
    (∃ v, v ∈ A.nodes ∧ v ∈ B.nodes) ∧
    (liveNodes univ.nodes failed.nodes).length ≥ Q := by
  have hcnt := inter_count_bound univ A B hA_sub hB_sub
  have hinter_pos : (inter A.nodes B.nodes).length ≥ 1 := by omega
  have hexists : ∃ v, v ∈ A.nodes ∧ v ∈ B.nodes := by
    cases hfilt : inter A.nodes B.nodes with
    | nil => simp [hfilt] at hinter_pos
    | cons v rest =>
      have hmem : v ∈ inter A.nodes B.nodes := by rw [hfilt]; exact List.Mem.head rest
      have hp := List.mem_filter.mp hmem
      exact ⟨v, hp.1, (contains_iff_mem B.nodes v).mp hp.2⟩
  have hsplit : (univ.nodes.filter (fun x => failed.nodes.contains x)).length +
      (liveNodes univ.nodes failed.nodes).length = univ.nodes.length :=
    filter_split_length (fun x => failed.nodes.contains x) univ.nodes
  have hfail_present_le :
      (univ.nodes.filter (fun x => failed.nodes.contains x)).length ≤ failed.nodes.length := by
    apply nodup_subset_length _ failed.nodes (nodup_filter _ univ.nodes univ.nodup)
    intro x hx
    exact (contains_iff_mem failed.nodes x).mp (List.mem_filter.mp hx).2
  have hlive : (liveNodes univ.nodes failed.nodes).length ≥ Q := by omega
  exact ⟨hinter_pos, hexists, hlive⟩

/-- **Corollary (canonical 3-node Quasar Grid specialization `N = 3, Q = 2, f = 1`):**
    On the deployed 3-node Quasar grid, any two 2-node quorums intersect, and
    losing any 1 cluster member leaves an exact live majority quorum of size `2`. -/
theorem quasar_three_node_grid_ha
    (univ A B failed : NodeSet)
    (hN : univ.nodes.length = 3)
    (hA_sub : ∀ x ∈ A.nodes, x ∈ univ.nodes)
    (hB_sub : ∀ x ∈ B.nodes, x ∈ univ.nodes)
    (hF_sub : ∀ x ∈ failed.nodes, x ∈ univ.nodes)
    (hA_size : A.nodes.length ≥ 2)
    (hB_size : B.nodes.length ≥ 2)
    (hF_one : failed.nodes.length = 1) :
    (inter A.nodes B.nodes).length ≥ 1 ∧
    (∃ v, v ∈ A.nodes ∧ v ∈ B.nodes) ∧
    (liveNodes univ.nodes failed.nodes).length = 2 := by
  have ⟨hinter, hex, _⟩ :=
    quasar_quorum_intersection univ A B failed 2 hA_sub hB_sub
      (by omega) hA_size hB_size (by omega) (by omega)
  have hexact := live_nodes_exact_count univ failed hF_sub
  exact ⟨hinter, hex, by omega⟩

-- ── Theorem 2: Active-Standby Writer Lease Mutual Exclusion ──

/-- Active-standby writer lease grant on the Quasar HA Grid. -/
structure WriterLease where
  nodeId : Nat
  startTime : Nat
  duration : Nat
  deriving DecidableEq, Repr

/-- Absolute lease expiration timestamp (`startTime + duration`). -/
def WriterLease.expiry (l : WriterLease) : Nat :=
  l.startTime + l.duration

/-- Self-fencing active predicate: a writer holding lease `l` with renewal fence
    margin `δ` may serve writes at timestamp `t` only inside `[startTime, expiry - δ)`. -/
def isActive (l : WriterLease) (δ : Nat) (t : Nat) : Prop :=
  l.startTime ≤ t ∧ t < l.expiry - δ

/-- **Theorem 2 (`writer_lease_mutual_exclusion`):**
    Under Quasar active-standby leasing with renewal fence margin `δ > 0` and
    self-fencing rule (`active(n, t) → t < lease_expiry(n) - δ`), if a new lease
    on node `n2` starts only at `l2.startTime ≥ l1.expiry`, then no two distinct
    nodes can ever be simultaneously active at any timestamp `t`. -/
theorem writer_lease_mutual_exclusion
    (l1 l2 : WriterLease) (δ : Nat)
    (_h_distinct : l1.nodeId ≠ l2.nodeId)
    (_h_margin : δ > 0)
    (h_handoff : l2.startTime ≥ l1.expiry) :
    ∀ t : Nat, ¬ (isActive l1 δ t ∧ isActive l2 δ t) := by
  intro t ⟨h1, h2⟩
  unfold isActive at h1 h2
  omega

/-- **Theorem (clock-skew resilient writer mutual exclusion):**
    Even when node clocks diverge by bounded skew `skew ≤ δ` (`t2 ≤ t1 + skew`),
    the self-fencing margin `δ > 0` guarantees `l1` has already self-fenced before
    `l2` can become active on its own clock, preventing split-brain under clock drift. -/
theorem writer_lease_clock_skew_safety
    (l1 l2 : WriterLease) (δ skew t1 t2 : Nat)
    (_h_distinct : l1.nodeId ≠ l2.nodeId)
    (h_skew_bound : skew ≤ δ)
    (h_clock_drift : t2 ≤ t1 + skew)
    (h_handoff : l2.startTime ≥ l1.expiry) :
    ¬ (isActive l1 δ t1 ∧ isActive l2 δ t2) := by
  intro ⟨h1, h2⟩
  unfold isActive at h1 h2
  omega

-- ── Theorem 3: S3 Canonical Linearizability & LRU Eviction Durability ──

/-- Canonical replication state of a Git repository across S3, Quasar KV, and node scratch. -/
structure RepoState where
  s3Gen : Nat
  kvGen : Nat
  localGen : Nat
  hasMarker : Bool
  deriving DecidableEq, Repr

/-- Core durability invariant:
    1. `kvGen ≤ s3Gen` (S3 archive upload + `HEAD` verification precedes KV generation bump)
    2. `hasMarker = true → localGen ≤ s3Gen` (synced local markers never outrun S3 durability) -/
def RepoInvariant (r : RepoState) : Prop :=
  r.kvGen ≤ r.s3Gen ∧ (r.hasMarker = true → r.localGen ≤ r.s3Gen)

/-- Phase 1 of write-through: upload archive to S3 and verify via `HEAD` before touching KV. -/
def s3UploadAndHeadVerify (r : RepoState) : RepoState :=
  { r with s3Gen := r.s3Gen + 1 }

/-- Phase 2 of write-through: atomically bump Quasar KV generation and mark local scratch synced. -/
def kvCommitGen (r : RepoState) : RepoState :=
  { r with kvGen := r.s3Gen, localGen := r.s3Gen, hasMarker := true }

/-- Complete write-through commit: S3 upload + `HEAD` verification followed by KV bump. -/
def writeThrough (r : RepoState) : RepoState :=
  kvCommitGen (s3UploadAndHeadVerify r)

/-- Predicate indicating local scratch is missing (`localGen = 0`) or stale (`localGen < kvGen`). -/
def needsHydrate (r : RepoState) : Bool :=
  decide (r.localGen < r.kvGen) || decide (r.localGen = 0)

/-- Lazy hydration on scratch miss or stale marker: downloads canonical generation from S3
    and writes the `.s3-synced` marker. -/
def hydrate (r : RepoState) : RepoState :=
  if needsHydrate r then
    { r with localGen := r.kvGen, hasMarker := true }
  else
    r

/-- Bounded LRU eviction: permitted ONLY when `hasMarker = true` (already synced to S3);
    reclaims local scratch (`localGen := 0, hasMarker := false`) without touching `s3Gen`/`kvGen`. -/
def lruEvict (r : RepoState) : Option RepoState :=
  if r.hasMarker then
    some { r with localGen := 0, hasMarker := false }
  else
    none

/-- **Lemma (crash safety between S3 upload and KV bump):**
    Even if the active writer crashes after S3 `HEAD`-verify and before KV commit,
    `RepoInvariant` remains preserved. -/
theorem s3_upload_preserves_invariant (r : RepoState) (hinv : RepoInvariant r) :
    RepoInvariant (s3UploadAndHeadVerify r) := by
  rcases hinv with ⟨hkv, hloc⟩
  refine ⟨by simp [s3UploadAndHeadVerify]; omega, ?_⟩
  intro hmk
  simp only [s3UploadAndHeadVerify] at hmk ⊢
  have h := hloc hmk
  omega

/-- **Theorem 3a (`write_through_preserves_durability`):**
    Write-through (S3 upload + `HEAD`-verify + KV bump) preserves `RepoInvariant`
    (`kvGen ≤ s3Gen` and marker bound), achieves `kvGen = s3Gen`, and strictly
    advances `kvGen`. -/
theorem write_through_preserves_durability (r : RepoState) (hinv : RepoInvariant r) :
    let r' := writeThrough r
    RepoInvariant r' ∧ r'.kvGen = r'.s3Gen ∧ r.kvGen < r'.kvGen := by
  rcases hinv with ⟨hkv, _⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp [writeThrough, kvCommitGen, s3UploadAndHeadVerify]
  · intro _
    simp [writeThrough, kvCommitGen, s3UploadAndHeadVerify]
  · simp [writeThrough, kvCommitGen, s3UploadAndHeadVerify]
  · simp only [writeThrough, kvCommitGen, s3UploadAndHeadVerify]
    omega

/-- **Theorem 3b (`hydrate_achieves_consistency`):**
    Whenever a committed repository (`kvGen = s3Gen`) suffers a scratch miss
    (`localGen = 0`) or stale local marker (`localGen < kvGen`), lazy hydration
    restores full consistency `localGen = kvGen = s3Gen`, sets `hasMarker = true`,
    and preserves `RepoInvariant`. -/
theorem hydrate_achieves_consistency (r : RepoState)
    (_hinv : RepoInvariant r)
    (hcommitted : r.kvGen = r.s3Gen)
    (hstale : r.localGen < r.kvGen ∨ r.localGen = 0) :
    let r' := hydrate r
    r'.localGen = r'.kvGen ∧ r'.kvGen = r'.s3Gen ∧ r'.hasMarker = true ∧ RepoInvariant r' := by
  have hneed : needsHydrate r = true := by
    unfold needsHydrate
    cases hstale with
    | inl hlt => simp [hlt]
    | inr hzero => simp [hzero]
  simp [hydrate, hneed, hcommitted, RepoInvariant]

/-- **Theorem 3c (`lru_eviction_preserves_canonical_durability`):**
    Bounded LRU eviction only evicts repos with `hasMarker = true`, resets local
    scratch (`localGen = 0, hasMarker = false`), NEVER loses committed `kvGen` or
    canonical `s3Gen`, preserves `kvGen ≤ s3Gen`, and guarantees that any subsequent
    read via `hydrate` recovers the exact committed `kvGen` from S3. -/
theorem lru_eviction_preserves_canonical_durability (r rEvicted : RepoState)
    (hinv : RepoInvariant r)
    (hevict : lruEvict r = some rEvicted) :
    r.hasMarker = true ∧
    rEvicted.kvGen = r.kvGen ∧
    rEvicted.s3Gen = r.s3Gen ∧
    rEvicted.localGen = 0 ∧
    rEvicted.hasMarker = false ∧
    RepoInvariant rEvicted ∧
    (hydrate rEvicted).localGen = r.kvGen ∧
    (hydrate rEvicted).hasMarker = true ∧
    RepoInvariant (hydrate rEvicted) := by
  unfold lruEvict at hevict
  cases hm : r.hasMarker with
  | false =>
    simp [hm] at hevict
  | true =>
    simp only [hm, ↓reduceIte, Option.some.injEq] at hevict
    subst hevict
    have hneed : needsHydrate { r with localGen := 0, hasMarker := false } = true := by
      simp [needsHydrate]
    refine ⟨rfl, rfl, rfl, rfl, rfl, ⟨hinv.1, by intro hc; cases hc⟩, ?_, ?_, ?_⟩
    · simp [hydrate, hneed]
    · simp [hydrate, hneed]
    · simp only [hydrate, hneed, ↓reduceIte]
      exact ⟨hinv.1, fun _ => hinv.1⟩

/-- **Theorem (`lru_eviction_durability` — unsynced guard + post-eviction recovery):**
    Repos without a sync marker (`hasMarker = false`) are deterministically protected
    from LRU eviction, while synced repos (`hasMarker = true`) evict cleanly without
    losing canonical durability or linearizable readability. -/
theorem lru_eviction_durability (r : RepoState) (hinv : RepoInvariant r) :
    (r.hasMarker = false → lruEvict r = none) ∧
    (r.hasMarker = true →
      ∃ r', lruEvict r = some r' ∧
        r'.kvGen = r.kvGen ∧ r'.kvGen ≤ r'.s3Gen ∧
        (hydrate r').localGen = r.kvGen) := by
  constructor
  · intro hfalse
    simp [lruEvict, hfalse]
  · intro htrue
    refine ⟨{ r with localGen := 0, hasMarker := false }, ?_, rfl, hinv.1, ?_⟩
    · simp [lruEvict, htrue]
    · have hneed : needsHydrate { r with localGen := 0, hasMarker := false } = true := by
        simp [needsHydrate]
      simp [hydrate, hneed]

/-- **Theorem (`s3_canonical_linearizability`):**
    Starting from any valid repository state `r`, a `writeThrough` commit followed
    by an arbitrary boolean choice of whether bounded `lruEvict` runs before the next
    read ALWAYS yields a hydrated read state matching the exact newly committed
    generation `r.s3Gen + 1` across `localGen`, `kvGen`, and `s3Gen`. -/
theorem s3_canonical_linearizability (r : RepoState) (hinv : RepoInvariant r) (evict : Bool) :
    let afterWrite := writeThrough r
    let afterCache := if evict then { afterWrite with localGen := 0, hasMarker := false } else afterWrite
    let afterRead := hydrate afterCache
    afterRead.localGen = r.s3Gen + 1 ∧
    afterRead.kvGen = r.s3Gen + 1 ∧
    afterRead.s3Gen = r.s3Gen + 1 ∧
    r.kvGen < afterRead.localGen ∧
    afterRead.hasMarker = true ∧
    RepoInvariant afterRead := by
  have hkv_lt : r.kvGen < r.s3Gen + 1 := by
    have hle := hinv.1
    omega
  cases evict with
  | false =>
    simp [hydrate, needsHydrate, writeThrough, kvCommitGen, s3UploadAndHeadVerify, RepoInvariant, hkv_lt]
  | true =>
    simp [hydrate, needsHydrate, writeThrough, kvCommitGen, s3UploadAndHeadVerify, RepoInvariant, hkv_lt]

-- ── Theorem 4: Direct EndpointAddress.NodeName DNS Resolution (Zero Race) ──

/-- Single pod entry in an atomic Kubernetes Endpoints snapshot. -/
structure EndpointAddress where
  ip : Nat
  nodeName : Nat
  ready : Bool
  deriving DecidableEq, Repr

/-- Atomic Kubernetes Endpoints snapshot at resourceVersion `rv`. -/
structure EndpointsSnapshot where
  rv : Nat
  addresses : List EndpointAddress
  deriving DecidableEq, Repr

/-- Pure direct resolution using `EndpointAddress.NodeName` directly on the
    atomic Endpoints snapshot (no pod-label indirection or sidecar mutation). -/
def resolveByNodeName (snap : EndpointsSnapshot) (targetNode : Nat) : Option Nat :=
  (snap.addresses.find? (fun ep => ep.ready && ep.nodeName == targetNode)).map EndpointAddress.ip

/-- Convergence lag (in reconciliation ticks / resource versions) between the atomic
    Endpoints commit `commitRv` and the resource version `visibleRv` at which DNS
    routing observes the new active writer pod IP. -/
def convergenceLag (commitRv visibleRv : Nat) : Nat :=
  visibleRv - commitRv

/-- Direct `EndpointAddress.NodeName` resolution observes the target pod IP at the
    exact atomic Endpoints snapshot `snap.rv` (`lag = 0`). -/
def directResolutionLag (snap : EndpointsSnapshot) : Nat :=
  convergenceLag snap.rv snap.rv

/-- Asynchronous sidecar label-controller requires watching the Endpoints/lease event
    (`watchDelay ≥ 1`) and patching pod labels (`patchDelay`), converging at
    `snap.rv + watchDelay + patchDelay`. -/
def sidecarLabelerLag (snap : EndpointsSnapshot) (watchDelay patchDelay : Nat) : Nat :=
  convergenceLag snap.rv (snap.rv + watchDelay + patchDelay)

private theorem find?_unique_match {α : Type} (p : α → Bool) (xs : List α) (x : α)
    (hx_mem : x ∈ xs) (hx_p : p x = true)
    (h_uniq : ∀ y ∈ xs, p y = true → y = x) :
    xs.find? p = some x := by
  induction xs with
  | nil => cases hx_mem
  | cons hd tl ih =>
    cases hp : p hd with
    | true =>
      have heq : hd = x := h_uniq hd (List.Mem.head tl) hp
      simp only [List.find?_cons, hp]
      rw [heq]
    | false =>
      have hne : x ≠ hd := by
        intro heq
        rw [heq] at hx_p
        rw [hp] at hx_p
        cases hx_p
      have hxtl : x ∈ tl := by
        cases hx_mem with
        | head => exact absurd rfl hne
        | tail _ h => exact h
      simp only [List.find?_cons, hp]
      exact ih hxtl (fun y hy hpy => h_uniq y (List.Mem.tail hd hy) hpy)

/-- **Theorem 4 (`nodename_dns_zero_race`):**
    Direct `EndpointAddress.NodeName` resolution computes the target pod IP as a
    pure deterministic function of the atomic Kubernetes Endpoints snapshot:
    1. Whenever `snap` contains a unique ready endpoint `ep` scheduled on `targetNode`,
       `resolveByNodeName snap targetNode = some ep.ip`;
    2. Its convergence lag relative to the atomic Endpoints commit is identically `0`; and
    3. For any asynchronous sidecar label-controller with `watchDelay ≥ 1`, direct
       resolution strictly eliminates its convergence race window (`0 < sidecarLag`). -/
theorem nodename_dns_zero_race
    (snap : EndpointsSnapshot) (targetNode watchDelay patchDelay : Nat)
    (ep : EndpointAddress)
    (h_mem : ep ∈ snap.addresses)
    (h_ready : ep.ready = true)
    (h_node : ep.nodeName = targetNode)
    (h_uniq : ∀ other ∈ snap.addresses,
      other.ready = true → other.nodeName = targetNode → other = ep)
    (h_watch : watchDelay ≥ 1) :
    resolveByNodeName snap targetNode = some ep.ip ∧
    directResolutionLag snap = 0 ∧
    directResolutionLag snap < sidecarLabelerLag snap watchDelay patchDelay := by
  have hp_ep : (ep.ready && ep.nodeName == targetNode) = true := by
    simp [h_ready, h_node]
  have huniq_p : ∀ y ∈ snap.addresses, (y.ready && y.nodeName == targetNode) = true → y = ep := by
    intro y hy hpy
    simp only [Bool.and_eq_true, beq_iff_eq] at hpy
    exact h_uniq y hy hpy.1 hpy.2
  have hfind : snap.addresses.find? (fun e => e.ready && e.nodeName == targetNode) = some ep :=
    find?_unique_match (fun e => e.ready && e.nodeName == targetNode) snap.addresses ep
      h_mem hp_ep huniq_p
  refine ⟨?_, ?_, ?_⟩
  · simp [resolveByNodeName, hfind]
  · simp [directResolutionLag, convergenceLag]
  · simp only [directResolutionLag, sidecarLabelerLag, convergenceLag]
    omega

-- ── Theorem 5: Zero OCI Bootstrap Deadlock Under Node Rotation ──

/-- Surviving cluster nodes that retain the locally pinned forge OCI image. -/
def livePinnedProviders (univ restarting : List Nat) (pinned : Nat → Bool) : List Nat :=
  (liveNodes univ restarting).filter pinned

/-- **Theorem (general OCI bootstrap liveness):**
    In any `N`-node cluster where every node locally pins the forge OCI image and
    at most `f` nodes restart simultaneously with `N ≥ Q + f` and `2 * Q > N`,
    at least `Q` surviving nodes form a majority quorum AND retain the pinned image,
    guaranteeing a live OCI provider for any restarting node. -/
theorem oci_bootstrap_liveness_general
    (univ restarting : NodeSet) (Q f : Nat) (pinned : Nat → Bool)
    (h_all_pinned : ∀ x ∈ univ.nodes, pinned x = true)
    (h_f_sub : ∀ x ∈ restarting.nodes, x ∈ univ.nodes)
    (h_f_le : restarting.nodes.length ≤ f)
    (h_n_ge : univ.nodes.length ≥ Q + f)
    (h_q_pos : Q ≥ 1)
    (h_q_maj : 2 * Q > univ.nodes.length) :
    (liveNodes univ.nodes restarting.nodes).length ≥ Q ∧
    2 * (liveNodes univ.nodes restarting.nodes).length > univ.nodes.length ∧
    (livePinnedProviders univ.nodes restarting.nodes pinned).length ≥ Q ∧
    (∃ provider, provider ∈ univ.nodes ∧ provider ∉ restarting.nodes ∧ pinned provider = true) := by
  have hexact := live_nodes_exact_count univ restarting h_f_sub
  have hlive_ge : (liveNodes univ.nodes restarting.nodes).length ≥ Q := by omega
  have hlive_maj : 2 * (liveNodes univ.nodes restarting.nodes).length > univ.nodes.length := by omega
  have hall_live_pinned : ∀ x ∈ liveNodes univ.nodes restarting.nodes, pinned x = true := by
    intro x hx
    exact h_all_pinned x (List.mem_filter.mp hx).1
  have hprov_eq :
      livePinnedProviders univ.nodes restarting.nodes pinned =
      liveNodes univ.nodes restarting.nodes :=
    filter_eq_self_of_all pinned (liveNodes univ.nodes restarting.nodes) hall_live_pinned
  have hprov_ge : (livePinnedProviders univ.nodes restarting.nodes pinned).length ≥ Q := by
    rw [hprov_eq]
    exact hlive_ge
  have hexists :
      ∃ provider, provider ∈ univ.nodes ∧ provider ∉ restarting.nodes ∧ pinned provider = true := by
    cases hl : liveNodes univ.nodes restarting.nodes with
    | nil => simp [hl] at hlive_ge; omega
    | cons p rest =>
      have hmem : p ∈ liveNodes univ.nodes restarting.nodes := by
        rw [hl]; exact List.Mem.head rest
      have hp := List.mem_filter.mp hmem
      have hnotr : p ∉ restarting.nodes := by
        intro hpr
        have hcont : restarting.nodes.contains p = true :=
          (contains_iff_mem restarting.nodes p).mpr hpr
        have hb := hp.2
        rw [hcont] at hb
        cases hb
      exact ⟨p, hp.1, hnotr, h_all_pinned p hp.1⟩
  exact ⟨hlive_ge, hlive_maj, hprov_ge, hexists⟩

/-- **Theorem 5 (`zero_oci_bootstrap_deadlock`):**
    On the canonical 3-node Quasar HA Grid (`N = 3, Q = 2`), when all 3 nodes pin
    the forge image locally and any `f = 1` node restarts/rotates:
    1. Exactly `N - f = 2 ≥ Q` surviving nodes remain live, forming a strict majority
       Quasar quorum able to elect an active writer;
    2. Both surviving nodes retain the pinned forge OCI image (`|providers| = 2`); and
    3. The restarting node is guaranteed a distinct live OCI provider serving pulls
       (zero bootstrap deadlock). -/
theorem zero_oci_bootstrap_deadlock
    (univ restarting : NodeSet) (pinned : Nat → Bool)
    (hN : univ.nodes.length = 3)
    (hF : restarting.nodes.length = 1)
    (hF_sub : ∀ x ∈ restarting.nodes, x ∈ univ.nodes)
    (h_all_pinned : ∀ x ∈ univ.nodes, pinned x = true) :
    (liveNodes univ.nodes restarting.nodes).length = 2 ∧
    2 * (liveNodes univ.nodes restarting.nodes).length > univ.nodes.length ∧
    (livePinnedProviders univ.nodes restarting.nodes pinned).length = 2 ∧
    (∃ provider, provider ∈ univ.nodes ∧ provider ∉ restarting.nodes ∧ pinned provider = true) := by
  have ⟨_, hmaj, _, hexists⟩ :=
    oci_bootstrap_liveness_general univ restarting 2 1 pinned
      h_all_pinned hF_sub (by omega) (by omega) (by omega) (by omega)
  have hexact := live_nodes_exact_count univ restarting hF_sub
  have hlive_eq : (liveNodes univ.nodes restarting.nodes).length = 2 := by omega
  have hall_live_pinned : ∀ x ∈ liveNodes univ.nodes restarting.nodes, pinned x = true := by
    intro x hx
    exact h_all_pinned x (List.mem_filter.mp hx).1
  have hprov_eq :
      livePinnedProviders univ.nodes restarting.nodes pinned =
      liveNodes univ.nodes restarting.nodes :=
    filter_eq_self_of_all pinned (liveNodes univ.nodes restarting.nodes) hall_live_pinned
  refine ⟨hlive_eq, hmaj, ?_, hexists⟩
  rw [hprov_eq]
  exact hlive_eq

end Platform.HAGrid
