/-
  Federated Agent Consensus — Byzantine Fault Tolerance

  Formalizes Byzantine fault-tolerant quorum intersection and agreement
  for federated multi-agent decision making under `3f < n`:
  - Pigeonhole quorum intersection over arbitrary finite validator universes
  - Honest-node intersection guarantee when `|Q1| + |Q2| > n + f`
  - Safety (agreement): two distinct proposals cannot both collect `2f + 1`
    quorum certificates in the same round without an honest validator equivocating
  - Liveness readiness: honest nodes alone form a valid `2f + 1` quorum when `n ≥ 3f + 1`
-/

namespace Agent.Consensus

/-- Self-contained `contains` iff `Mem` for `DecidableEq` types. -/
private theorem contains_iff_mem {α : Type} [DecidableEq α] (xs : List α) (x : α) :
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

private theorem nodup_filter {α : Type} (p : α → Bool) : ∀ (xs : List α),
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

private theorem nodup_append_disj {α : Type} : ∀ (a b : List α),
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

private theorem filter_split_length {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    cases hp : p hd <;> simp [List.filter, hp] <;> omega

/-- Counting bound: if every element of `a` (duplicate-free) is in `u`, then `a.length ≤ u.length`. -/
private theorem nodup_subset_length {α : Type} [DecidableEq α] :
    ∀ (a u : List α), a.Nodup → (∀ x ∈ a, x ∈ u) → a.length ≤ u.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, u, hnd, hsub => by
    have hx_in_u : x ∈ u := hsub x (List.Mem.head xs)
    have ⟨hx_not_xs, hnd_xs⟩ := List.nodup_cons.mp hnd
    have hsub' : ∀ y ∈ xs, y ∈ u.erase x := by
      intro y hy
      have hyu : y ∈ u := hsub y (List.Mem.tail x hy)
      have hyne : y ≠ x := fun heq => hx_not_xs (heq ▸ hy)
      exact (List.mem_erase_of_ne hyne).mpr hyu
    have ih := nodup_subset_length xs (u.erase x) hnd_xs hsub'
    have hlen : (u.erase x).length = u.length - 1 := List.length_erase_of_mem hx_in_u
    have hpos : 0 < u.length := List.length_pos_of_mem hx_in_u
    simp only [List.length_cons]
    omega

/-- Counting inclusion-exclusion bound for two duplicate-free subsets of a finite universe:
    `a.length + b.length ≤ u.length + (a ∩ b).length`. -/
theorem quorum_intersection_count {α : Type} [DecidableEq α]
    (u a b : List α)
    (ha_nd : a.Nodup) (hb_nd : b.Nodup)
    (ha_sub : ∀ x ∈ a, x ∈ u) (hb_sub : ∀ x ∈ b, x ∈ u) :
    a.length + b.length ≤ u.length + (a.filter (fun x => b.contains x)).length := by
  let aOnly := a.filter (fun x => !b.contains x)
  let aInter := a.filter (fun x => b.contains x)
  have hsplit : aInter.length + aOnly.length = a.length :=
    filter_split_length (fun x => b.contains x) a
  have haOnly_nd : aOnly.Nodup := nodup_filter _ a ha_nd
  have hdisj : ∀ x ∈ aOnly, x ∉ b := by
    intro x hx hxb
    have hfilt := (List.mem_filter.mp hx).2
    have hcont : b.contains x = true := (contains_iff_mem b x).mpr hxb
    rw [hcont] at hfilt
    cases hfilt
  have hunion_nd : (aOnly ++ b).Nodup := nodup_append_disj aOnly b haOnly_nd hb_nd hdisj
  have hunion_sub : ∀ x ∈ (aOnly ++ b), x ∈ u := by
    intro x hx
    cases List.mem_append.mp hx with
    | inl h1 => exact ha_sub x (List.mem_filter.mp h1).1
    | inr h2 => exact hb_sub x h2
  have hlen : (aOnly ++ b).length ≤ u.length :=
    nodup_subset_length (aOnly ++ b) u hunion_nd hunion_sub
  rw [List.length_append] at hlen
  change a.length + b.length ≤ u.length + aInter.length
  omega

/-- **Theorem (strict quorum intersection):** any two duplicate-free quorums `q1`, `q2`
    of a validator universe `u` with `|q1| + |q2| > |u|` share at least one validator. -/
theorem quorum_intersection_nonempty {α : Type} [DecidableEq α]
    (u q1 q2 : List α)
    (h1_nd : q1.Nodup) (h2_nd : q2.Nodup)
    (h1_sub : ∀ x ∈ q1, x ∈ u) (h2_sub : ∀ x ∈ q2, x ∈ u)
    (hgt : q1.length + q2.length > u.length) :
    ∃ v, v ∈ q1 ∧ v ∈ q2 := by
  have hcnt := quorum_intersection_count u q1 q2 h1_nd h2_nd h1_sub h2_sub
  have hpos : 0 < (q1.filter (fun x => q2.contains x)).length := by omega
  cases hfilt : q1.filter (fun x => q2.contains x) with
  | nil => rw [hfilt] at hpos; cases hpos
  | cons v rest =>
    have hmem : v ∈ q1.filter (fun x => q2.contains x) := by rw [hfilt]; exact List.Mem.head rest
    have hp := List.mem_filter.mp hmem
    exact ⟨v, hp.1, (contains_iff_mem q2 v).mp hp.2⟩

/-- **Theorem (Byzantine-resilient honest intersection):**
    If `|q1| + |q2| > |u| + |byz|`, then `q1 ∩ q2` contains at least one
    honest validator `v ∉ byz`. -/
theorem honest_quorum_intersection {α : Type} [DecidableEq α]
    (u q1 q2 byz : List α)
    (h1_nd : q1.Nodup) (h2_nd : q2.Nodup)
    (h1_sub : ∀ x ∈ q1, x ∈ u) (h2_sub : ∀ x ∈ q2, x ∈ u)
    (hgt : q1.length + q2.length > u.length + byz.length) :
    ∃ v, v ∈ q1 ∧ v ∈ q2 ∧ v ∉ byz := by
  let inter := q1.filter (fun x => q2.contains x)
  have hcnt : q1.length + q2.length ≤ u.length + inter.length :=
    quorum_intersection_count u q1 q2 h1_nd h2_nd h1_sub h2_sub
  have hinter_gt : inter.length > byz.length := by omega
  have hinter_nd : inter.Nodup := nodup_filter _ q1 h1_nd
  let honestInter := inter.filter (fun x => !byz.contains x)
  let byzInter := inter.filter (fun x => byz.contains x)
  have hsplit : byzInter.length + honestInter.length = inter.length :=
    filter_split_length (fun x => byz.contains x) inter
  have hbyz_sub : ∀ x ∈ byzInter, x ∈ byz := by
    intro x hx
    exact (contains_iff_mem byz x).mp (List.mem_filter.mp hx).2
  have hbyz_le : byzInter.length ≤ byz.length :=
    nodup_subset_length byzInter byz (nodup_filter _ inter hinter_nd) hbyz_sub
  have hhonest_pos : 0 < honestInter.length := by omega
  cases hh : honestInter with
  | nil => simp [hh] at hhonest_pos
  | cons v rest =>
    have hmem : v ∈ honestInter := by rw [hh]; exact List.Mem.head rest
    have hp := List.mem_filter.mp hmem
    have hp1 := List.mem_filter.mp hp.1
    have hq2 : v ∈ q2 := (contains_iff_mem q2 v).mp hp1.2
    have hnotbyz : v ∉ byz := by
      intro hvb
      have hcont : byz.contains v = true := (contains_iff_mem byz v).mpr hvb
      have hb := hp.2
      rw [hcont] at hb
      cases hb
    exact ⟨v, hp1.1, hq2, hnotbyz⟩

/-- A quorum certificate for proposal `value` in a given `round`. -/
structure QuorumCert where
  round : Nat
  value : Nat
  signers : List Nat
  signersNodup : signers.Nodup

/-- **Theorem (BFT Agreement / Safety under `3f < n`):**
    If two quorum certificates for the same round each hold at least `2f + 1`
    valid signatures from a validator set `u` of size `n = u.length ≤ 3f + 1`
    with `|byz| ≤ f`, and no honest validator signs two distinct values in the
    same round, then both certificates MUST agree on the same value. -/
theorem bft_agreement_safety
    (u byz : List Nat) (f : Nat)
    (qc1 qc2 : QuorumCert)
    (h_same_round : qc1.round = qc2.round)
    (h_n : u.length ≤ 3 * f + 1)
    (h_byz : byz.length ≤ f)
    (h1_sub : ∀ x ∈ qc1.signers, x ∈ u)
    (h2_sub : ∀ x ∈ qc2.signers, x ∈ u)
    (h1_size : qc1.signers.length ≥ 2 * f + 1)
    (h2_size : qc2.signers.length ≥ 2 * f + 1)
    (h_honest_no_equiv : ∀ v, v ∉ byz → v ∈ qc1.signers → v ∈ qc2.signers →
      qc1.round = qc2.round → qc1.value = qc2.value) :
    qc1.value = qc2.value := by
  have hgt : qc1.signers.length + qc2.signers.length > u.length + byz.length := by omega
  have ⟨v, hv1, hv2, hhonest⟩ :=
    honest_quorum_intersection u qc1.signers qc2.signers byz
      qc1.signersNodup qc2.signersNodup h1_sub h2_sub hgt
  exact h_honest_no_equiv v hhonest hv1 hv2 h_same_round

/-- **Theorem (BFT Liveness Quorum Readiness):**
    When `n ≥ 3f + 1` and at most `f` validators are Byzantine, the honest
    subset of `u` has at least `2f + 1` validators, sufficient to form a
    quorum without any Byzantine cooperation. -/
theorem honest_quorum_available
    (u byz : List Nat) (f : Nat)
    (hu_nd : u.Nodup)
    (h_n : u.length ≥ 3 * f + 1)
    (h_byz : byz.length ≤ f) :
    (u.filter (fun x => !byz.contains x)).length ≥ 2 * f + 1 := by
  have hsplit := filter_split_length (fun x => byz.contains x) u
  have hbyz_sub : ∀ x ∈ u.filter (fun x => byz.contains x), x ∈ byz := by
    intro x hx
    exact (contains_iff_mem byz x).mp (List.mem_filter.mp hx).2
  have hbyz_le : (u.filter (fun x => byz.contains x)).length ≤ byz.length :=
    nodup_subset_length _ byz (nodup_filter _ u hu_nd) hbyz_sub
  omega

end Agent.Consensus
