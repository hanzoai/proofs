/-
  Satori.Packet — exact criteria for objects defined in `Satori.ArtificialSociety`.

  1. Tiered packet: when bootstrapping reaches a state, when it unlocks a
     payload, and why a miss on the canonical state locks every later tier.
  2. Lenses with a round-trip law: validity is then transported in both
     directions.
  3. Two agents: the condition under which combining them derives nothing that
     the two do not already derive separately.

  Lean 4 core only.
-/
import Satori.ArtificialSociety

namespace Satori.Packet

open Satori.ArtificialSociety

universe u v w

/-! ## 1. Tiered packet -/

section Tiered

variable {State : Type u} {Key : Type v} {Payload : Type w}

/-- A successful step used a key that is not different from the expected one.
    The conclusion is doubly negated so that no decidability of keys is needed. -/
private theorem step_some_not_not
    (pkt : StratifiedPacket State Key Payload)
    (solve : Nat → State → Option Key) (i : Nat) (st : State)
    (r : Payload × State) (h : stepBootstrap pkt solve i (some st) = some r) :
    ¬¬ (solve i st = some (pkt.expectedKey i st) ∧
        r = (pkt.semanticPayload (i + 1),
             pkt.nextState st (pkt.semanticPayload (i + 1)))) := by
  intro hn
  cases hKey : solve i st with
  | none =>
    simp only [stepBootstrap, hKey, pkt.decode_none] at h
    cases h
  | some k =>
    have hk : ¬ k ≠ pkt.expectedKey i st := by
      intro hne
      simp only [stepBootstrap, hKey, pkt.decode_mismatch i st k hne] at h
      cases h
    apply hk
    intro he
    subst he
    simp only [stepBootstrap, hKey, pkt.decode_match] at h
    exact hn ⟨hKey, (Option.some.inj h).symm⟩

/-- A step that succeeds had a state to start from. -/
private theorem step_some_input
    (pkt : StratifiedPacket State Key Payload)
    (solve : Nat → State → Option Key) (i : Nat) (o : Option State)
    (r : Payload × State) (h : stepBootstrap pkt solve i o = some r) :
    ∃ st, o = some st := by
  cases o with
  | none => cases h
  | some st => exact ⟨st, rfl⟩

/-- The state after `n + 1` tiers is the second component of a successful step. -/
private theorem state_succ_some
    (pkt : StratifiedPacket State Key Payload)
    (solve : Nat → State → Option Key) (n : Nat) (st : State)
    (h : bootstrapState pkt solve (n + 1) = some st) :
    ∃ pay, stepBootstrap pkt solve n (bootstrapState pkt solve n) = some (pay, st) := by
  cases hs : stepBootstrap pkt solve n (bootstrapState pkt solve n) with
  | none =>
    simp only [bootstrapState, hs] at h
    cases h
  | some r =>
    cases r with
    | mk pay st' =>
      simp only [bootstrapState, hs] at h
      cases h
      exact ⟨pay, rfl⟩

/-- Doubly negated form of the forward direction of `bootstrap_state_iff`. -/
private theorem state_some_not_not
    (pkt : StratifiedPacket State Key Payload)
    (solve : Nat → State → Option Key) (n : Nat) :
    ∀ st, bootstrapState pkt solve n = some st →
      ¬¬ (st = canonicalState pkt n ∧
          ∀ k, k < n →
            solve k (canonicalState pkt k)
              = some (pkt.expectedKey k (canonicalState pkt k))) := by
  induction n with
  | zero =>
    intro st h hn
    exact hn ⟨(Option.some.inj h).symm, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ m ih =>
    intro st h hn
    obtain ⟨pay, hs⟩ := state_succ_some pkt solve m st h
    obtain ⟨st0, h0⟩ := step_some_input pkt solve m _ _ hs
    rw [h0] at hs
    apply ih st0 h0
    intro ⟨hst0, hprev⟩
    apply step_some_not_not pkt solve m st0 _ hs
    intro ⟨hkey, hr⟩
    subst hst0
    apply hn
    refine ⟨congrArg Prod.snd hr, ?_⟩
    intro k hk
    cases Nat.lt_succ_iff_lt_or_eq.mp hk with
    | inl hlt => exact hprev k hlt
    | inr heq =>
      subst heq
      exact hkey

/-- For a stratified packet with decidable keys, any solver `solve`, any tier
    count `n` and any state `st`: bootstrapping `n` tiers returns `some st`
    if and only if `st` is the canonical state at `n` and, for every `k < n`,
    the solver returns the expected key on the canonical state at `k`. -/
theorem bootstrap_state_iff [DecidableEq Key]
    (pkt : StratifiedPacket State Key Payload)
    (solve : Nat → State → Option Key) (n : Nat) (st : State) :
    bootstrapState pkt solve n = some st ↔
      st = canonicalState pkt n ∧
      ∀ k, k < n →
        solve k (canonicalState pkt k)
          = some (pkt.expectedKey k (canonicalState pkt k)) := by
  constructor
  · intro h
    have hnn := state_some_not_not pkt solve n st h
    have hall : ∀ k, k < n →
        solve k (canonicalState pkt k)
          = some (pkt.expectedKey k (canonicalState pkt k)) := by
      intro k hk
      cases hKey : solve k (canonicalState pkt k) with
      | none =>
        exact False.elim (hnn (fun hc => by
          have := hc.2 k hk
          rw [hKey] at this
          cases this))
      | some key =>
        by_cases he : key = pkt.expectedKey k (canonicalState pkt k)
        · rw [he]
        · exact False.elim (hnn (fun hc => by
            have := hc.2 k hk
            rw [hKey] at this
            exact he (Option.some.inj this)))
    have hc := bootstrap_state_induction pkt solve n hall
    rw [h] at hc
    exact ⟨Option.some.inj hc, hall⟩
  · intro ⟨hst, hall⟩
    rw [hst]
    exact bootstrap_state_induction pkt solve n hall

/-- A payload is unlocked at `n` exactly when a step from the state at `n`
    succeeds with that payload. -/
private theorem unlock_some_step
    (pkt : StratifiedPacket State Key Payload)
    (solve : Nat → State → Option Key) (n : Nat) (p : Payload)
    (h : unlockNextPayload pkt solve n = some p) :
    ∃ st st', bootstrapState pkt solve n = some st ∧
      stepBootstrap pkt solve n (some st) = some (p, st') := by
  cases hs : stepBootstrap pkt solve n (bootstrapState pkt solve n) with
  | none =>
    simp only [unlockNextPayload, hs] at h
    cases h
  | some r =>
    cases r with
    | mk pay st' =>
      simp only [unlockNextPayload, hs] at h
      cases h
      obtain ⟨st, h0⟩ := step_some_input pkt solve n _ _ hs
      rw [h0] at hs
      exact ⟨st, st', h0, hs⟩

/-- For a stratified packet with decidable keys, any solver `solve`, any `n`
    and any payload `p`: `unlockNextPayload` at `n` returns `some p` if and only
    if `p` is the semantic payload of tier `n + 1` and, for every `k ≤ n`, the
    solver returns the expected key on the canonical state at `k`. -/
theorem unlock_iff [DecidableEq Key]
    (pkt : StratifiedPacket State Key Payload)
    (solve : Nat → State → Option Key) (n : Nat) (p : Payload) :
    unlockNextPayload pkt solve n = some p ↔
      p = pkt.semanticPayload (n + 1) ∧
      ∀ k, k ≤ n →
        solve k (canonicalState pkt k)
          = some (pkt.expectedKey k (canonicalState pkt k)) := by
  constructor
  · intro h
    obtain ⟨st, st', h0, hs⟩ := unlock_some_step pkt solve n p h
    obtain ⟨hst, hprev⟩ := (bootstrap_state_iff pkt solve n st).mp h0
    have h1 : bootstrapState pkt solve (n + 1) = some st' := by
      simp only [bootstrapState, h0, hs]
    have hall : ∀ k, k ≤ n →
        solve k (canonicalState pkt k)
          = some (pkt.expectedKey k (canonicalState pkt k)) :=
      fun k hk =>
        ((bootstrap_state_iff pkt solve (n + 1) st').mp h1).2 k (Nat.lt_succ_of_le hk)
    have hc := (stratified_bootstrap_soundness pkt solve n hall).1
    rw [h] at hc
    exact ⟨Option.some.inj hc, hall⟩
  · intro ⟨hp, hall⟩
    rw [hp]
    exact (stratified_bootstrap_soundness pkt solve n hall).1

/-- For any stratified packet (no decidability assumed), solver and `n`: if the
    solver does not return the expected key on the canonical state at `n`, then
    `unlockNextPayload` returns `none` at every tier `n + d`. Nothing is assumed
    about the solver on any other state. -/
theorem locked_of_canonical_miss
    (pkt : StratifiedPacket State Key Payload)
    (solve : Nat → State → Option Key) (n : Nat)
    (hMiss : solve n (canonicalState pkt n)
      ≠ some (pkt.expectedKey n (canonicalState pkt n))) :
    ∀ d, unlockNextPayload pkt solve (n + d) = none := by
  intro d
  cases hu : unlockNextPayload pkt solve (n + d) with
  | none => rfl
  | some p =>
    apply False.elim
    obtain ⟨st, st', h0, hs⟩ := unlock_some_step pkt solve (n + d) p hu
    have h1 : bootstrapState pkt solve (n + d + 1) = some st' := by
      simp only [bootstrapState, h0, hs]
    apply state_some_not_not pkt solve (n + d + 1) st' h1
    intro ⟨_, hall⟩
    exact hMiss (hall n (Nat.lt_succ_of_le (Nat.le_add_right n d)))

end Tiered

/-! ## 2. Lenses with a round-trip law -/

/-- Let `lens` be a lens from `EA` to `EB` such that back-translating the image
    of any proposition `p` of `EA` returns `p`. Then `p` is valid in `EA` if and
    only if its image is valid in `EB`. -/
theorem roundtrip_valid_iff
    {EA : EpistemicFramework.{u}} {EB : EpistemicFramework.{v}}
    (lens : EpistemicLens EA EB)
    (roundtrip : ∀ p, lens.backTranslate (lens.inhabit p) = p)
    (p : EA.PropType) :
    EA.Valid p ↔ EB.Valid (lens.inhabit p) := by
  constructor
  · exact lens.preservesValid p
  · intro h
    have hb := lens.reflectsValid (lens.inhabit p) h
    rw [roundtrip p] at hb
    exact hb

/-- The identity lens on any framework satisfies the round-trip law. -/
theorem lens_id_roundtrip (EA : EpistemicFramework.{u}) (p : EA.PropType) :
    (lensId EA).backTranslate ((lensId EA).inhabit p) = p := rfl

/-- If two composable lenses each satisfy the round-trip law, so does their
    composite. -/
theorem lens_compose_roundtrip
    {EA : EpistemicFramework.{u}} {EB : EpistemicFramework.{v}}
    {EC : EpistemicFramework.{w}}
    (L1 : EpistemicLens EA EB) (L2 : EpistemicLens EB EC)
    (h1 : ∀ p, L1.backTranslate (L1.inhabit p) = p)
    (h2 : ∀ q, L2.backTranslate (L2.inhabit q) = q)
    (p : EA.PropType) :
    (lensCompose L1 L2).backTranslate ((lensCompose L1 L2).inhabit p) = p := by
  show L1.backTranslate (L2.backTranslate (L2.inhabit (L1.inhabit p))) = p
  rw [h2, h1]

/-- The round-trip hypothesis of `roundtrip_valid_iff` cannot be dropped: there
    are a framework, a lens from it to itself and a proposition `p` such that the
    image of `p` is valid while `p` is not. -/
theorem lens_without_roundtrip_counterexample :
    ∃ (E : EpistemicFramework.{0}) (lens : EpistemicLens E E) (p : E.PropType),
      E.Valid (lens.inhabit p) ∧ ¬ E.Valid p := by
  let E : EpistemicFramework.{0} :=
    { PropType := Bool
      Valid := fun b => b = true
      Derivable := fun b => b = true
      sound := fun _ h => h }
  let lens : EpistemicLens E E :=
    { inhabit := fun _ => true
      backTranslate := fun _ => true
      preservesValid := fun _ _ => rfl
      reflectsValid := fun _ _ => rfl }
  exact ⟨E, lens, false, rfl, Bool.false_ne_true⟩

/-! ## 3. When combining two agents adds nothing -/

/-- For any agents `A` and `B`, write `U x` for "`A` derives `x` or `B` derives
    `x`". The composed society derives exactly the atoms satisfying `U` if and
    only if `U` is closed under every rule of `A` and of `B`: for each rule
    `(a, b)` in either list, `U a` implies `U b`. -/
theorem collective_gain_iff (A B : EpistemicAgent) :
    (∀ x, Derives (SocietyCompose A B) x ↔ Derives A x ∨ Derives B x) ↔
      (∀ a b, (a, b) ∈ A.rules ++ B.rules →
        Derives A a ∨ Derives B a → Derives A b ∨ Derives B b) := by
  have hUp : ∀ x, Derives A x ∨ Derives B x → Derives (SocietyCompose A B) x := by
    intro x hx
    cases hx with
    | inl h => exact (society_compose_preserves_individual A B x).1 h
    | inr h => exact (society_compose_preserves_individual A B x).2 h
  constructor
  · intro h a b hr ha
    exact (h b).mp (Derives.mp a b hr (hUp a ha))
  · intro hClosed x
    constructor
    · intro hx
      induction hx with
      | ax a h =>
        cases List.mem_append.mp h with
        | inl hA => exact Or.inl (Derives.ax a hA)
        | inr hB => exact Or.inr (Derives.ax a hB)
      | mp a b hr _ ih => exact hClosed a b hr ih
    · exact hUp x

/-- Combining any agent with itself derives exactly what that agent derives, so
    the closure condition of `collective_gain_iff` is satisfiable. -/
theorem self_compose_adds_nothing (A : EpistemicAgent) (x : Atom) :
    Derives (SocietyCompose A A) x ↔ Derives A x ∨ Derives A x := by
  refine (collective_gain_iff A A).mpr ?_ x
  intro a b hr ha
  have hrA : (a, b) ∈ A.rules := by
    cases List.mem_append.mp hr with
    | inl h => exact h
    | inr h => exact h
  have hA : Derives A a := by
    cases ha with
    | inl h => exact h
    | inr h => exact h
  exact Or.inl (Derives.mp a b hrA hA)

/-- For `AgentFormalist` and `AgentGeometer` the closure condition fails at the
    rule `Q → R`: it is among the combined rules, `Q` is derived by one of the
    two agents alone, and `R` is derived by neither alone. -/
theorem formalist_geometer_failing_rule :
    (Atom.Q, Atom.R) ∈ AgentFormalist.rules ++ AgentGeometer.rules ∧
    (Derives AgentFormalist Atom.Q ∨ Derives AgentGeometer Atom.Q) ∧
    ¬ (Derives AgentFormalist Atom.R ∨ Derives AgentGeometer Atom.R) := by
  refine ⟨by decide, Or.inl ?_, ?_⟩
  · exact Derives.mp Atom.P Atom.Q (by decide) (Derives.ax Atom.P (by decide))
  · intro h
    cases h with
    | inl h => exact formalist_cannot_derive_R h
    | inr h => exact geometer_cannot_derive_R h

/-- The society of `AgentFormalist` and `AgentGeometer` does not derive exactly
    the union of what the two derive separately. -/
theorem formalist_geometer_collective_gain :
    ¬ ∀ x, Derives (SocietyCompose AgentFormalist AgentGeometer) x ↔
      Derives AgentFormalist x ∨ Derives AgentGeometer x := by
  intro h
  obtain ⟨hr, hQ, hR⟩ := formalist_geometer_failing_rule
  exact hR ((collective_gain_iff _ _).mp h Atom.Q Atom.R hr hQ)

/-! ## 4. The concrete integer packet -/

/-- `unlock_iff` for `concreteBootstrapPacket`: payload `p` is unlocked at `n`
    if and only if `p = 11 (n + 1) + 5` and, for every `k ≤ n`, the solver
    returns `s_k + 3 (k + 1)` on the canonical state `s_k`. -/
theorem concrete_unlock_iff
    (solve : Nat → Int → Option Int) (n : Nat) (p : Int) :
    unlockNextPayload concreteBootstrapPacket solve n = some p ↔
      p = Int.ofNat (n + 1) * 11 + 5 ∧
      ∀ k, k ≤ n →
        solve k (canonicalState concreteBootstrapPacket k)
          = some (canonicalState concreteBootstrapPacket k + (Int.ofNat k + 1) * 3) :=
  unlock_iff (Key := Int) concreteBootstrapPacket solve n p

/-- `locked_of_canonical_miss` for `concreteBootstrapPacket`: if the solver does
    not return `s_n + 3 (n + 1)` on the canonical state `s_n`, then nothing is
    unlocked at any tier `n + d`. -/
theorem concrete_locked_of_canonical_miss
    (solve : Nat → Int → Option Int) (n : Nat)
    (hMiss : solve n (canonicalState concreteBootstrapPacket n)
      ≠ some (canonicalState concreteBootstrapPacket n + (Int.ofNat n + 1) * 3)) :
    ∀ d, unlockNextPayload concreteBootstrapPacket solve (n + d) = none :=
  locked_of_canonical_miss (Key := Int) concreteBootstrapPacket solve n hMiss

/-- The hypothesis of `locked_of_canonical_miss` is strictly weaker than
    "the solver misses at tier `n` on every state": for `concreteBootstrapPacket`
    and `n = 1` there is a solver that misses on the canonical state, returns the
    expected key on some other state, and unlocks nothing at any tier `1 + d`. -/
theorem concrete_canonical_miss_only :
    ∃ solve : Nat → Int → Option Int,
      solve 1 (canonicalState concreteBootstrapPacket 1)
        ≠ some (concreteBootstrapPacket.expectedKey 1
            (canonicalState concreteBootstrapPacket 1)) ∧
      ¬ (∀ st, solve 1 st ≠ some (concreteBootstrapPacket.expectedKey 1 st)) ∧
      ∀ d, unlockNextPayload concreteBootstrapPacket solve (1 + d) = none := by
  let solve : Nat → Int → Option Int :=
    fun i st => if st = 23 then none
      else some (concreteBootstrapPacket.expectedKey i st)
  have hMiss : solve 1 (canonicalState concreteBootstrapPacket 1)
      ≠ some (concreteBootstrapPacket.expectedKey 1
          (canonicalState concreteBootstrapPacket 1)) := by decide
  refine ⟨solve, hMiss, ?_, ?_⟩
  · intro h
    exact h 0 (by decide)
  · exact locked_of_canonical_miss (Key := Int) concreteBootstrapPacket solve 1 hMiss

end Satori.Packet
