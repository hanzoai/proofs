/-
  Verifier admission by checking, not by flags.

  A kernel holds a root policy, a finite list that contains every candidate,
  and its own Boolean policy checker, which is sound for the policy and may be
  incomplete. A verifier is sound when every candidate it accepts satisfies the
  root policy. A proposed replacement verifier is admitted only if the kernel,
  by running over the candidate list, confirms that it accepts no more than the
  current verifier (`tighten`) or that the kernel's checker passes everything it
  accepts (`recheck`). A request carries only the proposed verifier and the
  route, no Boolean claims.

  Results: admission keeps a sound verifier sound, along any finite sequence of
  requests. These rest on the candidate list being complete and, where the
  `recheck` route is used, on the checker being sound. Separately, for
  verifiers on any type, preservation of soundness for every predicate is
  equivalent to inclusion of the accepted sets. A gate that reads a Boolean
  claim that a proof exists (`flagAdmit`, the shape an earlier version of
  `Satori.CertifiedEvolution` had) allows, for every root kernel and every
  candidate violating its policy, some request whose proposed verifier allows
  that candidate. The gate of `Satori.CertifiedEvolution` now takes the evidence
  itself and admits only sound proposals.

  Pure Lean 4.14.0 core.
-/

import Satori.CertifiedEvolution

namespace Satori.Admission

open Satori.CertifiedEvolution

universe u

/-! ## Definitions -/

/-- A root kernel over `Cand`: a semantic root policy, a finite list that
    contains every candidate, and a Boolean policy checker that is sound for
    the policy. The checker is not required to be complete. -/
structure Kernel (Cand : Type u) where
  policy : Cand → Prop
  cands : List Cand
  complete : ∀ x, x ∈ cands
  decidePolicy : Cand → Bool
  decide_sound : ∀ x, decidePolicy x = true → policy x

/-- The two ways a proposed verifier can be checked. -/
inductive Route where
  | tighten
  | recheck
  deriving DecidableEq, Repr

/-- The admission decision on a given route, computed by running over the
    kernel's candidate list. `tighten`: every candidate accepted by `Vnew` is
    accepted by `Vold`. `recheck`: every candidate accepted by `Vnew` passes the
    kernel's checker; `Vold` is not used. -/
def admits {Cand : Type u} (K : Kernel Cand) (Vold Vnew : Cand → Bool) :
    Route → Bool
  | Route.tighten => K.cands.all (fun x => !Vnew x || Vold x)
  | Route.recheck => K.cands.all (fun x => !Vnew x || K.decidePolicy x)

/-- Process one request: switch to the proposed verifier if it is admitted,
    otherwise keep the current one. -/
def step {Cand : Type u} (K : Kernel Cand) (V : Cand → Bool)
    (req : (Cand → Bool) × Route) : Cand → Bool :=
  if admits K V req.1 req.2 then req.1 else V

/-- Process a finite list of requests from left to right. -/
def run {Cand : Type u} (K : Kernel Cand) (V0 : Cand → Bool)
    (reqs : List ((Cand → Bool) × Route)) : Cand → Bool :=
  reqs.foldl (step K) V0

/-! ## What each route establishes -/

private theorem all_imp_iff {Cand : Type u} (K : Kernel Cand)
    (p q : Cand → Bool) :
    K.cands.all (fun x => !p x || q x) = true ↔ ∀ x, p x = true → q x = true := by
  rw [List.all_eq_true]
  constructor
  · intro h x hp
    have hx := h x (K.complete x)
    simpa [hp] using hx
  · intro h x _
    cases hp : p x with
    | false => simp [hp]
    | true => simp [h x hp]

/-- For every kernel (whose candidate list contains every candidate) and all
    verifiers `Vold`, `Vnew`: the `tighten` route admits `Vnew` over `Vold` if
    and only if every candidate accepted by `Vnew` is accepted by `Vold`. -/
theorem admit_tighten_iff {Cand : Type u} (K : Kernel Cand)
    (Vold Vnew : Cand → Bool) :
    admits K Vold Vnew Route.tighten = true ↔ MonotonicInclusion Vnew Vold :=
  all_imp_iff K Vnew Vold

/-- For every kernel (complete candidate list, sound checker): if the `recheck`
    route admits `Vnew`, every candidate accepted by `Vnew` satisfies the
    kernel's root policy. Nothing is assumed about `Vold`. -/
theorem admit_recheck_sound {Cand : Type u} (K : Kernel Cand)
    (Vold Vnew : Cand → Bool)
    (h : admits K Vold Vnew Route.recheck = true) :
    SoundRefinement Vnew K.policy :=
  fun x hx => K.decide_sound x ((all_imp_iff K Vnew K.decidePolicy).mp h x hx)

/-- For every kernel and all verifiers `Vold`, `Vnew`: if the kernel's checker
    returns `true` on every candidate accepted by `Vnew`, the `recheck` route
    admits `Vnew`. -/
theorem admit_recheck_complete {Cand : Type u} (K : Kernel Cand)
    (Vold Vnew : Cand → Bool)
    (h : ∀ x, Vnew x = true → K.decidePolicy x = true) :
    admits K Vold Vnew Route.recheck = true :=
  (all_imp_iff K Vnew K.decidePolicy).mpr h

/-! ## Admission preserves soundness -/

/-- For every kernel (complete candidate list, sound checker): if `Vold` is
    sound for the root policy and `Vnew` is admitted over `Vold` on either
    route, then `Vnew` is sound for the root policy. -/
theorem admission_sound {Cand : Type u} (K : Kernel Cand)
    (Vold Vnew : Cand → Bool) (r : Route)
    (hOld : SoundRefinement Vold K.policy)
    (h : admits K Vold Vnew r = true) :
    SoundRefinement Vnew K.policy := by
  cases r with
  | tighten =>
    exact fun x hx => hOld x ((admit_tighten_iff K Vold Vnew).mp h x hx)
  | recheck => exact admit_recheck_sound K Vold Vnew h

/-- For every kernel: if `V` is sound for the root policy, then after processing
    any single request the resulting verifier is sound for the root policy. -/
theorem step_sound {Cand : Type u} (K : Kernel Cand) (V : Cand → Bool)
    (req : (Cand → Bool) × Route) (hV : SoundRefinement V K.policy) :
    SoundRefinement (step K V req) K.policy := by
  unfold step
  by_cases h : admits K V req.1 req.2 = true
  · rw [if_pos h]
    exact admission_sound K V req.1 req.2 hV h
  · rw [if_neg h]
    exact hV

/-- For every kernel: if `V0` is sound for the root policy, then the verifier
    obtained from `V0` after any finite list of requests, with arbitrary proposed
    verifiers and routes, is sound for the root policy. -/
theorem run_sound {Cand : Type u} (K : Kernel Cand) (V0 : Cand → Bool)
    (h0 : SoundRefinement V0 K.policy)
    (reqs : List ((Cand → Bool) × Route)) :
    SoundRefinement (run K V0 reqs) K.policy := by
  induction reqs generalizing V0 with
  | nil => exact h0
  | cons req rest ih => exact ih (step K V0 req) (step_sound K V0 req h0)

/-- For every kernel: if `V` is sound for the root policy and `Vnew` accepts
    some candidate that violates the root policy, then `Vnew` is rejected over
    `V` on both routes. -/
theorem unsound_proposal_rejected {Cand : Type u} (K : Kernel Cand)
    (V Vnew : Cand → Bool) (r : Route)
    (hV : SoundRefinement V K.policy)
    (x : Cand) (hx : Vnew x = true) (hbad : ¬ K.policy x) :
    admits K V Vnew r = false := by
  cases h : admits K V Vnew r with
  | false => rfl
  | true => exact absurd (admission_sound K V Vnew r hV h x hx) hbad

/-! ## Upgrades that are safe for every policy -/

/-- For verifiers `Vold` and `Vnew` over any type: `Vnew` is sound for every
    predicate for which `Vold` is sound if and only if every candidate accepted
    by `Vnew` is accepted by `Vold`. No kernel, candidate list, finiteness or
    decidability assumption is used. -/
theorem policy_independent_iff_inclusion {Cand : Type u}
    (Vold Vnew : Cand → Bool) :
    (∀ P : Cand → Prop, SoundRefinement Vold P → SoundRefinement Vnew P) ↔
      MonotonicInclusion Vnew Vold := by
  constructor
  · intro h
    exact h (fun x => Vold x = true) (fun _ hx => hx)
  · intro h P hOld x hx
    exact hOld x (h x hx)

/-! ## A gate that trusts flags -/

/-- An upgrade request that carries a Boolean claim that a refinement proof
    exists, in place of the proof. An earlier version of
    `Satori.CertifiedEvolution` had this shape; its `VerifierUpgradeRequest`
    now carries the evidence. -/
structure FlagRequest (Cand : Type u) where
  proposed : Verifier Cand
  k0Authorized : Bool
  signedKernelId : Nat
  refinementProofPresent : Bool

/-- The gate that reads only the flags and identifiers of a `FlagRequest`. -/
def flagAdmit {Cand : Type u} (K0 : RootKernel Cand)
    (req : FlagRequest Cand) : Verdict :=
  if req.k0Authorized &&
     (req.signedKernelId == K0.kernelId) &&
     req.refinementProofPresent &&
     (req.proposed.claimedPolicyId == K0.rootPolicy.policyId) then
    Verdict.allow
  else
    Verdict.reject

/-- For every root kernel of `Satori.CertifiedEvolution`, over any candidate
    type, and every candidate `x` violating its root policy, there is a request
    that the flag-reading gate `flagAdmit` allows and whose proposed verifier
    allows `x`. -/
theorem flag_admission_admits_violation {Cand : Type u}
    (K0 : RootKernel Cand) (x : Cand) (hbad : ¬ K0.rootPolicy.satisfies x) :
    ∃ req : FlagRequest Cand,
      flagAdmit K0 req = Verdict.allow ∧
      req.proposed.check x = Verdict.allow ∧
      ¬ K0.rootPolicy.satisfies x := by
  refine ⟨{ proposed :=
              { version := 1
                claimedPolicyId := K0.rootPolicy.policyId
                check := fun _ => Verdict.allow }
            k0Authorized := true
            signedKernelId := K0.kernelId
            refinementProofPresent := true }, ?_, rfl, hbad⟩
  simp [flagAdmit]

/-- There are a root kernel over `Bool` and a request that the flag-reading
    gate allows although the proposed verifier allows a candidate violating the
    root policy. -/
theorem flag_admission_unsound :
    ∃ (K0 : RootKernel Bool) (req : FlagRequest Bool),
      flagAdmit K0 req = Verdict.allow ∧
      ∃ x, req.proposed.check x = Verdict.allow ∧
        ¬ K0.rootPolicy.satisfies x := by
  let K0 : RootKernel Bool :=
    { kernelId := 0
      rootPolicy := { policyId := 0, satisfies := fun b => b = false } }
  obtain ⟨req, hAdmit, hAllow, hbad⟩ :=
    flag_admission_admits_violation K0 true (fun h => Bool.noConfusion h)
  exact ⟨K0, req, hAdmit, true, hAllow, hbad⟩

/-- The evidence-carrying gate of `Satori.CertifiedEvolution` admits no such
    request: every candidate allowed by an admitted proposal satisfies the root
    policy. -/
theorem evidence_admission_sound {Cand : Type u} (K0 : RootKernel Cand)
    {active : Verifier Cand} (req : VerifierUpgradeRequest K0 active)
    (ha : admitVerifierUpgrade K0 req = Verdict.allow)
    (x : Cand) (hx : req.proposed.check x = Verdict.allow) :
    K0.rootPolicy.satisfies x :=
  (admission_implies_root_soundness req ha).2 x hx

/-! ## A three-candidate instance -/

/-- Kernel over `Fin 3` whose policy is `x < 2`. -/
def boundKernel : Kernel (Fin 3) where
  policy := fun x => x.val < 2
  cands := [0, 1, 2]
  complete := fun x =>
    match x with
    | ⟨0, _⟩ => List.Mem.head _
    | ⟨1, _⟩ => List.Mem.tail _ (List.Mem.head _)
    | ⟨2, _⟩ => List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    | ⟨n + 3, h⟩ => absurd h (by omega)
  decidePolicy := fun x => decide (x.val < 2)
  decide_sound := fun _ h => of_decide_eq_true h

/-- Accepts only `0`. -/
def onlyZero : Fin 3 → Bool := fun x => decide (x = 0)

/-- Accepts only `1`. -/
def onlyOne : Fin 3 → Bool := fun x => decide (x = 1)

/-- Accepts `0` and `1`. -/
def belowTwo : Fin 3 → Bool := fun x => decide (x.val < 2)

/-- Accepts every candidate. -/
def acceptAll : Fin 3 → Bool := fun _ => true

/-- In `boundKernel`, the verifiers accepting only `0` and only `1` are both
    sound; replacing the first by the second is rejected by `tighten` and
    admitted by `recheck`. -/
theorem expansion_needs_recheck :
    SoundRefinement onlyZero boundKernel.policy ∧
    SoundRefinement onlyOne boundKernel.policy ∧
    admits boundKernel onlyZero onlyOne Route.tighten = false ∧
    admits boundKernel onlyZero onlyOne Route.recheck = true := by
  have h0 : SoundRefinement onlyZero boundKernel.policy := by
    intro x hx
    have e : x = 0 := of_decide_eq_true hx
    subst e
    show (0 : Nat) < 2
    decide
  have h1 : SoundRefinement onlyOne boundKernel.policy := by
    intro x hx
    have e : x = 1 := of_decide_eq_true hx
    subst e
    show (1 : Nat) < 2
    decide
  exact ⟨h0, h1, by decide, by decide⟩

/-- In `boundKernel`, starting from any sound verifier `V`, the accept-all
    verifier is rejected on every route, and any finite sequence of requests
    proposing it leaves the verifier pointwise equal to `V`. -/
theorem unsound_upgrade_rejected (V : Fin 3 → Bool)
    (hV : SoundRefinement V boundKernel.policy) :
    admits boundKernel V acceptAll Route.tighten = false ∧
    admits boundKernel V acceptAll Route.recheck = false ∧
    ∀ (routes : List Route) (x : Fin 3),
      run boundKernel V (routes.map (fun r => (acceptAll, r))) x = V x := by
  have hbad : ¬ boundKernel.policy 2 := by
    show ¬ (2 : Nat) < 2
    decide
  have hrej : ∀ r, admits boundKernel V acceptAll r = false := fun r =>
    unsound_proposal_rejected boundKernel V acceptAll r hV 2 rfl hbad
  refine ⟨hrej Route.tighten, hrej Route.recheck, ?_⟩
  intro routes x
  have hrun : run boundKernel V (routes.map (fun r => (acceptAll, r))) = V := by
    induction routes with
    | nil => rfl
    | cons r rest ih =>
      have hstep : step boundKernel V (acceptAll, r) = V := by
        unfold step
        rw [if_neg]
        rw [hrej r]
        exact Bool.false_ne_true
      show run boundKernel (step boundKernel V (acceptAll, r))
        (rest.map (fun r => (acceptAll, r))) = V
      rw [hstep]
      exact ih
  rw [hrun]

/-- Three requests applied to the verifier accepting only `0`: widen to
    `{0, 1}` by `recheck` (admitted), accept all by `recheck` (rejected), narrow
    to `{1}` by `tighten` (admitted). The final verifier accepts exactly `1`
    and is sound. -/
theorem lineage_instance :
    admits boundKernel onlyZero belowTwo Route.recheck = true ∧
    admits boundKernel belowTwo acceptAll Route.recheck = false ∧
    admits boundKernel belowTwo onlyOne Route.tighten = true ∧
    (∀ x, run boundKernel onlyZero
        [(belowTwo, Route.recheck), (acceptAll, Route.recheck),
          (onlyOne, Route.tighten)] x = decide (x = 1)) ∧
    SoundRefinement (run boundKernel onlyZero
        [(belowTwo, Route.recheck), (acceptAll, Route.recheck),
          (onlyOne, Route.tighten)]) boundKernel.policy :=
  ⟨by decide, by decide, by decide, fun _ => rfl,
    run_sound boundKernel onlyZero expansion_needs_recheck.1 _⟩

end Satori.Admission
