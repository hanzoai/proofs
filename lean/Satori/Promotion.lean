/-
  Satori — Memory promotion that consults a kernel check of the claim

  `Satori.CertifiedEvolution.promoteMemory` marks an entry `Verified` when the
  certificate's signature flag is set and its hash and version numbers match the
  entry. No claim, witness or kernel is consulted.

  This module defines a second promotion operator over entries that carry a
  claim. It requires the signature flag, the matching content hash, and a
  witness accepted by a kernel whose acceptance implies the claim. It proves
  that a memory in which every verified claim holds keeps that property under
  any finite list of promotion requests, and that a signed certificate cannot
  promote an entry whose claim does not hold.

  The signature is modelled only as a Boolean flag, and the content hash only as
  a natural number. Nothing here is a statement about cryptography.

  Pure Lean 4.14.0 core.
-/

import Satori.CertifiedEvolution

namespace Satori.Promotion

open Satori.CertifiedEvolution

universe u v

/-! ## 1. Kernels, entries, certificates -/

/-- A kernel for claims of type `Claim` with witnesses of type `Wit`: a
    predicate `Holds` on claims, a Boolean `check` on claim and witness, and a
    proof that `check c w = true` implies `Holds c`. Completeness is not
    assumed. -/
structure Kernel (Claim : Type u) (Wit : Type v) where
  Holds : Claim → Prop
  check : Claim → Wit → Bool
  check_sound : ∀ c w, check c w = true → Holds c

/-- Status of a memory entry. -/
inductive Status where
  | conjecture
  | verified
  | contradiction
  deriving DecidableEq, Repr

/-- A memory entry: a claim, its status, and a content hash. -/
structure Entry (Claim : Type u) where
  claim : Claim
  status : Status
  contentHash : Nat

/-- A promotion certificate: the content hash it is bound to, a signature flag,
    and a witness for the kernel. -/
structure Certificate (Wit : Type v) where
  contentHash : Nat
  signatureValid : Bool
  witness : Wit

/-- A request addresses a memory entry by position (counted from 0) and carries
    an optional certificate. -/
structure Request (Wit : Type v) where
  position : Nat
  certificate : Option (Certificate Wit)

variable {Claim : Type u} {Wit : Type v}

/-! ## 2. Promotion -/

/-- Promote one entry. The status becomes `verified` when the entry is a
    `conjecture`, a certificate is given, its signature flag is `true`, its
    content hash equals the entry's, and the kernel check accepts the entry's
    claim with the certificate's witness. Otherwise the entry is unchanged. -/
def promote (K : Kernel Claim Wit) (e : Entry Claim)
    (c : Option (Certificate Wit)) : Entry Claim :=
  match c with
  | none => e
  | some cert =>
    if e.status = Status.conjecture ∧ cert.signatureValid = true ∧
        cert.contentHash = e.contentHash ∧ K.check e.claim cert.witness = true then
      { e with status := Status.verified }
    else
      e

/-- Apply `promote` to the entry at the given position. A position past the end
    of the list changes nothing. -/
def promoteAt (K : Kernel Claim Wit) :
    List (Entry Claim) → Nat → Option (Certificate Wit) → List (Entry Claim)
  | [], _, _ => []
  | e :: es, 0, c => promote K e c :: es
  | e :: es, n + 1, c => e :: promoteAt K es n c

/-- Apply a finite list of requests to a memory, from left to right. -/
def runRequests (K : Kernel Claim Wit) :
    List (Request Wit) → List (Entry Claim) → List (Entry Claim)
  | [], mem => mem
  | r :: rs, mem => runRequests K rs (promoteAt K mem r.position r.certificate)

/-- Every entry of the memory whose status is `verified` has a claim that holds
    according to the kernel's predicate. -/
def VerifiedClaimsHold (K : Kernel Claim Wit) (mem : List (Entry Claim)) : Prop :=
  ∀ e, e ∈ mem → e.status = Status.verified → K.Holds e.claim

/-! ## 3. Characterization and soundness of one promotion -/

/-- The promoted entry is `verified` exactly when the entry was already
    `verified`, or it was a `conjecture` and a certificate was given whose
    signature flag is `true`, whose content hash equals the entry's, and whose
    witness the kernel accepts for the entry's claim. -/
theorem promote_verified_iff (K : Kernel Claim Wit) (e : Entry Claim)
    (c : Option (Certificate Wit)) :
    (promote K e c).status = Status.verified ↔
      e.status = Status.verified ∨
        (e.status = Status.conjecture ∧
          ∃ cert, c = some cert ∧ cert.signatureValid = true ∧
            cert.contentHash = e.contentHash ∧
            K.check e.claim cert.witness = true) := by
  cases c with
  | none =>
    constructor
    · intro h; exact Or.inl h
    · intro h
      cases h with
      | inl h => exact h
      | inr h =>
        obtain ⟨_, _, hc, _⟩ := h
        cases hc
  | some cert =>
    by_cases hg : e.status = Status.conjecture ∧ cert.signatureValid = true ∧
        cert.contentHash = e.contentHash ∧ K.check e.claim cert.witness = true
    · simp only [promote, if_pos hg, true_iff]
      exact Or.inr ⟨hg.1, cert, rfl, hg.2⟩
    · simp only [promote, if_neg hg]
      constructor
      · intro h; exact Or.inl h
      · intro h
        cases h with
        | inl h => exact h
        | inr h =>
          obtain ⟨hs, cert', hc, hrest⟩ := h
          cases hc
          exact absurd ⟨hs, hrest⟩ hg

/-- If an entry was not `verified` and is `verified` after `promote`, then its
    claim holds. -/
theorem promotion_sound (K : Kernel Claim Wit) (e : Entry Claim)
    (c : Option (Certificate Wit))
    (hBefore : e.status ≠ Status.verified)
    (hAfter : (promote K e c).status = Status.verified) :
    K.Holds e.claim := by
  cases (promote_verified_iff K e c).mp hAfter with
  | inl h => exact absurd h hBefore
  | inr h =>
    obtain ⟨_, cert, _, _, _, hcheck⟩ := h
    exact K.check_sound _ _ hcheck

/-- `promote` never changes the claim or the content hash of an entry. -/
theorem promote_preserves_claim_and_hash (K : Kernel Claim Wit) (e : Entry Claim)
    (c : Option (Certificate Wit)) :
    (promote K e c).claim = e.claim ∧
      (promote K e c).contentHash = e.contentHash := by
  cases c with
  | none => exact ⟨rfl, rfl⟩
  | some cert =>
    simp only [promote]
    split
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

/-- `promote` leaves an entry with status `contradiction` unchanged, whatever
    certificate is given. -/
theorem contradiction_unchanged (K : Kernel Claim Wit) (e : Entry Claim)
    (c : Option (Certificate Wit)) (h : e.status = Status.contradiction) :
    promote K e c = e := by
  cases c with
  | none => rfl
  | some cert =>
    have hg : ¬ (e.status = Status.conjecture ∧ cert.signatureValid = true ∧
        cert.contentHash = e.contentHash ∧ K.check e.claim cert.witness = true) := by
      intro hg
      rw [h] at hg
      cases hg.1
    simp only [promote, if_neg hg]

/-- `promote` leaves an entry with status `verified` unchanged, whatever
    certificate is given. -/
theorem verified_unchanged (K : Kernel Claim Wit) (e : Entry Claim)
    (c : Option (Certificate Wit)) (h : e.status = Status.verified) :
    promote K e c = e := by
  cases c with
  | none => rfl
  | some cert =>
    have hg : ¬ (e.status = Status.conjecture ∧ cert.signatureValid = true ∧
        cert.contentHash = e.contentHash ∧ K.check e.claim cert.witness = true) := by
      intro hg
      rw [h] at hg
      cases hg.1
    simp only [promote, if_neg hg]

/-! ## 4. A signature does not replace the check -/

/-- If the claim of an entry does not hold, `promote` leaves the entry unchanged
    for every optional certificate and every starting status. -/
theorem unproved_claim_unchanged (K : Kernel Claim Wit) (e : Entry Claim)
    (c : Option (Certificate Wit)) (hFalse : ¬ K.Holds e.claim) :
    promote K e c = e := by
  cases c with
  | none => rfl
  | some cert =>
    have hg : ¬ (e.status = Status.conjecture ∧ cert.signatureValid = true ∧
        cert.contentHash = e.contentHash ∧ K.check e.claim cert.witness = true) :=
      fun hg => hFalse (K.check_sound _ _ hg.2.2.2)
    simp only [promote, if_neg hg]

/-- A `conjecture` whose claim does not hold stays a `conjecture` under every
    certificate, including one whose signature flag is `true` and whose content
    hash matches. -/
theorem signature_not_sufficient (K : Kernel Claim Wit) (e : Entry Claim)
    (hStatus : e.status = Status.conjecture) (hFalse : ¬ K.Holds e.claim)
    (cert : Certificate Wit) :
    (promote K e (some cert)).status = Status.conjecture := by
  rw [unproved_claim_unchanged K e (some cert) hFalse]
  exact hStatus

/-- A certificate whose signature flag is `false` leaves the entry unchanged,
    even if its witness passes the kernel check. -/
theorem unsigned_certificate_unchanged (K : Kernel Claim Wit) (e : Entry Claim)
    (cert : Certificate Wit) (h : cert.signatureValid = false) :
    promote K e (some cert) = e := by
  have hg : ¬ (e.status = Status.conjecture ∧ cert.signatureValid = true ∧
      cert.contentHash = e.contentHash ∧ K.check e.claim cert.witness = true) := by
    intro hg
    have hsig := hg.2.1
    rw [h] at hsig
    cases hsig
  simp only [promote, if_neg hg]

/-- A certificate whose content hash differs from the entry's leaves the entry
    unchanged, even if its witness passes the kernel check. -/
theorem mismatched_hash_unchanged (K : Kernel Claim Wit) (e : Entry Claim)
    (cert : Certificate Wit) (h : cert.contentHash ≠ e.contentHash) :
    promote K e (some cert) = e := by
  have hg : ¬ (e.status = Status.conjecture ∧ cert.signatureValid = true ∧
      cert.contentHash = e.contentHash ∧ K.check e.claim cert.witness = true) :=
    fun hg => h hg.2.2.1
  simp only [promote, if_neg hg]

/-! ## 5. Memories and request lists -/

/-- One request changes only the entry at its position, by applying `promote`
    with its certificate. Every other position is unchanged, and a position past
    the end of the memory has no effect. -/
theorem request_effect (K : Kernel Claim Wit) (mem : List (Entry Claim))
    (n : Nat) (c : Option (Certificate Wit)) (i : Nat) :
    (promoteAt K mem n c)[i]? =
      if i = n then (mem[i]?).map (fun e => promote K e c) else mem[i]? := by
  induction mem generalizing n i with
  | nil =>
    have hnil : ([] : List (Entry Claim))[i]? = none := rfl
    simp only [promoteAt, hnil]
    split
    · rfl
    · rfl
  | cons e es ih =>
    cases n with
    | zero =>
      cases i with
      | zero =>
        rw [if_pos rfl]
        simp only [promoteAt, List.getElem?_cons_zero, Option.map_some']
      | succ j =>
        rw [if_neg (Nat.succ_ne_zero j)]
        simp only [promoteAt, List.getElem?_cons_succ]
    | succ m =>
      cases i with
      | zero =>
        rw [if_neg (Nat.succ_ne_zero m).symm]
        simp only [promoteAt, List.getElem?_cons_zero]
      | succ j =>
        simp only [promoteAt, List.getElem?_cons_succ, ih m j]
        by_cases hj : j = m
        · rw [if_pos hj, if_pos (congrArg Nat.succ hj)]
        · rw [if_neg hj, if_neg (fun h => hj (Nat.succ.inj h))]

private theorem mem_promoteAt (K : Kernel Claim Wit) (mem : List (Entry Claim))
    (n : Nat) (c : Option (Certificate Wit)) (x : Entry Claim)
    (h : x ∈ promoteAt K mem n c) :
    x ∈ mem ∨ ∃ e, e ∈ mem ∧ x = promote K e c := by
  induction mem generalizing n with
  | nil => exact Or.inl h
  | cons e es ih =>
    cases n with
    | zero =>
      cases List.mem_cons.mp h with
      | inl h => exact Or.inr ⟨e, List.mem_cons_self _ _, h⟩
      | inr h => exact Or.inl (List.mem_cons_of_mem _ h)
    | succ m =>
      cases List.mem_cons.mp h with
      | inl h => exact Or.inl (h ▸ List.mem_cons_self _ _)
      | inr h =>
        cases ih m h with
        | inl h => exact Or.inl (List.mem_cons_of_mem _ h)
        | inr h =>
          obtain ⟨e', he', hx⟩ := h
          exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hx⟩

private theorem promoteAt_invariant (K : Kernel Claim Wit)
    (mem : List (Entry Claim)) (n : Nat) (c : Option (Certificate Wit))
    (h : VerifiedClaimsHold K mem) :
    VerifiedClaimsHold K (promoteAt K mem n c) := by
  intro x hx hv
  cases mem_promoteAt K mem n c x hx with
  | inl hm => exact h x hm hv
  | inr hm =>
    obtain ⟨e, he, rfl⟩ := hm
    rw [(promote_preserves_claim_and_hash K e c).1]
    cases (promote_verified_iff K e c).mp hv with
    | inl hold => exact h e he hold
    | inr hnew =>
      obtain ⟨_, cert, _, _, _, hcheck⟩ := hnew
      exact K.check_sound _ _ hcheck

/-- If every `verified` entry of a memory has a claim that holds, the same is
    true after applying any finite list of requests. -/
theorem memory_invariant (K : Kernel Claim Wit) (reqs : List (Request Wit))
    (mem : List (Entry Claim)) (h : VerifiedClaimsHold K mem) :
    VerifiedClaimsHold K (runRequests K reqs mem) := by
  induction reqs generalizing mem with
  | nil => exact h
  | cons r rs ih =>
    exact ih _ (promoteAt_invariant K mem r.position r.certificate h)

private theorem promoteAt_preserves (K : Kernel Claim Wit)
    (mem : List (Entry Claim)) (n : Nat) (c : Option (Certificate Wit)) :
    (promoteAt K mem n c).map (fun e => (e.claim, e.contentHash)) =
      mem.map (fun e => (e.claim, e.contentHash)) := by
  induction mem generalizing n with
  | nil => rfl
  | cons e es ih =>
    cases n with
    | zero =>
      simp only [promoteAt, List.map_cons,
        (promote_preserves_claim_and_hash K e c).1,
        (promote_preserves_claim_and_hash K e c).2]
    | succ m => simp only [promoteAt, List.map_cons, ih]

/-- Applying any finite list of requests leaves the sequence of claims and
    content hashes of a memory unchanged; in particular its length. -/
theorem run_preserves_claims_and_hashes (K : Kernel Claim Wit)
    (reqs : List (Request Wit)) (mem : List (Entry Claim)) :
    (runRequests K reqs mem).map (fun e => (e.claim, e.contentHash)) =
      mem.map (fun e => (e.claim, e.contentHash)) := by
  induction reqs generalizing mem with
  | nil => rfl
  | cons r rs ih =>
    simp only [runRequests]
    rw [ih, promoteAt_preserves]

/-- An entry whose claim does not hold is unchanged, at its position, after any
    finite list of requests. No assumption is made about the other entries or
    about the entry's starting status. -/
theorem unproved_claim_unchanged_by_run (K : Kernel Claim Wit)
    (reqs : List (Request Wit)) (mem : List (Entry Claim)) (i : Nat)
    (e : Entry Claim) (hGet : mem[i]? = some e) (hFalse : ¬ K.Holds e.claim) :
    (runRequests K reqs mem)[i]? = some e := by
  induction reqs generalizing mem with
  | nil => exact hGet
  | cons r rs ih =>
    apply ih
    rw [request_effect]
    split
    · rw [hGet, Option.map_some', unproved_claim_unchanged K e _ hFalse]
    · exact hGet

/-! ## 6. The promotion operator of `CertifiedEvolution` -/

/-- For every `WitnessedMemory` with status `Conjecture` there is a certificate
    that `promoteMemory` accepts, producing status `Verified`. The certificate
    copies the entry's own hash and version fields and sets the signature flag;
    no claim, witness or kernel is involved. -/
theorem legacy_promotion_ignores_truth (mem : WitnessedMemory)
    (hConj : mem.status = EpistemicStatus.Conjecture) :
    ∃ cert : PromotionCertificate,
      (promoteMemory mem (some cert)).status = EpistemicStatus.Verified := by
  refine ⟨⟨mem.contentHash, mem.contextHash, mem.dependenciesHash,
    mem.schemaVersion, mem.requiredVerifierVersion, true⟩, ?_⟩
  refine (valid_certificate_promotes_conjecture mem _ hConj ?_).1
  simp [validCertificateFor]

/-! ## 7. Example: evenness claims -/

/-- A kernel whose claim `n : Nat` reads "`n` is even" (`n % 2 = 0`), whose
    witness is a natural number `k`, and whose check is `n = 2 * k`. -/
def evenKernel : Kernel Nat Nat where
  Holds := fun n => n % 2 = 0
  check := fun n k => decide (n = 2 * k)
  check_sound := fun n k h => by
    have hk : n = 2 * k := of_decide_eq_true h
    omega

/-- The conjecture 10 with witness 5, signature flag `true` and matching content
    hash is promoted to `verified`, for every hash value. -/
theorem ten_promoted (hash : Nat) :
    (promote evenKernel ⟨10, .conjecture, hash⟩
      (some ⟨hash, true, 5⟩)).status = Status.verified :=
  (promote_verified_iff _ _ _).mpr
    (Or.inr ⟨rfl, _, rfl, rfl, rfl, rfl⟩)

/-- The conjecture 7 is not promoted by any certificate. -/
theorem seven_not_promoted (hash : Nat) (cert : Certificate Nat) :
    (promote evenKernel ⟨7, .conjecture, hash⟩ (some cert)).status =
      Status.conjecture :=
  signature_not_sufficient evenKernel ⟨7, .conjecture, hash⟩ rfl
    (show ¬ (7 % 2 = 0) by decide) cert

/-- The conjecture 10 with the wrong witness 4 is not promoted, although the
    claim holds, the signature flag is `true` and the content hash matches. -/
theorem ten_wrong_witness_not_promoted (hash : Nat) :
    (promote evenKernel ⟨10, .conjecture, hash⟩
      (some ⟨hash, true, 4⟩)).status = Status.conjecture := by
  simp [promote, evenKernel]

/-- A run of three requests on the memory of the conjectures 10 (hash 100) and
    7 (hash 200). The requests are: the wrong witness 4 for entry 0, a signed
    and bound certificate for entry 1, and witness 5 for entry 0. In the final
    memory 10 is `verified` and 7 is still a `conjecture`. -/
theorem three_request_run :
    runRequests evenKernel
      [⟨0, some ⟨100, true, 4⟩⟩,
       ⟨1, some ⟨200, true, 3⟩⟩,
       ⟨0, some ⟨100, true, 5⟩⟩]
      [⟨10, .conjecture, 100⟩, ⟨7, .conjecture, 200⟩] =
      [⟨10, .verified, 100⟩, ⟨7, .conjecture, 200⟩] :=
  rfl

end Satori.Promotion
