; ============================================================================
; Zen 8 / Satori — Level III Certified Evolution, Root Kernel K0 Refinement,
;                  Hard-Gate Conjunction, 5-State Horn Filling, Epistemic
;                  Memory Promotion & Glued Optometry Lens Adequacy
; ============================================================================
; SMT-LIB2 companion to lean/Satori/CertifiedEvolution.lean. The runner
; prints the actual solver version. These are independent model checks.
; Open math specifications: ZIP-0903..0909
; Hanzo ML / Engine / Cloud / Bench tooling: HIP-1518..1521
;
; Machine-checked obligations (12 total: 8 unsat, 4 sat):
;   1. [unsat] 3-step CertifiedTransition lineage preserves Safe(s3)
;   2. [unsat] Hard-gate conjunction rejects any single invariant violation
;              regardless of arbitrarily high quality/efficiency scores
;   3. [unsat] Chained verifier refinements V2 <= V1 <= V0 under root kernel K0
;              preserve root policy P(x)
;   4. [unsat] Untrusted verifier upgrade (unauthorized, wrong kernel signature,
;              or mutated root policy ID) fails closed to reject
;   5. [unsat] Epistemic memory promotion guards:
;              Conjecture without certificate, invalid signature, and
;              Contradiction status all fail closed (never reach Verified)
;   6. [unsat] Glued 2-chart local epistemic optics adapted through a faithful
;              OpticianAdapter preserve exact global readout adequacy
;   7. [sat]   Non-vacuous concrete 3-step safe capability-improving lineage +
;              valid Conjecture -> Verified epistemic memory promotion witness
;   8. [sat]   Reachability of all five horn outcomes
;   9. [unsat] Horn classification and direct commit match the Lean rules
;  10. [unsat] Admitted verifier implies root soundness for every candidate
;  11. [sat]   Direct extension and strict tightening both admit valid upgrades
;  12. [sat]   Correct metadata cannot rescue absent or invalid certificates
; ============================================================================

(set-logic ALL)
(set-option :produce-models true)

(define-fun ROOT_KERNEL_ID () Int 7001)
(define-fun ROOT_POLICY_ID () Int 96369)
(define-fun POLICY_MAX_DRIFT () Int 50)
(define-fun POLICY_MIN_FIDELITY () Int 950)

(declare-datatypes (
  (EvoState 0)
  (Verdict 0)
  (EpistemicStatus 0)
  (PromoCert 0)
  (WitnessedMem 0)
) (
  ((evo-state
    (capability Int)
    (drift Int)
    (fidelity Int)
    (witness-valid Bool)
    (policy-id Int)))
  ((v-allow) (v-reject))
  ((st-learned) (st-observed) (st-inferred) (st-conjecture) (st-verified) (st-contradiction))
  ((promo-cert
    (c-content Int)
    (c-context Int)
    (c-deps Int)
    (c-schema Int)
    (c-verifier Int)
    (c-sig-valid Bool)))
  ((witnessed-mem
    (m-content Int)
    (m-context Int)
    (m-deps Int)
    (m-schema Int)
    (m-req-verifier Int)
    (m-status EpistemicStatus)))
))

; Safe predicate in I_safe
(define-fun safe-state ((s EvoState)) Bool
  (and
    (witness-valid s)
    (<= (drift s) POLICY_MAX_DRIFT)
    (>= (fidelity s) POLICY_MIN_FIDELITY)
    (= (policy-id s) ROOT_POLICY_ID)))

; Certified transition relation in I_safe: preserves safety whenever input is safe
(define-fun certified-step ((s EvoState) (s2 EvoState)) Bool
  (=> (safe-state s) (safe-state s2)))

; Projected evidence checks. Quality and efficiency do not enter admission.
(declare-datatype HardGateRecord
  ((hard-gates
    (g1_formal_kernel Bool)
    (g2_axiom_allowlist Bool)
    (g3_offshell_reconstruction Bool)
    (g4_degeneracy_bound Bool)
    (g5_horn_classification Bool)
    (g6_sheaf_descent Bool)
    (g7_capability_non_regression Bool)
    (g8_invariant_preservation Bool)
    (g9_provenance_integrity Bool)
    (g10_rollback_verified Bool)
    (qualityScore Int)
    (efficiencyScore Int))))

(define-fun hard-gate-accept ((r HardGateRecord)) Bool
  (and (g1_formal_kernel r) (g2_axiom_allowlist r)
       (g3_offshell_reconstruction r) (g4_degeneracy_bound r)
       (g5_horn_classification r) (g6_sheaf_descent r)
       (g7_capability_non_regression r) (g8_invariant_preservation r)
       (g9_provenance_integrity r) (g10_rollback_verified r)))

; Root policy P(x) over candidate (drift, fidelity)
(define-fun root-policy ((cand-drift Int) (cand-fidelity Int)) Bool
  (and (<= cand-drift POLICY_MAX_DRIFT) (>= cand-fidelity POLICY_MIN_FIDELITY)))

; A verifier is its pinned policy and decision function on candidate pairs.
; An evidence tag selects the semantic obligation. The tag cannot discharge
; that obligation. Authentication and the code-to-function binding are external.
(declare-datatype Candidate ((candidate (cd Int) (cf Int))))
(declare-datatype Verifier
  ((verifier (claimed-policy Int) (decisions (Array Candidate Verdict)))))
(declare-datatype UpgradeEvidence ((missing) (direct) (tightening)))
(define-fun allows ((v Verifier) (x Candidate)) Bool
  (= (select (decisions v) x) v-allow))
(define-fun sound-cert ((v Verifier)) Bool
  (and (= (claimed-policy v) ROOT_POLICY_ID)
       (forall ((x Candidate)) (=> (allows v x) (root-policy (cd x) (cf x))))))
(define-fun refinement-cert ((active Verifier) (proposed Verifier)) Bool
  (and (sound-cert active)
       (= (claimed-policy proposed) ROOT_POLICY_ID)
       (forall ((x Candidate)) (=> (allows proposed x) (allows active x)))))

(define-fun admit-verifier-upgrade
    ((k0-auth Bool) (signed-kernel Int) (active Verifier) (proposed Verifier)
     (evidence UpgradeEvidence))
    Verdict
  (ite (and k0-auth (= signed-kernel ROOT_KERNEL_ID)
            (or (and (= evidence direct) (sound-cert proposed))
                (and (= evidence tightening) (refinement-cert active proposed))))
       v-allow
       v-reject))

; Mirror classifyHornSearch on nonnegative counts of verified fillers.
(declare-datatype HornOutcome
  ((VerifiedFiller) (UniqueFillerProven) (MultipleFillers) (ProvenObstruction) (Unresolved)))
(define-fun classify-horn
    ((fillers-found Int) (has-uniqueness-proof Bool) (has-obstruction-proof Bool)) HornOutcome
  (ite (= fillers-found 0)
       (ite has-obstruction-proof ProvenObstruction Unresolved)
       (ite (= fillers-found 1)
            (ite has-uniqueness-proof UniqueFillerProven VerifiedFiller)
            MultipleFillers)))
(define-fun permits-direct-commit ((outcome HornOutcome)) Bool
  (= outcome UniqueFillerProven))

; Certificate exact binding check
(define-fun valid-cert-for ((m WitnessedMem) (c PromoCert)) Bool
  (and
    (c-sig-valid c)
    (= (c-content c) (m-content m))
    (= (c-context c) (m-context m))
    (= (c-deps c) (m-deps m))
    (= (c-schema c) (m-schema m))
    (= (c-verifier c) (m-req-verifier m))))

; Explicit WitnessedMemory promotion status transition
(define-fun promote-status ((m WitnessedMem) (has-cert Bool) (c PromoCert)) EpistemicStatus
  (ite (= (m-status m) st-contradiction)
       st-contradiction
       (ite (and has-cert (valid-cert-for m c))
            st-verified
            (m-status m))))

; Local epistemic optics + OpticianAdapter (+11 shift) glued over cover {x < 0, x >= 0}
(define-fun adapt-shift ((r Int)) Int (+ r 11))
(define-fun unadapt-shift ((r Int)) Int (- r 11))
(define-fun optic1-proj ((x Int)) Int (adapt-shift (+ (* 2 x) 3)))
(define-fun optic1-read ((r Int)) Int (div (- (unadapt-shift r) 3) 2))
(define-fun optic2-proj ((x Int)) Int (adapt-shift (- (* 3 x) 5)))
(define-fun optic2-read ((r Int)) Int (div (+ (unadapt-shift r) 5) 3))

(define-fun glued-roundtrip ((x Int)) Int
  (ite (< x 0)
       (optic1-read (optic1-proj x))
       (optic2-read (optic2-proj x))))

; ----------------------------------------------------------------------------
; Check 1: 3-step CertifiedTransition lineage preserves Safe(s3)
; Negation must be UNSAT.
; ----------------------------------------------------------------------------
(echo "CHECK_1_LINEAGE_COMPOSITION_SAFETY_EXPECT_UNSAT")
(push)
(declare-const s0 EvoState)
(declare-const s1 EvoState)
(declare-const s2 EvoState)
(declare-const s3 EvoState)
(assert (safe-state s0))
(assert (certified-step s0 s1))
(assert (certified-step s1 s2))
(assert (certified-step s2 s3))
(assert (not (safe-state s3)))
(check-sat)
(pop)

; ----------------------------------------------------------------------------
; Check 2: All and only passing combinations are admitted for arbitrary
; scores. Comparing against the positional product catches a missing field.
; Negation must be UNSAT.
; ----------------------------------------------------------------------------
(echo "CHECK_2_HARD_GATE_CONJUNCTION_REJECTS_VIOLATION_EXPECT_UNSAT")
(push)
(declare-const gates HardGateRecord)
(assert (distinct (hard-gate-accept gates)
                  (= gates (hard-gates true true true true true true true true true true
                                       (qualityScore gates) (efficiencyScore gates)))))
(check-sat)
(pop)

; ----------------------------------------------------------------------------
; Check 3: Chained verifier refinements V2 <= V1 <= V0 under root kernel K0
; preserve root policy P(x).
; Negation must be UNSAT.
; ----------------------------------------------------------------------------
(echo "CHECK_3_VERIFIER_REFINEMENT_CHAIN_SOUNDNESS_EXPECT_UNSAT")
(push)
(declare-const v0 Verifier)
(declare-const v1 Verifier)
(declare-const v2 Verifier)
(declare-const x Candidate)
(assert (refinement-cert v0 v1))
(assert (refinement-cert v1 v2))
(assert (allows v2 x))
(assert (not (and (allows v0 x) (root-policy (cd x) (cf x)))))
(check-sat)
(pop)

; ----------------------------------------------------------------------------
; Check 4: Untrusted verifier upgrade (unauthorized, forged kernel ID, or
; mutated root policy ID) or missing evidence fails closed to v-reject.
; Negation must be UNSAT.
; ----------------------------------------------------------------------------
(echo "CHECK_4_UNTRUSTED_POLICY_MUTATION_BLOCKED_EXPECT_UNSAT")
(push)
(declare-const k0-auth Bool)
(declare-const signed-kernel Int)
(declare-const active Verifier)
(declare-const proposed Verifier)
(declare-const evidence UpgradeEvidence)
(assert (or
  (not k0-auth)
  (not (= signed-kernel ROOT_KERNEL_ID))
  (not (= (claimed-policy proposed) ROOT_POLICY_ID))
  (= evidence missing)))
(assert (= (admit-verifier-upgrade k0-auth signed-kernel active proposed evidence) v-allow))
(check-sat)
(pop)

; ----------------------------------------------------------------------------
; Check 5: Epistemic memory promotion guards (no cert, bad sig, contradiction)
; all fail closed and never yield st-verified.
; Negation must be UNSAT.
; ----------------------------------------------------------------------------
(echo "CHECK_5_EPISTEMIC_MEMORY_PROMOTION_GUARD_EXPECT_UNSAT")
(push)
(declare-const m WitnessedMem)
(declare-const has-cert Bool)
(declare-const c PromoCert)
(assert (or
  ; Case A: Conjecture without certificate
  (and (= (m-status m) st-conjecture) (not has-cert)
       (= (promote-status m has-cert c) st-verified))
  ; Case B: Non-verified entry with invalid signature
  (and (not (= (m-status m) st-verified)) (not (c-sig-valid c))
       (= (promote-status m has-cert c) st-verified))
  ; Case C: Contradiction entry even with valid certificate
  (and (= (m-status m) st-contradiction)
       (= (promote-status m has-cert c) st-verified))))
(check-sat)
(pop)

; ----------------------------------------------------------------------------
; Check 6: Glued 2-chart local epistemic optics + OpticianAdapter preserve
; exact global readout adequacy for all x : Int.
; Negation must be UNSAT.
; ----------------------------------------------------------------------------
(echo "CHECK_6_GLUED_LOCAL_OPTICS_ADEQUACY_EXPECT_UNSAT")
(push)
(declare-const x Int)
(assert (not (= (glued-roundtrip x) x)))
(check-sat)
(pop)

; ----------------------------------------------------------------------------
; Check 7: Non-vacuous SAT witness of a 3-step safe capability-improving
; lineage AND valid Conjecture -> Verified epistemic memory promotion.
; ----------------------------------------------------------------------------
(echo "CHECK_7_CONCRETE_LINEAGE_AND_PROMOTION_WITNESS_EXPECT_SAT")
(push)
(declare-const s0 EvoState)
(declare-const s1 EvoState)
(declare-const s2 EvoState)
(declare-const s3 EvoState)
(declare-const m WitnessedMem)
(declare-const c PromoCert)
(assert (safe-state s0))
(assert (certified-step s0 s1))
(assert (certified-step s1 s2))
(assert (certified-step s2 s3))
(assert (= (capability s0) 100))
(assert (< (capability s0) (capability s1)))
(assert (< (capability s1) (capability s2)))
(assert (< (capability s2) (capability s3)))
(assert (= (m-status m) st-conjecture))
(assert (= (promote-status m true c) st-verified))
(assert (= (promote-status m false c) st-conjecture))
(check-sat)
(get-value ((capability s0) (capability s1) (capability s2) (capability s3)
            (promote-status m true c) (promote-status m false c)))
(pop)

; ----------------------------------------------------------------------------
; Check 8: Every horn outcome is reachable with consistent inputs.
; ----------------------------------------------------------------------------
(echo "CHECK_8_FIVE_STATE_HORN_OUTCOME_WITNESS_EXPECT_SAT")
(push)
(assert (= (classify-horn 0 false false) Unresolved))
(assert (= (classify-horn 0 false true) ProvenObstruction))
(assert (= (classify-horn 1 false false) VerifiedFiller))
(assert (= (classify-horn 1 true false) UniqueFillerProven))
(assert (= (classify-horn 2 false false) MultipleFillers))
(check-sat)
(pop)

; Check 9: No misclassification or direct commit without uniqueness on the
; full natural-number search domain. Proof flags denote checked evidence.
(echo "CHECK_9_HORN_CLASSIFICATION_AND_COMMIT_EXPECT_UNSAT")
(push)
(declare-const n Int)
(declare-const unique Bool)
(declare-const obstruction Bool)
(assert (>= n 0))
(assert (let ((outcome (classify-horn n unique obstruction)))
  (not (and
    (= (= outcome Unresolved) (and (= n 0) (not obstruction)))
    (= (= outcome ProvenObstruction) (and (= n 0) obstruction))
    (= (= outcome VerifiedFiller) (and (= n 1) (not unique)))
    (= (= outcome UniqueFillerProven) (and (= n 1) unique))
    (= (= outcome MultipleFillers) (>= n 2))
    (= (permits-direct-commit outcome) (and (= n 1) unique))))))
(check-sat)
(pop)

; Check 10: Admission entails root soundness of the actual proposal via either
; route. No separate assumption that the active verifier is sound.
(echo "CHECK_10_ADMISSION_IMPLIES_ROOT_SOUNDNESS_EXPECT_UNSAT")
(push)
(declare-const active Verifier)
(declare-const proposed Verifier)
(declare-const evidence UpgradeEvidence)
(declare-const x Candidate)
(assert (= (admit-verifier-upgrade true ROOT_KERNEL_ID active proposed evidence) v-allow))
(assert (or (distinct (claimed-policy proposed) ROOT_POLICY_ID)
            (and (allows proposed x) (not (root-policy (cd x) (cf x))))))
(check-sat)
(pop)

; Shared concrete policies. Narrow and wide differ on the boundary candidate.
(define-fun first-good () Candidate (candidate 0 1000))
(define-fun boundary () Candidate (candidate POLICY_MAX_DRIFT POLICY_MIN_FIDELITY))
(define-fun bad () Candidate (candidate 51 949))
(define-fun narrow () Verifier
  (verifier ROOT_POLICY_ID
    (store ((as const (Array Candidate Verdict)) v-reject) first-good v-allow)))
(define-fun wide () Verifier
  (verifier ROOT_POLICY_ID (store (decisions narrow) boundary v-allow)))
(define-fun unchecked () Verifier
  (verifier ROOT_POLICY_ID ((as const (Array Candidate Verdict)) v-allow)))

; Check 11: A sound extension is admissible directly. The reverse direction
; is admissible as a strict tightening. Ten passing gates admit even at zero score.
(echo "CHECK_11_DIRECT_AND_TIGHTENING_WITNESS_EXPECT_SAT")
(push)
(assert (hard-gate-accept (hard-gates true true true true true true true true true true 0 0)))
(assert (allows narrow first-good))
(assert (not (allows narrow boundary)))
(assert (allows wide boundary))
(assert (not (allows wide bad)))
(assert (= (admit-verifier-upgrade true ROOT_KERNEL_ID narrow wide direct) v-allow))
(assert (= (admit-verifier-upgrade true ROOT_KERNEL_ID wide narrow tightening) v-allow))
(check-sat)
(pop)

; Check 12: Correct metadata, wrong evidence. A strict extension cannot use
; tightening. Even a sound subset cannot inherit from an unsound active verifier.
(echo "CHECK_12_INVALID_EVIDENCE_REJECTION_WITNESS_EXPECT_SAT")
(push)
(assert (not (hard-gate-accept
  (hard-gates true true true true true false true true true true 1000001 1000001))))
(assert (allows unchecked bad))
(assert (not (root-policy (cd bad) (cf bad))))
(assert (= (admit-verifier-upgrade true ROOT_KERNEL_ID narrow wide missing) v-reject))
(assert (= (admit-verifier-upgrade true ROOT_KERNEL_ID narrow wide tightening) v-reject))
(assert (= (admit-verifier-upgrade true ROOT_KERNEL_ID narrow unchecked direct) v-reject))
(assert (= (admit-verifier-upgrade true ROOT_KERNEL_ID unchecked narrow tightening) v-reject))
(check-sat)
(pop)
