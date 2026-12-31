; ============================================================================
; Zen 8 / Satori — Artificial Society: Epistemic Inhabitation & Back-Translation,
;                  Emergent Collective Epistemology, and Stratified
;                  Self-Bootstrapping Symbolic Packets ("Mathematical Storms")
; ============================================================================
; Machine-checked obligations:
;   1. [unsat] Universal epistemic inhabitation & back-translation validity:
;              soundness of B + validity reflection of lens => ValidA(G(q))
;   2. [unsat] Isolation obstruction: neither AgentFormalist ({P}, {P->Q})
;              nor AgentGeometer ({}, {Q->R}) alone can derive R
;   3. [sat]   Superadditive emergent collective epistemology: composed society
;              SocietyCompose(AgentFormalist, AgentGeometer) derives R via
;              P -> Q -> R
;   4. [unsat] Universal stratified bootstrap soundness: solving tiers 0..2
;              deterministically reconstructs exact tier-3 payload p3
;   5. [unsat] Universal stratified bootstrap fail-closed security: leaving
;              tier 1 unsolved (missing or wrong key) locks tiers 2 and 3
;   6. [sat]   Concrete 3-tier self-bootstrapping symbolic packet witness
; ============================================================================

(set-logic ALL)
(set-option :produce-models true)

(declare-sort PropA 0)
(declare-sort PropB 0)

(declare-fun ValidA (PropA) Bool)
(declare-fun ValidB (PropB) Bool)
(declare-fun DerivB (PropB) Bool)
(declare-fun backTranslate (PropB) PropA)

(declare-datatypes ((Atom 0) (OptInt 0)) (
  ((P) (Q) (R))
  ((none) (some (val Int)))
))

; ----------------------------------------------------------------------------
; Check 1: Universal epistemic inhabitation & back-translation validity
; If EB is sound (DerivB q => ValidB q) and lens reflects validity
; (ValidB q => ValidA (backTranslate q)), then DerivB q => ValidA (backTranslate q).
; Negation must be UNSAT.
; ----------------------------------------------------------------------------
(echo "CHECK_1_EPISTEMIC_INHABITATION_BACK_TRANSLATION_EXPECT_UNSAT")
(push)
(assert (forall ((q PropB)) (=> (DerivB q) (ValidB q))))
(assert (forall ((q PropB)) (=> (ValidB q) (ValidA (backTranslate q)))))
(declare-const q0 PropB)
(assert (DerivB q0))
(assert (not (ValidA (backTranslate q0))))
(check-sat)
(pop)

; ----------------------------------------------------------------------------
; Deductive-step encodings for AgentFormalist, AgentGeometer, and SocietyCompose
; Each step checks membership in the agent's axiom set or Horn rule table.
; ----------------------------------------------------------------------------
(define-fun formalist-ax ((a Atom)) Bool (= a P))
(define-fun formalist-rule ((a Atom) (b Atom)) Bool (and (= a P) (= b Q)))

(define-fun geometer-ax ((a Atom)) Bool false)
(define-fun geometer-rule ((a Atom) (b Atom)) Bool (and (= a Q) (= b R)))

(define-fun society-ax ((a Atom)) Bool (or (formalist-ax a) (geometer-ax a)))
(define-fun society-rule ((a Atom) (b Atom)) Bool
  (or (formalist-rule a b) (geometer-rule a b)))

; ----------------------------------------------------------------------------
; Check 2: Isolation obstruction — neither AgentFormalist nor AgentGeometer
; alone can derive R (proved via closed-invariant deductive models: there is
; NO derivation trace under Formalist alone or Geometer alone reaching R).
; Any invariant set S containing an agent's axioms and closed under its rules
; contains every derivable atom; for both Formalist and Geometer, S = {P, Q}
; (resp. {}) is closed and excludes R. Negation of obstruction must be UNSAT.
; ----------------------------------------------------------------------------
(echo "CHECK_2_SEPARATE_AGENTS_OBSTRUCTION_EXPECT_UNSAT")
(push)
(define-fun invF ((a Atom)) Bool (or (= a P) (= a Q)))
(define-fun invG ((a Atom)) Bool false)
; Assert that either invF fails to be deductively closed for Formalist,
; or invF contains R, or invG fails to be deductively closed for Geometer,
; or invG contains R.
(assert (or
  (not (forall ((a Atom)) (=> (formalist-ax a) (invF a))))
  (not (forall ((a Atom) (b Atom)) (=> (and (invF a) (formalist-rule a b)) (invF b))))
  (invF R)
  (not (forall ((a Atom)) (=> (geometer-ax a) (invG a))))
  (not (forall ((a Atom) (b Atom)) (=> (and (invG a) (geometer-rule a b)) (invG b))))
  (invG R)))
(check-sat)
(pop)

; ----------------------------------------------------------------------------
; Check 3: Superadditive emergent collective epistemology
; SocietyCompose(AgentFormalist, AgentGeometer) derives R via a valid
; constructive proof trace (step0=P, step1=Q, step2=R).
; Must be SAT with explicit derivation trace witness.
; ----------------------------------------------------------------------------
(echo "CHECK_3_COLLECTIVE_SOCIETY_EMERGENCE_EXPECT_SAT")
(push)
(declare-const step0 Atom)
(declare-const step1 Atom)
(declare-const step2 Atom)
(assert (society-ax step0))
(assert (society-rule step0 step1))
(assert (society-rule step1 step2))
(assert (= step2 R))
(check-sat)
(get-value (step0 step1 step2))
(pop)

; ----------------------------------------------------------------------------
; Stratified Self-Bootstrapping Symbolic Packet Model (Tiers 0 -> 1 -> 2 -> 3)
; ----------------------------------------------------------------------------
(define-fun expected-key ((i Int) (st Int)) Int
  (+ st (* (+ i 1) 3)))

(define-fun decode-next ((i Int) (st Int) (key OptInt) (payload Int)) OptInt
  (ite (= key (some (expected-key i st)))
       (some payload)
       none))

(define-fun next-opt-state ((stOpt OptInt) (i Int) (key OptInt) (payload Int)) OptInt
  (ite (= stOpt none)
       none
       (ite (= (decode-next i (val stOpt) key payload) none)
            none
            (some (+ (val stOpt) payload)))))

(define-fun unlock-tier ((stOpt OptInt) (i Int) (key OptInt) (payload Int)) OptInt
  (ite (= stOpt none)
       none
       (decode-next i (val stOpt) key payload)))

; ----------------------------------------------------------------------------
; Check 4: Universal stratified bootstrap soundness
; For ALL seeds and tier payloads (p1, p2, p3), solving tiers 0, 1, 2 with
; their canonical keys deterministically reconstructs tier 3's exact payload p3.
; Negation must be UNSAT.
; ----------------------------------------------------------------------------
(echo "CHECK_4_STRATIFIED_BOOTSTRAP_SOUNDNESS_EXPECT_UNSAT")
(push)
(declare-const seed Int)
(declare-const p1 Int)
(declare-const p2 Int)
(declare-const p3 Int)
(define-fun st0 () OptInt (some seed))
(define-fun k0 () OptInt (some (expected-key 0 seed)))
(define-fun st1 () OptInt (next-opt-state st0 0 k0 p1))
(define-fun k1 () OptInt (some (expected-key 1 (+ seed p1))))
(define-fun st2 () OptInt (next-opt-state st1 1 k1 p2))
(define-fun k2 () OptInt (some (expected-key 2 (+ (+ seed p1) p2))))
(define-fun out3 () OptInt (unlock-tier st2 2 k2 p3))
(assert (not (and
  (= st1 (some (+ seed p1)))
  (= st2 (some (+ (+ seed p1) p2)))
  (= out3 (some p3)))))
(check-sat)
(pop)

; ----------------------------------------------------------------------------
; Check 5: Universal stratified bootstrap fail-closed security
; If tier 1 is unsolved (key k1 != some(expected-key 1 st1)), both tier 2
; and tier 3 MUST fail closed to none regardless of k2.
; Negation must be UNSAT.
; ----------------------------------------------------------------------------
(echo "CHECK_5_STRATIFIED_BOOTSTRAP_FAIL_CLOSED_EXPECT_UNSAT")
(push)
(declare-const seed Int)
(declare-const p1 Int)
(declare-const p2 Int)
(declare-const p3 Int)
(declare-const k1 OptInt)
(declare-const k2 OptInt)
(define-fun st0 () OptInt (some seed))
(define-fun k0 () OptInt (some (expected-key 0 seed)))
(define-fun st1 () OptInt (next-opt-state st0 0 k0 p1))
(assert (not (= k1 (some (expected-key 1 (+ seed p1))))))
(define-fun out2 () OptInt (unlock-tier st1 1 k1 p2))
(define-fun st2 () OptInt (next-opt-state st1 1 k1 p2))
(define-fun out3 () OptInt (unlock-tier st2 2 k2 p3))
(assert (not (and (= out2 none) (= st2 none) (= out3 none))))
(check-sat)
(pop)

; ----------------------------------------------------------------------------
; Check 6: Concrete 3-tier self-bootstrapping symbolic packet witness
; seed=7, p1=16, p2=27, p3=38 => unlocked tier 3 payload = some 38,
; while omitting tier 1's key locks tiers 2 and 3 to none.
; Must be SAT.
; ----------------------------------------------------------------------------
(echo "CHECK_6_STRATIFIED_BOOTSTRAP_CONCRETE_WITNESS_EXPECT_SAT")
(push)
(define-fun seed () Int 7)
(define-fun p1 () Int 16)
(define-fun p2 () Int 27)
(define-fun p3 () Int 38)
(define-fun st1 () OptInt (next-opt-state (some seed) 0 (some (expected-key 0 seed)) p1))
(define-fun st2 () OptInt (next-opt-state st1 1 (some (expected-key 1 (+ seed p1))) p2))
(define-fun out3 () OptInt (unlock-tier st2 2 (some (expected-key 2 (+ (+ seed p1) p2))) p3))
(define-fun broken_out2 () OptInt (unlock-tier st1 1 none p2))
(define-fun broken_st2 () OptInt (next-opt-state st1 1 none p2))
(define-fun broken_out3 () OptInt (unlock-tier broken_st2 2 (some (expected-key 2 (+ (+ seed p1) p2))) p3))
(assert (= out3 (some 38)))
(assert (= broken_out2 none))
(assert (= broken_out3 none))
(check-sat)
(get-value (st1 st2 out3 broken_out2 broken_out3))
(pop)
