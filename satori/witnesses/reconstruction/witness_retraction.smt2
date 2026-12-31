; ============================================================================
; Zen 8 / Satori — Witness-Augmented Encoding Retraction & Lossy Obstruction
; ============================================================================
; Formalizes Spec §4 (Witness-Augmented Encoding) over finite 4D semantic
; vectors x = (x0, x1, x2, x3) in Q^4:
;   - Lossy geometric projection E(x) = (x0 + x1, x2 + x3) in Q^2
;   - Off-shell residual witness W(x) = (x0 - x1, x2 - x3) in Q^2
;   - Augmented encoding E_tilde(x) = (E(x), W(x)) in Q^2 x Q^2
;   - Constructive decoder D((e0, e1), (w0, w1)) =
;       ((e0 + w0)/2, (e0 - w0)/2, (e1 + w1)/2, (e1 - w1)/2)
;
; Machine-checked obligations:
;   1. [unsat] Exact retraction: forall x in Q^4, D(E_tilde(x)) = x
;   2. [unsat] Augmented injectivity: forall x y, E_tilde(x) = E_tilde(y) => x = y
;   3. [sat]   Lossy non-injectivity witness: exists x != y with E(x) = E(y)
;   4. [unsat] Lossy retraction obstruction: no function D0 : Q^2 -> Q^4 can
;              invert E on all semantic vectors
; ============================================================================

(set-logic ALL)
(set-option :produce-models true)

(declare-datatypes ((Vec4 0) (Vec2 0)) (
  ((vec4 (v0 Real) (v1 Real) (v2 Real) (v3 Real)))
  ((vec2 (u0 Real) (u1 Real)))
))

(define-fun encode ((x Vec4)) Vec2
  (vec2 (+ (v0 x) (v1 x)) (+ (v2 x) (v3 x))))

(define-fun witness ((x Vec4)) Vec2
  (vec2 (- (v0 x) (v1 x)) (- (v2 x) (v3 x))))

(define-fun decode ((e Vec2) (w Vec2)) Vec4
  (vec4
    (/ (+ (u0 e) (u0 w)) 2.0)
    (/ (- (u0 e) (u0 w)) 2.0)
    (/ (+ (u1 e) (u1 w)) 2.0)
    (/ (- (u1 e) (u1 w)) 2.0)))

; ----------------------------------------------------------------------------
; Check 1: Universal exact retraction D(E(x), W(x)) = x
; Negation must be UNSAT.
; ----------------------------------------------------------------------------
(echo "CHECK_1_EXACT_RETRACTION_EXPECT_UNSAT")
(push)
(declare-const x Vec4)
(assert (not (= (decode (encode x) (witness x)) x)))
(check-sat)
(pop)

; ----------------------------------------------------------------------------
; Check 2: Universal injectivity of witness-augmented encoding E_tilde
; Negation must be UNSAT.
; ----------------------------------------------------------------------------
(echo "CHECK_2_AUGMENTED_INJECTIVITY_EXPECT_UNSAT")
(push)
(declare-const x Vec4)
(declare-const y Vec4)
(assert (= (encode x) (encode y)))
(assert (= (witness x) (witness y)))
(assert (not (= x y)))
(check-sat)
(pop)

; ----------------------------------------------------------------------------
; Check 3: Constructive counterexample when residual witness W is discarded
; Must be SAT with explicit colliding pair x != y such that E(x) = E(y).
; ----------------------------------------------------------------------------
(echo "CHECK_3_LOSSY_NON_INJECTIVITY_WITNESS_EXPECT_SAT")
(push)
(declare-const x Vec4)
(declare-const y Vec4)
(assert (= (encode x) (encode y)))
(assert (not (= x y)))
(assert (= (v0 x) 1.0))
(assert (= (v1 x) 0.0))
(assert (= (v2 x) 0.0))
(assert (= (v3 x) 0.0))
(assert (= (v0 y) 0.0))
(check-sat)
(get-value (x y (encode x) (encode y) (witness x) (witness y)))
(pop)

; ----------------------------------------------------------------------------
; Check 4: Non-existence of any lossy decoder D0 : Vec2 -> Vec4 inverting E
; Must be UNSAT.
; ----------------------------------------------------------------------------
(echo "CHECK_4_LOSSY_RETRACTION_OBSTRUCTION_EXPECT_UNSAT")
(push)
(declare-fun D0 (Vec2) Vec4)
(define-fun xa () Vec4 (vec4 1.0 0.0 0.0 0.0))
(define-fun xb () Vec4 (vec4 0.0 1.0 0.0 0.0))
(assert (= (D0 (encode xa)) xa))
(assert (= (D0 (encode xb)) xb))
(check-sat)
(pop)
