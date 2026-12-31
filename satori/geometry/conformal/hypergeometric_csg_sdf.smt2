; ============================================================================
; Zen 8 / Satori — Hypergeometric Conformal CSG & Signed Distance Field
;                  Lexicon Unioning ("Mathematical Storms" Formalization)
; ============================================================================
; Formalizes Q-valued (exact Real arithmetic) Signed Distance Fields (SDFs)
; with membership convention f(x) <= 0 (interior < 0, boundary = 0,
; exterior > 0) and exact CSG operations:
;   - csg-union(a, b)     = min(a, b)
;   - csg-intersect(a, b) = max(a, b)
;   - csg-comp(a)         = -a
;   - csg-diff(a, b)      = max(a, -b)
;   - conformal-ball-sdf(p, c, r) = (p.x - c.x)^2 + (p.y - c.y)^2 - r^2
;
; Machine-checked obligations:
;   1. [unsat] Universal CSG algebra laws (union/intersect comm, assoc, idem,
;              and both De Morgan laws) over all Real SDF values
;   2. [unsat] Universal CSG union membership preservation:
;              (a <= 0 \/ b <= 0) <=> (csg-union(a, b) <= 0)
;   3. [unsat] Universal CSG intersection & difference membership laws:
;              (a <= 0 /\ b <= 0) <=> (csg-intersect(a, b) <= 0)
;              (a <= 0 /\ 0 <= b) <=> (csg-diff(a, b) <= 0)
;   4. [unsat] Universal conformal ball exact containment equivalence:
;              dist^2(p, c) <= r^2 <=> conformal-ball-sdf(p, c, r) <= 0
;   5. [sat]   Concrete 2-ball conformal lexicon union witness (B1 at (0,0)
;              r=2, B2 at (6,0) r=2) with exclusive interior witnesses pA, pB
;              and exterior witness pOut
; ============================================================================

(set-logic ALL)
(set-option :produce-models true)

(define-fun csg-union ((a Real) (b Real)) Real
  (ite (<= a b) a b))

(define-fun csg-intersect ((a Real) (b Real)) Real
  (ite (<= a b) b a))

(define-fun csg-comp ((a Real)) Real
  (- a))

(define-fun csg-diff ((a Real) (b Real)) Real
  (csg-intersect a (csg-comp b)))

(define-fun dist-sq-2d ((px Real) (py Real) (cx Real) (cy Real)) Real
  (+ (* (- px cx) (- px cx)) (* (- py cy) (- py cy))))

(define-fun conformal-ball-sdf ((px Real) (py Real) (cx Real) (cy Real) (r Real)) Real
  (- (dist-sq-2d px py cx cy) (* r r)))

; ----------------------------------------------------------------------------
; Check 1: Universal CSG lattice & De Morgan laws over Q/Real SDF values
; Negation must be UNSAT.
; ----------------------------------------------------------------------------
(echo "CHECK_1_CSG_ALGEBRA_LAWS_EXPECT_UNSAT")
(push)
(declare-const a Real)
(declare-const b Real)
(declare-const c Real)
(assert (not (and
  (= (csg-union a b) (csg-union b a))
  (= (csg-union (csg-union a b) c) (csg-union a (csg-union b c)))
  (= (csg-union a a) a)
  (= (csg-intersect a b) (csg-intersect b a))
  (= (csg-intersect (csg-intersect a b) c) (csg-intersect a (csg-intersect b c)))
  (= (csg-intersect a a) a)
  (= (csg-comp (csg-union a b)) (csg-intersect (csg-comp a) (csg-comp b)))
  (= (csg-comp (csg-intersect a b)) (csg-union (csg-comp a) (csg-comp b))))))
(check-sat)
(pop)

; ----------------------------------------------------------------------------
; Check 2: Universal CSG union membership preservation
; (a <= 0 \/ b <= 0) <=> (csg-union(a, b) <= 0)
; Negation must be UNSAT.
; ----------------------------------------------------------------------------
(echo "CHECK_2_CSG_UNION_MEMBERSHIP_PRESERVATION_EXPECT_UNSAT")
(push)
(declare-const a Real)
(declare-const b Real)
(assert (not (= (or (<= a 0.0) (<= b 0.0))
                (<= (csg-union a b) 0.0))))
(check-sat)
(pop)

; ----------------------------------------------------------------------------
; Check 3: Universal CSG intersection & difference membership laws
; Negation must be UNSAT.
; ----------------------------------------------------------------------------
(echo "CHECK_3_CSG_INTERSECT_AND_DIFF_MEMBERSHIP_EXPECT_UNSAT")
(push)
(declare-const a Real)
(declare-const b Real)
(assert (not (and
  (= (and (<= a 0.0) (<= b 0.0)) (<= (csg-intersect a b) 0.0))
  (= (and (<= a 0.0) (<= 0.0 b)) (<= (csg-diff a b) 0.0)))))
(check-sat)
(pop)

; ----------------------------------------------------------------------------
; Check 4: Universal conformal ball containment equivalence
; dist^2(p, c) <= r^2 <=> conformal-ball-sdf(p, c, r) <= 0
; Negation must be UNSAT.
; ----------------------------------------------------------------------------
(echo "CHECK_4_CONFORMAL_BALL_CONTAINMENT_EXPECT_UNSAT")
(push)
(declare-const px Real)
(declare-const py Real)
(declare-const cx Real)
(declare-const cy Real)
(declare-const r Real)
(assert (not (= (<= (dist-sq-2d px py cx cy) (* r r))
                (<= (conformal-ball-sdf px py cx cy r) 0.0))))
(check-sat)
(pop)

; ----------------------------------------------------------------------------
; Check 5: Concrete 2-ball conformal lexicon union witness
; Ball A at (0,0) radius 2, Ball B at (6,0) radius 2.
; Witness points pA=(1,0), pB=(5,0), pOut=(3,0).
; Must be SAT.
; ----------------------------------------------------------------------------
(echo "CHECK_5_TWO_BALL_LEXICON_UNION_WITNESS_EXPECT_SAT")
(push)
(declare-const pAx Real) (declare-const pAy Real)
(declare-const pBx Real) (declare-const pBy Real)
(declare-const pOx Real) (declare-const pOy Real)
(assert (= pAx 1.0)) (assert (= pAy 0.0))
(assert (= pBx 5.0)) (assert (= pBy 0.0))
(assert (= pOx 3.0)) (assert (= pOy 0.0))
(define-fun fA_pA () Real (conformal-ball-sdf pAx pAy 0.0 0.0 2.0))
(define-fun fB_pA () Real (conformal-ball-sdf pAx pAy 6.0 0.0 2.0))
(define-fun fA_pB () Real (conformal-ball-sdf pBx pBy 0.0 0.0 2.0))
(define-fun fB_pB () Real (conformal-ball-sdf pBx pBy 6.0 0.0 2.0))
(define-fun fA_pO () Real (conformal-ball-sdf pOx pOy 0.0 0.0 2.0))
(define-fun fB_pO () Real (conformal-ball-sdf pOx pOy 6.0 0.0 2.0))
(assert (<= fA_pA 0.0))
(assert (> fB_pA 0.0))
(assert (<= (csg-union fA_pA fB_pA) 0.0))
(assert (> fA_pB 0.0))
(assert (<= fB_pB 0.0))
(assert (<= (csg-union fA_pB fB_pB) 0.0))
(assert (> fA_pO 0.0))
(assert (> fB_pO 0.0))
(assert (> (csg-union fA_pO fB_pO) 0.0))
(check-sat)
(get-value (fA_pA fB_pA (csg-union fA_pA fB_pA) fA_pB fB_pB (csg-union fA_pB fB_pB) fA_pO fB_pO (csg-union fA_pO fB_pO)))
(pop)
