; ============================================================================
; Zen 8 / Satori — Finite 2-Simplex Horn Filler & Incompatible-Constraint
;                  Obstruction (Lambda^2_1 -> X)
; ============================================================================
; Formalizes Spec §6 & §8 (Horn-Filling Problem & Obstruction Taxonomy)
; for a 2-horn h : Lambda^2_1 -> X with vertices (v0, v1, v2), given two
; present 1-faces:
;   - d2 = f01 : v0 -> v1  (geometric displacement delta01, witness res01)
;   - d0 = f12 : v1 -> v2  (geometric displacement delta12, witness res12)
; and missing 1-face:
;   - d1 = f02 : v0 -> v2  (to be filled as h_bar : Delta^2 -> X)
;
; Coherence condition for 2-simplex filler:
;   1. Boundary compatibility on geometric projections:
;        E(v1) = E(v0) + delta01,  E(v2) = E(v1) + delta12
;   2. Boundary compatibility on off-shell residual witnesses:
;        W(v1) = W(v0) + res01,    W(v2) = W(v1) + res12
;   3. Simplex 2-cocycle composition:
;        delta02 = delta01 + delta12,  res02 = res01 + res12
;   4. Semantic fidelity constraint on reconstructed target:
;        D(E(v0) + delta02, W(v0) + res02) = v2
;      plus domain semantic predicate P_sem(f02).
;
; Machine-checked obligations:
;   1. [sat]   Constructive filler existence for coherent Lambda^2_1 horn
;   2. [unsat] Universal uniqueness of coherent filler given fixed horn faces
;   3. [unsat] Universal semantic fidelity of coherent filler:
;              D(E(v0) + delta02, W(v0) + res02) = v2
;   4. [unsat] First-class obstruction: incompatible semantic constraint
;              violating descent yields UNSAT (no filler exists)
; ============================================================================

(set-logic ALL)
(set-option :produce-models true)

(declare-datatypes ((Vec4 0) (Vec2 0) (Edge 0)) (
  ((vec4 (v0 Real) (v1 Real) (v2 Real) (v3 Real)))
  ((vec2 (u0 Real) (u1 Real)))
  ((edge (delta Vec2) (res Vec2)))
))

(define-fun v2-add ((a Vec2) (b Vec2)) Vec2
  (vec2 (+ (u0 a) (u0 b)) (+ (u1 a) (u1 b))))

(define-fun v2-sub ((a Vec2) (b Vec2)) Vec2
  (vec2 (- (u0 a) (u0 b)) (- (u1 a) (u1 b))))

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

(define-fun valid-edge ((src Vec4) (dst Vec4) (f Edge)) Bool
  (and
    (= (v2-add (encode src) (delta f)) (encode dst))
    (= (v2-add (witness src) (res f)) (witness dst))))

(define-fun is-filler ((x0 Vec4) (x1 Vec4) (x2 Vec4)
                       (f01 Edge) (f12 Edge) (f02 Edge)) Bool
  (and
    (valid-edge x0 x1 f01)
    (valid-edge x1 x2 f12)
    (= (delta f02) (v2-add (delta f01) (delta f12)))
    (= (res f02) (v2-add (res f01) (res f12)))
    (= (decode (v2-add (encode x0) (delta f02))
               (v2-add (witness x0) (res f02)))
       x2)))

; ----------------------------------------------------------------------------
; Check 1: Constructive filler synthesis on a concrete coherent Lambda^2_1 horn
; Must be SAT with explicit synthesized filler f02.
; ----------------------------------------------------------------------------
(echo "CHECK_1_CONSTRUCTIVE_HORN_FILLER_EXPECT_SAT")
(push)
(define-fun x0 () Vec4 (vec4 1.0 2.0 3.0 4.0))
(define-fun x1 () Vec4 (vec4 2.0 1.0 5.0 2.0))
(define-fun x2 () Vec4 (vec4 4.0 3.0 6.0 1.0))
(define-fun f01 () Edge (edge (v2-sub (encode x1) (encode x0))
                              (v2-sub (witness x1) (witness x0))))
(define-fun f12 () Edge (edge (v2-sub (encode x2) (encode x1))
                              (v2-sub (witness x2) (witness x1))))
(declare-const f02 Edge)
(assert (is-filler x0 x1 x2 f01 f12 f02))
; Semantic admissibility bound: total L1 geometric drift <= 10
(assert (<= (+ (u0 (delta f02)) (u1 (delta f02))) 10.0))
(check-sat)
(get-value (f02))
(pop)

; ----------------------------------------------------------------------------
; Check 2: Universal uniqueness of coherent filler for any valid Lambda^2_1 horn
; Negation must be UNSAT.
; ----------------------------------------------------------------------------
(echo "CHECK_2_FILLER_UNIQUENESS_EXPECT_UNSAT")
(push)
(declare-const x0 Vec4)
(declare-const x1 Vec4)
(declare-const x2 Vec4)
(declare-const f01 Edge)
(declare-const f12 Edge)
(declare-const f02a Edge)
(declare-const f02b Edge)
(assert (is-filler x0 x1 x2 f01 f12 f02a))
(assert (is-filler x0 x1 x2 f01 f12 f02b))
(assert (not (= f02a f02b)))
(check-sat)
(pop)

; ----------------------------------------------------------------------------
; Check 3: Universal semantic fidelity — cocycle composition implies exact
;          reconstruction of target vertex x2
; Negation must be UNSAT.
; ----------------------------------------------------------------------------
(echo "CHECK_3_UNIVERSAL_SEMANTIC_FIDELITY_EXPECT_UNSAT")
(push)
(declare-const x0 Vec4)
(declare-const x1 Vec4)
(declare-const x2 Vec4)
(declare-const f01 Edge)
(declare-const f12 Edge)
(assert (valid-edge x0 x1 f01))
(assert (valid-edge x1 x2 f12))
(define-fun d02 () Vec2 (v2-add (delta f01) (delta f12)))
(define-fun r02 () Vec2 (v2-add (res f01) (res f12)))
(assert (not (= (decode (v2-add (encode x0) d02)
                        (v2-add (witness x0) r02))
                x2)))
(check-sat)
(pop)

; ----------------------------------------------------------------------------
; Check 4: First-class Obstruction — incompatible semantic constraints
; Horn boundary forces delta02.u0 = 4.0 (since E(x2).u0 - E(x0).u0 = 7 - 3 = 4),
; while an incompatible semantic policy constraint demands delta02.u0 <= 2.0.
; Must be UNSAT (proving no coherent filler satisfies both).
; ----------------------------------------------------------------------------
(echo "CHECK_4_INCOMPATIBLE_CONSTRAINT_OBSTRUCTION_EXPECT_UNSAT")
(push)
(define-fun x0 () Vec4 (vec4 1.0 2.0 3.0 4.0))
(define-fun x1 () Vec4 (vec4 2.0 1.0 5.0 2.0))
(define-fun x2 () Vec4 (vec4 4.0 3.0 6.0 1.0))
(define-fun f01 () Edge (edge (v2-sub (encode x1) (encode x0))
                              (v2-sub (witness x1) (witness x0))))
(define-fun f12 () Edge (edge (v2-sub (encode x2) (encode x1))
                              (v2-sub (witness x2) (witness x1))))
(declare-const f02 Edge)
(assert (is-filler x0 x1 x2 f01 f12 f02))
; Incompatible semantic constraint violating geometric boundary
(assert (<= (u0 (delta f02)) 2.0))
(check-sat)
(pop)
