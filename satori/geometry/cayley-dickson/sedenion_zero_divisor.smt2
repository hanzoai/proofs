; ============================================================================
; Zen 8 / Satori — Cayley-Dickson Tower: H Associativity, O Non-Associativity,
;                  and Exact 16D Sedenion Zero-Divisor Obstruction
; ============================================================================
; Formalizes Spec §3 & §8 (Cayley-Dickson constructions & algebraic degeneracy)
; using exact recursive integer Cayley-Dickson doubling:
;   (a, b) * (c, d) = (a*c - conj(d)*b, d*a + b*conj(c))
;   conj(a, b)      = (conj(a), -b)
;   normSq(a, b)    = normSq(a) + normSq(b)
;
; Tower:
;   C = CD(Z)    (dim 2, commutative, associative, normed division algebra)
;   H = CD(C)    (dim 4, non-commutative, associative, normed division algebra)
;   O = CD(H)    (dim 8, non-associative, alternative, normed division algebra)
;   S = CD(O)    (dim 16, non-alternative, HAS ZERO DIVISORS)
;
; Machine-checked obligations:
;   1. [unsat] Octonion non-associativity: (e1 * e2) * e4 != e1 * (e2 * e4)
;   2. [unsat] Canonical sedenion zero-divisor obstruction:
;              a = e3 + e10, b = e6 - e15 satisfy ||a||^2 = 2, ||b||^2 = 2,
;              and a * b = 0 (proving norm-multiplicativity failure in S)
;   3. [sat]   Constructive SMT synthesis of a non-trivial sedenion zero-divisor
;              pair (a, b) with ||a||^2 > 0, ||b||^2 > 0, a * b = 0
;   4. [unsat] Quaternion associativity on canonical non-commuting triple
;              (i, j, k) and concrete non-commutativity i*j != j*i
; ============================================================================

(set-logic ALL)
(set-option :produce-models true)

; --- Dimension 2: Complex numbers C over Z ---
(declare-datatypes ((C 0)) (((mkC (c0 Int) (c1 Int)))))

(define-fun c-zero () C (mkC 0 0))
(define-fun c-one  () C (mkC 1 0))
(define-fun c-add ((x C) (y C)) C
  (mkC (+ (c0 x) (c0 y)) (+ (c1 x) (c1 y))))
(define-fun c-sub ((x C) (y C)) C
  (mkC (- (c0 x) (c0 y)) (- (c1 x) (c1 y))))
(define-fun c-neg ((x C)) C
  (mkC (- (c0 x)) (- (c1 x))))
(define-fun c-conj ((x C)) C
  (mkC (c0 x) (- (c1 x))))
(define-fun c-mul ((x C) (y C)) C
  (mkC (- (* (c0 x) (c0 y)) (* (c1 y) (c1 x)))
       (+ (* (c1 y) (c0 x)) (* (c1 x) (c0 y)))))
(define-fun c-norm2 ((x C)) Int
  (+ (* (c0 x) (c0 x)) (* (c1 x) (c1 x))))

; --- Dimension 4: Quaternions H = CD(C) ---
(declare-datatypes ((H 0)) (((mkH (h0 C) (h1 C)))))

(define-fun h-zero () H (mkH c-zero c-zero))
(define-fun h-add ((x H) (y H)) H
  (mkH (c-add (h0 x) (h0 y)) (c-add (h1 x) (h1 y))))
(define-fun h-sub ((x H) (y H)) H
  (mkH (c-sub (h0 x) (h0 y)) (c-sub (h1 x) (h1 y))))
(define-fun h-neg ((x H)) H
  (mkH (c-neg (h0 x)) (c-neg (h1 x))))
(define-fun h-conj ((x H)) H
  (mkH (c-conj (h0 x)) (c-neg (h1 x))))
(define-fun h-mul ((x H) (y H)) H
  (mkH (c-sub (c-mul (h0 x) (h0 y)) (c-mul (c-conj (h1 y)) (h1 x)))
       (c-add (c-mul (h1 y) (h0 x)) (c-mul (h1 x) (c-conj (h0 y))))))
(define-fun h-norm2 ((x H)) Int
  (+ (c-norm2 (h0 x)) (c-norm2 (h1 x))))

; --- Dimension 8: Octonions O = CD(H) ---
(declare-datatypes ((O 0)) (((mkO (o0 H) (o1 H)))))

(define-fun o-zero () O (mkO h-zero h-zero))
(define-fun o-add ((x O) (y O)) O
  (mkO (h-add (o0 x) (o0 y)) (h-add (o1 x) (o1 y))))
(define-fun o-sub ((x O) (y O)) O
  (mkO (h-sub (o0 x) (o0 y)) (h-sub (o1 x) (o1 y))))
(define-fun o-neg ((x O)) O
  (mkO (h-neg (o0 x)) (h-neg (o1 x))))
(define-fun o-conj ((x O)) O
  (mkO (h-conj (o0 x)) (h-neg (o1 x))))
(define-fun o-mul ((x O) (y O)) O
  (mkO (h-sub (h-mul (o0 x) (o0 y)) (h-mul (h-conj (o1 y)) (o1 x)))
       (h-add (h-mul (o1 y) (o0 x)) (h-mul (o1 x) (h-conj (o0 y))))))
(define-fun o-norm2 ((x O)) Int
  (+ (h-norm2 (o0 x)) (h-norm2 (o1 x))))

; --- Dimension 16: Sedenions S = CD(O) ---
(declare-datatypes ((S 0)) (((mkS (s0 O) (s1 O)))))

(define-fun s-zero () S (mkS o-zero o-zero))
(define-fun s-add ((x S) (y S)) S
  (mkS (o-add (s0 x) (s0 y)) (o-add (s1 x) (s1 y))))
(define-fun s-sub ((x S) (y S)) S
  (mkS (o-sub (s0 x) (s0 y)) (o-sub (s1 x) (s1 y))))
(define-fun s-mul ((x S) (y S)) S
  (mkS (o-sub (o-mul (s0 x) (s0 y)) (o-mul (o-conj (s1 y)) (s1 x)))
       (o-add (o-mul (s1 y) (s0 x)) (o-mul (s1 x) (o-conj (s0 y))))))
(define-fun s-norm2 ((x S)) Int
  (+ (o-norm2 (s0 x)) (o-norm2 (s1 x))))

; --- Canonical basis elements ---
(define-fun h-e0 () H (mkH (mkC 1 0) (mkC 0 0)))
(define-fun h-e1 () H (mkH (mkC 0 1) (mkC 0 0)))
(define-fun h-e2 () H (mkH (mkC 0 0) (mkC 1 0)))
(define-fun h-e3 () H (mkH (mkC 0 0) (mkC 0 1)))

(define-fun o-e0 () O (mkO h-e0 h-zero))
(define-fun o-e1 () O (mkO h-e1 h-zero))
(define-fun o-e2 () O (mkO h-e2 h-zero))
(define-fun o-e3 () O (mkO h-e3 h-zero))
(define-fun o-e4 () O (mkO h-zero h-e0))
(define-fun o-e5 () O (mkO h-zero h-e1))
(define-fun o-e6 () O (mkO h-zero h-e2))
(define-fun o-e7 () O (mkO h-zero h-e3))

(define-fun s-e3  () S (mkS o-e3 o-zero))
(define-fun s-e6  () S (mkS o-e6 o-zero))
(define-fun s-e10 () S (mkS o-zero o-e2))
(define-fun s-e15 () S (mkS o-zero o-e7))

; ----------------------------------------------------------------------------
; Check 1: Octonion non-associativity: (e1 * e2) * e4 != e1 * (e2 * e4)
; Asserting equality must be UNSAT.
; ----------------------------------------------------------------------------
(echo "CHECK_1_OCTONION_NON_ASSOCIATIVITY_EXPECT_UNSAT")
(push)
(assert (= (o-mul (o-mul o-e1 o-e2) o-e4)
           (o-mul o-e1 (o-mul o-e2 o-e4))))
(check-sat)
(pop)

; ----------------------------------------------------------------------------
; Check 2: Exact canonical sedenion zero-divisor obstruction
;   a = e3 + e10, b = e6 - e15
;   ||a||^2 = 2 > 0, ||b||^2 = 2 > 0, yet a * b = 0 (and ||a*b||^2 = 0 != 4).
; Negation must be UNSAT.
; ----------------------------------------------------------------------------
(echo "CHECK_2_SEDENION_CANONICAL_ZERO_DIVISOR_EXPECT_UNSAT")
(push)
(define-fun a0 () S (s-add s-e3 s-e10))
(define-fun b0 () S (s-sub s-e6 s-e15))
(assert (not (and
  (= (s-norm2 a0) 2)
  (= (s-norm2 b0) 2)
  (= (s-mul a0 b0) s-zero)
  (not (= (s-norm2 (s-mul a0 b0)) (* (s-norm2 a0) (s-norm2 b0)))))))
(check-sat)
(pop)

; ----------------------------------------------------------------------------
; Check 3: Constructive SMT search for a non-trivial sedenion zero-divisor
; Searches over signed unit linear combinations of basis elements (e3, e10, e6, e15)
; Must be SAT with explicit witness coefficients.
; ----------------------------------------------------------------------------
(echo "CHECK_3_SEDENION_ZERO_DIVISOR_SYNTHESIS_EXPECT_SAT")
(push)
(declare-const p Int)
(declare-const q Int)
(declare-const r Int)
(declare-const t Int)
(assert (and (>= p -1) (<= p 1) (>= q -1) (<= q 1)))
(assert (and (>= r -1) (<= r 1) (>= t -1) (<= t 1)))
(define-fun a-sym () S
  (mkS (mkO (mkH (mkC 0 0) (mkC 0 p)) h-zero)
       (mkO (mkH (mkC 0 0) (mkC q 0)) h-zero)))
(define-fun b-sym () S
  (mkS (mkO h-zero (mkH (mkC 0 0) (mkC r 0)))
       (mkO h-zero (mkH (mkC 0 0) (mkC 0 t)))))
(assert (> (s-norm2 a-sym) 0))
(assert (> (s-norm2 b-sym) 0))
(assert (= (s-mul a-sym b-sym) s-zero))
(check-sat)
(get-value (p q r t (s-norm2 a-sym) (s-norm2 b-sym)))
(pop)

; ----------------------------------------------------------------------------
; Check 4: Quaternion non-commutativity (i*j != j*i) and associativity on (i,j,k)
; Negation must be UNSAT.
; ----------------------------------------------------------------------------
(echo "CHECK_4_QUATERNION_NONCOMM_AND_ASSOC_EXPECT_UNSAT")
(push)
(assert (not (and
  (not (= (h-mul h-e1 h-e2) (h-mul h-e2 h-e1)))
  (= (h-mul (h-mul h-e1 h-e2) h-e3) (h-mul h-e1 (h-mul h-e2 h-e3))))))
(check-sat)
(pop)
