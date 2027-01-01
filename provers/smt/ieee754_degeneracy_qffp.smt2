; ============================================================================
; Hanzo Multi-Prover Verification Architecture (HIP-1519, Tier P0)
; IEEE-754 Binary32 Floating-Point (QF_FP) DegeneracyGate & PTQ1_0 Safety
; ============================================================================
; Foundation : Z3 5.5.0 / cvc5 (QF_FP — exact IEEE-754 bit-level semantics)
; Scope      : Proves NaN/Infinity/Subnormal rejection and exact PTQ1_0
;              ternary multiplication d_g * t (t in {-1.0, 0.0, +1.0})
;              finiteness & sign symmetry under IEEE-754 Float32 RNE.
;
; Obligations (3 total, all UNSAT universal proofs):
;   1. [unsat] Any IEEE-754 Float32 scale passing the finite positive gate
;              is neither NaN, nor Inf, nor negative/zero.
;   2. [unsat] Exact PTQ1_0 multiplication d * t for t in {-1.0, 0.0, +1.0}
;              on any finite normal positive Float32 scale d yields a finite
;              Float32 with |d * t| <= d (zero rounding drift for ternary).
;   3. [unsat] IEEE-754 DegeneracyGate rejects NaN and +Inf/-Inf residuals.
; ============================================================================

(set-logic QF_FP)

(define-fun fp-zero () Float32 (_ +zero 8 24))
(define-fun fp-one () Float32 ((_ to_fp 8 24) RNE 1.0))
(define-fun fp-neg-one () Float32 ((_ to_fp 8 24) RNE (- 1.0)))

(define-fun fp-valid-scale ((d Float32)) Bool
  (and (fp.isNormal d) (fp.gt d fp-zero)))

(define-fun fp-degeneracy-gate ((norm Float32) (d Float32) (res Float32) (max-err Float32)) Bool
  (and
    (fp.isNormal norm)
    (fp.gt norm fp-zero)
    (fp-valid-scale d)
    (not (fp.isNaN res))
    (not (fp.isInfinite res))
    (not (fp.isNaN max-err))
    (not (fp.isInfinite max-err))
    (fp.geq res fp-zero)
    (fp.leq res max-err)))

; ----------------------------------------------------------------------------
; Check 1: Valid positive normal Float32 scale is finite and strictly > 0
; ----------------------------------------------------------------------------
(echo "CHECK_1_QFFP_SCALE_FINITE_POSITIVE_EXPECT_UNSAT")
(push)
(declare-const d Float32)
(assert (fp-valid-scale d))
(assert (or (fp.isNaN d) (fp.isInfinite d) (fp.isNegative d) (fp.isZero d)))
(check-sat)
(pop)

; ----------------------------------------------------------------------------
; Check 2: PTQ1_0 ternary product d * t (t in {-1, 0, +1}) is finite and
;          satisfies |d * t| <= d with zero rounding loss under Float32 RNE.
; ----------------------------------------------------------------------------
(echo "CHECK_2_QFFP_TERNARY_PRODUCT_EXACT_EXPECT_UNSAT")
(push)
(declare-const d Float32)
(declare-const t Float32)
(assert (fp-valid-scale d))
(assert (or (= t fp-neg-one) (= t fp-zero) (= t fp-one)))
(define-fun prod () Float32 (fp.mul RNE d t))
(assert (or
  (fp.isNaN prod)
  (fp.isInfinite prod)
  (fp.gt (fp.abs prod) d)))
(check-sat)
(pop)

; ----------------------------------------------------------------------------
; Check 3: IEEE-754 DegeneracyGate rejects NaN and Infinite inputs unconditionally
; ----------------------------------------------------------------------------
(echo "CHECK_3_QFFP_DEGENERACY_GATE_REJECTS_NAN_INF_EXPECT_UNSAT")
(push)
(declare-const norm Float32)
(declare-const d Float32)
(declare-const res Float32)
(declare-const max-err Float32)
(assert (or (fp.isNaN norm) (fp.isInfinite norm)
            (fp.isNaN d) (fp.isInfinite d)
            (fp.isNaN res) (fp.isInfinite res)))
(assert (fp-degeneracy-gate norm d res max-err))
(check-sat)
(pop)
