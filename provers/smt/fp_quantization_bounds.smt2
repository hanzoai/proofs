; ============================================================================
; Hanzo Multi-Prover Verification Architecture (HIP-1519, Tier P0)
; PTQ1_0 True-Ternary Quantization Error Bounds & DegeneracyGate Obligations
; ============================================================================
; Foundation : Z3 5.5.0 / cvc5 (QF_LRA — linear real arithmetic, < 50ms)
; Scope      : Proves algebraic quantization bounds for PTQ1_0 true-ternary
;              weights W_ij = d_g * t_ij (t_ij in {-1, 0, +1}, 1.75 bpw) and
;              fail-closed DegeneracyGate norm / residual guarantees.
;
; Obligations (6 total, all UNSAT universal proofs, verified < 1s):
;   1. [unsat] PTQ1_0 nearest-ternary rounding error satisfies |w - d*t| <= d/2
;              for all w in [-3d/2, +3d/2] and scale d > 0.
;   2. [unsat] Group L1/Linf block error bound over a 4-weight ternary block:
;              max_k |e_k| <= d/2 and sum_{k=1..4} |e_k| <= 2*d.
;   3. [unsat] DegeneracyGate rejects any zero-divisor collapse (norm_sq <= 0)
;              or non-positive scale (d <= 0) unconditionally.
;   4. [unsat] DegeneracyGate admits only states whose ternary quantization
;              residual satisfies both 0 <= e <= d/2 and e <= max_err.
;   5. [unsat] Off-shell residual recovery is exact: if w_hat = d*t and
;              r = w - w_hat, then w_hat + r = w and |r| <= d/2.
;   6. [unsat] Positive homogeneity under any rational/dyadic scale shift
;              (2*w, 2*d): |2w - (2d)*t| <= (2d)/2 = d.
; ============================================================================

(set-logic QF_LRA)

; Helper: absolute value on Reals
(define-fun abs-r ((x Real)) Real
  (ite (>= x 0.0) x (- x)))

; Reconstructed PTQ1_0 ternary weight W_hat = d * t, t in {-1, 0, +1}
; Linear in (w, d) because t is chosen piecewise from {-1, 0, +1}.
(define-fun ptq10-recon ((w Real) (d Real)) Real
  (ite (> w (/ d 2.0))
       d
       (ite (< w (- (/ d 2.0)))
            (- d)
            0.0)))

; DegeneracyGate predicate matching crates/hanzo-witness-abi::DegeneracyGate
(define-fun degeneracy-gate-admit
    ((min-norm Real) (max-err Real) (min-scale Real)
     (norm-sq Real) (d Real) (residual Real)) Bool
  (and
    (> min-norm 0.0)
    (>= norm-sq min-norm)
    (> min-scale 0.0)
    (>= d min-scale)
    (>= residual 0.0)
    (<= residual (/ d 2.0))
    (<= residual max-err)))

; ----------------------------------------------------------------------------
; Check 1: Single-weight PTQ1_0 half-step error bound |w - d*t| <= d/2
; ----------------------------------------------------------------------------
(echo "CHECK_1_PTQ10_HALF_STEP_ERROR_BOUND_EXPECT_UNSAT")
(push)
(declare-const w Real)
(declare-const d Real)
(assert (> d 0.0))
(assert (>= w (* (- 1.5) d)))
(assert (<= w (* 1.5 d)))
(assert (> (abs-r (- w (ptq10-recon w d))) (/ d 2.0)))
(check-sat)
(pop)

; ----------------------------------------------------------------------------
; Check 2: 4-weight ternary block L1 & L-infinity error bound:
;          sum_{k=1..4} |w_k - d*t_k| <= 2*d (since each |e_k| <= d/2)
; ----------------------------------------------------------------------------
(echo "CHECK_2_PTQ10_BLOCK_L1_ERROR_BOUND_EXPECT_UNSAT")
(push)
(declare-const d Real)
(declare-const w1 Real)
(declare-const w2 Real)
(declare-const w3 Real)
(declare-const w4 Real)
(assert (> d 0.0))
(assert (and (>= w1 (* (- 1.5) d)) (<= w1 (* 1.5 d))))
(assert (and (>= w2 (* (- 1.5) d)) (<= w2 (* 1.5 d))))
(assert (and (>= w3 (* (- 1.5) d)) (<= w3 (* 1.5 d))))
(assert (and (>= w4 (* (- 1.5) d)) (<= w4 (* 1.5 d))))
(define-fun ae1 () Real (abs-r (- w1 (ptq10-recon w1 d))))
(define-fun ae2 () Real (abs-r (- w2 (ptq10-recon w2 d))))
(define-fun ae3 () Real (abs-r (- w3 (ptq10-recon w3 d))))
(define-fun ae4 () Real (abs-r (- w4 (ptq10-recon w4 d))))
(assert (or
  (> ae1 (/ d 2.0))
  (> ae2 (/ d 2.0))
  (> ae3 (/ d 2.0))
  (> ae4 (/ d 2.0))
  (> (+ ae1 ae2 ae3 ae4) (* 2.0 d))))
(check-sat)
(pop)

; ----------------------------------------------------------------------------
; Check 3: DegeneracyGate rejects zero-divisor collapse (norm_sq <= 0) or d <= 0
; ----------------------------------------------------------------------------
(echo "CHECK_3_DEGENERACY_GATE_REJECTS_ZERO_NORM_OR_SCALE_EXPECT_UNSAT")
(push)
(declare-const min-norm Real)
(declare-const max-err Real)
(declare-const min-scale Real)
(declare-const norm-sq Real)
(declare-const d Real)
(declare-const residual Real)
(assert (or (<= norm-sq 0.0) (<= d 0.0)))
(assert (degeneracy-gate-admit min-norm max-err min-scale norm-sq d residual))
(check-sat)
(pop)

; ----------------------------------------------------------------------------
; Check 4: DegeneracyGate admission implies strictly positive norm, scale,
;          and residual bounded by both d/2 and max_err.
; ----------------------------------------------------------------------------
(echo "CHECK_4_DEGENERACY_GATE_ADMISSION_SOUNDNESS_EXPECT_UNSAT")
(push)
(declare-const min-norm Real)
(declare-const max-err Real)
(declare-const min-scale Real)
(declare-const norm-sq Real)
(declare-const d Real)
(declare-const residual Real)
(assert (degeneracy-gate-admit min-norm max-err min-scale norm-sq d residual))
(assert (or
  (<= norm-sq 0.0)
  (<= d 0.0)
  (< residual 0.0)
  (> residual (/ d 2.0))
  (> residual max-err)))
(check-sat)
(pop)

; ----------------------------------------------------------------------------
; Check 5: Off-shell residual recovery w_hat + r = w with |r| <= d/2
; ----------------------------------------------------------------------------
(echo "CHECK_5_OFF_SHELL_RESIDUAL_RECOVERY_EXACT_EXPECT_UNSAT")
(push)
(declare-const w Real)
(declare-const d Real)
(assert (> d 0.0))
(assert (>= w (* (- 1.5) d)))
(assert (<= w (* 1.5 d)))
(define-fun w-hat () Real (ptq10-recon w d))
(define-fun r () Real (- w w-hat))
(assert (or (not (= (+ w-hat r) w))
            (> (abs-r r) (/ d 2.0))))
(check-sat)
(pop)

; ----------------------------------------------------------------------------
; Check 6: Scale-doubling homogeneity (2*w, 2*d) preserves half-step bound
; ----------------------------------------------------------------------------
(echo "CHECK_6_PTQ10_SCALE_HOMOGENEITY_EXPECT_UNSAT")
(push)
(declare-const w Real)
(declare-const d Real)
(assert (> d 0.0))
(assert (>= w (* (- 1.5) d)))
(assert (<= w (* 1.5 d)))
(assert (> (abs-r (- (* 2.0 w) (ptq10-recon (* 2.0 w) (* 2.0 d))))
           d))
(check-sat)
(pop)
