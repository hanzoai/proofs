; Flag-reading gate (lean/Satori/Admission.lean, flagAdmit: the earlier shape of
; admitVerifierUpgrade) versus soundness.
; V = proposed check returns allow; P = K0.rootPolicy.satisfies.
(set-logic ALL)
(declare-sort Cand 0)
(declare-sort KernelId 0)
(declare-sort PolicyId 0)
(declare-fun V (Cand) Bool)
(declare-fun Vprev (Cand) Bool)
(declare-fun P (Cand) Bool)
(declare-const k0Authorized Bool)
(declare-const refinementProofPresent Bool)
(declare-const kernelId KernelId)
(declare-const signedKernelId KernelId)
(declare-const rootPolicyId PolicyId)
(declare-const claimedPolicyId PolicyId)
(define-fun admitted () Bool
  (and k0Authorized (= signedKernelId kernelId) refinementProofPresent
       (= claimedPolicyId rootPolicyId)))
(declare-const x Cand)

; (a) every flag check passes, yet a violating candidate is accepted
(push)
(assert admitted)
(assert (V x))
(assert (not (P x)))
(echo "CHECK_1_FLAG_ADMISSION_ACCEPTS_VIOLATION_EXPECT_SAT")
(check-sat)
(pop)

; (b) direct soundness certificate
(push)
(assert (forall ((y Cand)) (=> (V y) (P y))))
(assert admitted)
(assert (V x))
(assert (not (P x)))
(echo "CHECK_2_DIRECT_CERT_NO_VIOLATION_EXPECT_UNSAT")
(check-sat)
(pop)

; (c) sound predecessor plus acceptance-set inclusion
(push)
(assert (forall ((y Cand)) (=> (Vprev y) (P y))))
(assert (forall ((y Cand)) (=> (V y) (Vprev y))))
(assert admitted)
(assert (V x))
(assert (not (P x)))
(echo "CHECK_3_SOUND_PREDECESSOR_INCLUSION_NO_VIOLATION_EXPECT_UNSAT")
(check-sat)
(pop)
