; ============================================================================
; Zen 8 / Satori — Collective Witness Assembly: Sheaf-Like Descent & Gluing
; ============================================================================
; Formalizes Spec §16 (Collective Witness Assembly / Local-to-Global Gluing)
; over a 3-chart cyclic open cover {U1, U2, U3} of a 4-slot semantic space
; {0, 1, 2, 3}:
;   - U1 covers slots {0, 1}   (agent 1 contributes local section s1 = (s1_0, s1_1))
;   - U2 covers slots {1, 2}   (agent 2 contributes local section s2 = (s2_1, s2_2))
;   - U3 covers slots {2, 3, 0}(agent 3 contributes local section s3 = (s3_2, s3_3, s3_0))
;
; Pairwise overlaps (Cech nerve):
;   U1 cap U2 = {1},   U2 cap U3 = {2},   U3 cap U1 = {0}.
;
; Each slot stores a witness-paired datum (e_i, w_i) in Q^2.
;
; Machine-checked obligations:
;   1. [sat]   Constructive global witness gluing under cocycle agreement
;   2. [unsat] Sheaf locality / uniqueness: two global sections with identical
;              restrictions to (U1, U2, U3) must be equal
;   3. [unsat] Sheaf gluing existence: cocycle agreement implies the canonical
;              glued global section restricts exactly to (s1, s2, s3)
;   4. [unsat] Cech 1-cocycle descent obstruction: non-zero overlap mismatch
;              on U1 cap U2 makes global gluing impossible (UNSAT)
; ============================================================================

(set-logic ALL)
(set-option :produce-models true)

(declare-datatypes ((Pair 0) (Global4 0) (SecU1 0) (SecU2 0) (SecU3 0)) (
  ((pair (enc Real) (wit Real)))
  ((global4 (g0 Pair) (g1 Pair) (g2 Pair) (g3 Pair)))
  ((secU1 (u1_0 Pair) (u1_1 Pair)))
  ((secU2 (u2_1 Pair) (u2_2 Pair)))
  ((secU3 (u3_2 Pair) (u3_3 Pair) (u3_0 Pair)))
))

(define-fun resU1 ((g Global4)) SecU1 (secU1 (g0 g) (g1 g)))
(define-fun resU2 ((g Global4)) SecU2 (secU2 (g1 g) (g2 g)))
(define-fun resU3 ((g Global4)) SecU3 (secU3 (g2 g) (g3 g) (g0 g)))

(define-fun cocycle-compatible ((s1 SecU1) (s2 SecU2) (s3 SecU3)) Bool
  (and
    (= (u1_1 s1) (u2_1 s2))   ; overlap U1 cap U2 = {1}
    (= (u2_2 s2) (u3_2 s3))   ; overlap U2 cap U3 = {2}
    (= (u3_0 s3) (u1_0 s1)))) ; overlap U3 cap U1 = {0}

(define-fun canonical-glue ((s1 SecU1) (s2 SecU2) (s3 SecU3)) Global4
  (global4 (u1_0 s1) (u1_1 s1) (u2_2 s2) (u3_3 s3)))

; ----------------------------------------------------------------------------
; Check 1: Constructive gluing synthesis on compatible local witness charts
; Must be SAT with explicit global section G.
; ----------------------------------------------------------------------------
(echo "CHECK_1_CONSTRUCTIVE_SHEAF_GLUING_EXPECT_SAT")
(push)
(define-fun s1 () SecU1 (secU1 (pair 3.0 -1.0) (pair 5.0 1.0)))
(define-fun s2 () SecU2 (secU2 (pair 5.0 1.0)  (pair 7.0 2.0)))
(define-fun s3 () SecU3 (secU3 (pair 7.0 2.0)  (pair 9.0 -3.0) (pair 3.0 -1.0)))
(declare-const G Global4)
(assert (cocycle-compatible s1 s2 s3))
(assert (= (resU1 G) s1))
(assert (= (resU2 G) s2))
(assert (= (resU3 G) s3))
(check-sat)
(get-value (G))
(pop)

; ----------------------------------------------------------------------------
; Check 2: Sheaf Locality (Uniqueness of Global Section)
; Universally: resUi(G) = resUi(G') for i=1,2,3 implies G = G'.
; Negation must be UNSAT.
; ----------------------------------------------------------------------------
(echo "CHECK_2_SHEAF_LOCALITY_UNIQUENESS_EXPECT_UNSAT")
(push)
(declare-const G1 Global4)
(declare-const G2 Global4)
(assert (= (resU1 G1) (resU1 G2)))
(assert (= (resU2 G1) (resU2 G2)))
(assert (= (resU3 G1) (resU3 G2)))
(assert (not (= G1 G2)))
(check-sat)
(pop)

; ----------------------------------------------------------------------------
; Check 3: Sheaf Gluing Axiom (Existence under Cocycle Descent)
; Universally: cocycle-compatible(s1, s2, s3) implies canonical-glue restricts
; to all three local sections without loss.
; Negation must be UNSAT.
; ----------------------------------------------------------------------------
(echo "CHECK_3_UNIVERSAL_DESCENT_GLUING_EXPECT_UNSAT")
(push)
(declare-const s1 SecU1)
(declare-const s2 SecU2)
(declare-const s3 SecU3)
(assert (cocycle-compatible s1 s2 s3))
(define-fun G () Global4 (canonical-glue s1 s2 s3))
(assert (not (and (= (resU1 G) s1)
                  (= (resU2 G) s2)
                  (= (resU3 G) s3))))
(check-sat)
(pop)

; ----------------------------------------------------------------------------
; Check 4: Descent Obstruction — Cech 1-cocycle overlap mismatch on U1 cap U2
; Agent 1 reports witness +1.0 on slot 1 while Agent 2 reports witness -1.0
; (same projection 5.0, conflicting residual witnesses!).
; Must be UNSAT (proving no global section can glue inconsistent witnesses).
; ----------------------------------------------------------------------------
(echo "CHECK_4_OVERLAP_MISMATCH_OBSTRUCTION_EXPECT_UNSAT")
(push)
(define-fun s1 () SecU1 (secU1 (pair 3.0 -1.0) (pair 5.0  1.0)))
(define-fun s2 () SecU2 (secU2 (pair 5.0 -1.0) (pair 7.0  2.0)))
(define-fun s3 () SecU3 (secU3 (pair 7.0  2.0) (pair 9.0 -3.0) (pair 3.0 -1.0)))
(declare-const G Global4)
(assert (= (resU1 G) s1))
(assert (= (resU2 G) s2))
(assert (= (resU3 G) s3))
(check-sat)
(pop)
