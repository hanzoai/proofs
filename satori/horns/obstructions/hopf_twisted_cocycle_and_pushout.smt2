; ============================================================================
; Zen 8 / Satori — Pushout Knowledge Editing, Hopf Twisted-Cocycle Obstruction
;                  (Campaign 05) & Witt Split-Signature Null Basis (Campaign 06)
; ============================================================================
; Machine-checked obligations:
;   1. [sat]   Pushout knowledge-edit merge exists when L1 and L2 agree on L0
;   2. [unsat] Pushout universal property: every coherent cocone M factors
;              through the amalgamated merge P
;   3. [unsat] Pushout conflict obstruction: contradictory edits on L0 admit
;              NO coherent cocone (IncompatibleSemanticConstraints)
;   4. [sat]   Twisted Z2 bundle over (U+, U-) admits local sections on U+
;              and U- independently
;   5. [unsat] Hopf/Mobius Z2 twisted-cocycle obstruction: NO global
;              non-vanishing section exists for tau(p0)=+1, tau(p1)=-1
;   6. [sat]   Split-signature Witt null basis: non-zero isotropic vectors
;              n+, n- with Q(n+)=Q(n-)=0 and hyperbolic pairing B(n+,n-)=2!=0
; ============================================================================

(set-logic ALL)
(set-option :produce-models true)

(declare-datatypes ((OptInt 0) (Lex3 0) (HemiSec 0) (SplitVec 0)) (
  ((none) (some (val Int)))
  ((lex3 (k0 OptInt) (k1 OptInt) (k2 OptInt)))
  ((hemisec (pole Int) (atP0 Int) (atP1 Int)))
  ((splitvec (su Int) (sv Int)))
))

; Lexicon extension relation: every defined key in A has the same value in B
(define-fun slot-extends ((a OptInt) (b OptInt)) Bool
  (or (= a none) (= a b)))

(define-fun lex-extends ((A Lex3) (B Lex3)) Bool
  (and (slot-extends (k0 A) (k0 B))
       (slot-extends (k1 A) (k1 B))
       (slot-extends (k2 A) (k2 B))))

(define-fun slot-compat ((a OptInt) (b OptInt)) Bool
  (or (= a none) (= b none) (= a b)))

(define-fun lex-compat ((A Lex3) (B Lex3)) Bool
  (and (slot-compat (k0 A) (k0 B))
       (slot-compat (k1 A) (k1 B))
       (slot-compat (k2 A) (k2 B))))

(define-fun slot-merge ((a OptInt) (b OptInt)) OptInt
  (ite (= a none) b a))

(define-fun pushout-merge ((L1 Lex3) (L2 Lex3)) Lex3
  (lex3 (slot-merge (k0 L1) (k0 L2))
        (slot-merge (k1 L1) (k1 L2))
        (slot-merge (k2 L1) (k2 L2))))

; Z2 unit fiber & locally constant hemisphere section predicates
(define-fun is-unit-z2 ((v Int)) Bool
  (or (= v 1) (= v (- 1))))

(define-fun valid-hemi ((s HemiSec)) Bool
  (and (is-unit-z2 (pole s))
       (= (atP0 s) (pole s))
       (= (atP1 s) (pole s))))

; Split-signature quadratic and bilinear forms on Z^{1,1}
(define-fun split-quad ((x SplitVec)) Int
  (- (* (su x) (su x)) (* (sv x) (sv x))))

(define-fun split-bilin ((x SplitVec) (y SplitVec)) Int
  (- (* (su x) (su y)) (* (sv x) (sv y))))

; ----------------------------------------------------------------------------
; Check 1: Constructive pushout merge existence for compatible edits on L0={k0}
; Must be SAT with explicit amalgamated lexicon P.
; ----------------------------------------------------------------------------
(echo "CHECK_1_PUSHOUT_EDIT_MERGE_EXISTENCE_EXPECT_SAT")
(push)
(define-fun L0 () Lex3 (lex3 (some 7) none none))
(define-fun L1 () Lex3 (lex3 (some 7) (some 10) none))
(define-fun L2 () Lex3 (lex3 (some 7) none (some 20)))
(declare-const P Lex3)
(assert (lex-extends L0 L1))
(assert (lex-extends L0 L2))
(assert (lex-compat L1 L2))
(assert (= P (pushout-merge L1 L2)))
(assert (lex-extends L1 P))
(assert (lex-extends L2 P))
(check-sat)
(get-value (P))
(pop)

; ----------------------------------------------------------------------------
; Check 2: Universal pushout property for all compatible spans (L0, L1, L2)
;          and any coherent cocone M
; Negation must be UNSAT.
; ----------------------------------------------------------------------------
(echo "CHECK_2_PUSHOUT_UNIVERSAL_PROPERTY_EXPECT_UNSAT")
(push)
(declare-const L0 Lex3)
(declare-const L1 Lex3)
(declare-const L2 Lex3)
(declare-const M Lex3)
(assert (lex-extends L0 L1))
(assert (lex-extends L0 L2))
(assert (lex-compat L1 L2))
(assert (lex-extends L1 M))
(assert (lex-extends L2 M))
(define-fun P () Lex3 (pushout-merge L1 L2))
(assert (not (and (lex-extends L1 P)
                  (lex-extends L2 P)
                  (lex-extends P M))))
(check-sat)
(pop)

; ----------------------------------------------------------------------------
; Check 3: Pushout conflict obstruction — contradictory edits on L0={k0}
; L1 sets k0=1, L2 sets k0=2. No coherent cocone M can exist.
; Must be UNSAT.
; ----------------------------------------------------------------------------
(echo "CHECK_3_PUSHOUT_CONFLICT_OBSTRUCTION_EXPECT_UNSAT")
(push)
(define-fun L1 () Lex3 (lex3 (some 1) (some 10) none))
(define-fun L2 () Lex3 (lex3 (some 2) none (some 20)))
(declare-const M Lex3)
(assert (lex-extends L1 M))
(assert (lex-extends L2 M))
(check-sat)
(pop)

; ----------------------------------------------------------------------------
; Check 4: Twisted bundle local sections exist independently on U+ and U-
; Must be SAT with explicit hemisphere witnesses.
; ----------------------------------------------------------------------------
(echo "CHECK_4_TWISTED_BUNDLE_LOCAL_SECTIONS_EXIST_EXPECT_SAT")
(push)
(declare-const sPlus HemiSec)
(declare-const sMinus HemiSec)
(assert (valid-hemi sPlus))
(assert (valid-hemi sMinus))
(check-sat)
(get-value (sPlus sMinus))
(pop)

; ----------------------------------------------------------------------------
; Check 5: Hopf/Mobius Z2 twisted-cocycle global section obstruction
; Overlap cocycle tau(p0) = +1, tau(p1) = -1 forbids any global section
; gluing valid non-vanishing hemisphere sections sPlus and sMinus.
; Must be UNSAT.
; ----------------------------------------------------------------------------
(echo "CHECK_5_TWISTED_BUNDLE_GLOBAL_SECTION_OBSTRUCTION_EXPECT_UNSAT")
(push)
(declare-const sPlus HemiSec)
(declare-const sMinus HemiSec)
(assert (valid-hemi sPlus))
(assert (valid-hemi sMinus))
(assert (= (atP0 sPlus) (* 1 (atP0 sMinus))))
(assert (= (atP1 sPlus) (* (- 1) (atP1 sMinus))))
(check-sat)
(pop)

; ----------------------------------------------------------------------------
; Check 6: Split-signature Witt null-cone basis witness in Z^{1,1}
; Non-zero isotropic vectors n+, n- with Q(n+)=Q(n-)=0 and B(n+,n-)=2 != 0.
; Must be SAT with explicit Witt basis vectors.
; ----------------------------------------------------------------------------
(echo "CHECK_6_WITT_ISOTROPIC_NULL_BASIS_EXPECT_SAT")
(push)
(declare-const nPlus SplitVec)
(declare-const nMinus SplitVec)
(assert (= nPlus (splitvec 1 1)))
(assert (= nMinus (splitvec 1 (- 1))))
(assert (not (= nPlus (splitvec 0 0))))
(assert (not (= nMinus (splitvec 0 0))))
(assert (= (split-quad nPlus) 0))
(assert (= (split-quad nMinus) 0))
(assert (= (split-bilin nPlus nMinus) 2))
(assert (not (= (split-bilin nPlus nMinus) 0)))
(check-sat)
(get-value (nPlus nMinus (split-quad nPlus) (split-quad nMinus) (split-bilin nPlus nMinus)))
(pop)
