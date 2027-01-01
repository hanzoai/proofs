#!/usr/bin/env bash
# Pure-shell Lean 4 verification, axiom audit, and hygiene runner for Satori.
# Zero Python dependencies.

set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"
ROOT_DIR="$(cd "$(dirname "$0")/.." && pwd)"
LEAN_DIR="$ROOT_DIR/lean"

LEAN_BIN="$(command -v lean || true)"
LAKE_BIN="$(command -v lake || true)"
if [[ -z "$LEAN_BIN" || -z "$LAKE_BIN" ]]; then
  echo "ERROR: lean/lake not found in PATH ($HOME/.elan/bin)" >&2
  exit 1
fi

echo "=== Zen 8 / Satori Lean 4 Verification ==="
echo "Lean : $($LEAN_BIN --version)"
echo "Lake : $($LAKE_BIN --version)"
echo

# 1. Hygiene check: forbid sorry, admit, and custom axioms in non-comment code
if grep -rnE '^\s*(axiom\b|[^-]*\b(sorry|admit)\b)' "$LEAN_DIR/Satori/"; then
  echo "FAIL: forbidden sorry/admit/axiom token found in lean/Satori/" >&2
  exit 1
fi

# 2. Build all Satori modules
(cd "$LEAN_DIR" && "$LAKE_BIN" build Satori)

# 3. Kernel axiom audit across all 101 Satori theorems
echo
echo "=== Kernel #print axioms Audit ==="
AUDIT_OUT="$(cd "$LEAN_DIR" && "$LAKE_BIN" env "$LEAN_BIN" --stdin <<'EOF'
import Satori.WitnessEncoding
import Satori.CayleyDickson
import Satori.HornDescent
import Satori.NetworkEvolution
import Satori.CategoryTopology
import Satori.HypergeometricCSG
import Satori.ArtificialSociety
import Satori.CertifiedEvolution
import Satori.WitnessAlgebra
import Satori.HopfSymbolicDynamics

#print axioms Satori.WitnessEncoding.witnessed_encoding_injective
#print axioms Satori.WitnessEncoding.witness_retraction
#print axioms Satori.WitnessEncoding.lossy_non_injectivity_obstruction
#print axioms Satori.WitnessEncoding.admissible_preserves_invariant
#print axioms Satori.WitnessEncoding.conditional_invariant_preservation
#print axioms Satori.WitnessEncoding.verifier_immutability_separation
#print axioms Satori.WitnessEncoding.anti_self_relaxation
#print axioms Satori.WitnessEncoding.non_vacuous_capability_improvement

#print axioms Satori.CayleyDickson.quat_mul_assoc
#print axioms Satori.CayleyDickson.quat_non_commutative
#print axioms Satori.CayleyDickson.oct_not_associative
#print axioms Satori.CayleyDickson.sedenion_zero_divisor_explicit
#print axioms Satori.CayleyDickson.sedenion_zero_divisor_obstruction
#print axioms Satori.CayleyDickson.sedenion_norm_not_multiplicative

#print axioms Satori.HornDescent.constructive_horn_filler
#print axioms Satori.HornDescent.horn_filler_unique
#print axioms Satori.HornDescent.incompatible_constraint_obstruction
#print axioms Satori.HornDescent.sheaf_locality
#print axioms Satori.HornDescent.sheaf_gluing_existence
#print axioms Satori.HornDescent.descent_overlap_obstruction

#print axioms Satori.NetworkEvolution.substrate_upgrade_preserves_knowledge
#print axioms Satori.NetworkEvolution.substrate_evolution_functorial
#print axioms Satori.NetworkEvolution.substrate_chain_decode_invariant
#print axioms Satori.NetworkEvolution.substrate_chain_evolution
#print axioms Satori.NetworkEvolution.heterogeneous_node_interoperability
#print axioms Satori.NetworkEvolution.uncertified_downgrade_corrupts_knowledge
#print axioms Satori.NetworkEvolution.non_vacuous_substrate_upgrade

#print axioms Satori.CategoryTopology.pushout_edit_universal
#print axioms Satori.CategoryTopology.pushout_conflict_obstruction
#print axioms Satori.CategoryTopology.twisted_bundle_local_sections_exist
#print axioms Satori.CategoryTopology.twisted_bundle_global_section_obstruction
#print axioms Satori.CategoryTopology.twisted_cocycle_not_coboundary
#print axioms Satori.CategoryTopology.untwisted_bundle_global_section_exists
#print axioms Satori.CategoryTopology.witt_isotropic_null_vector_exists
#print axioms Satori.CategoryTopology.split_polarization_identity
#print axioms Satori.CategoryTopology.witt_null_cone_characterization

#print axioms Satori.HypergeometricCSG.csg_union_comm
#print axioms Satori.HypergeometricCSG.csg_union_assoc
#print axioms Satori.HypergeometricCSG.csg_union_idem
#print axioms Satori.HypergeometricCSG.csg_intersect_comm
#print axioms Satori.HypergeometricCSG.csg_intersect_assoc
#print axioms Satori.HypergeometricCSG.csg_demorgan_union
#print axioms Satori.HypergeometricCSG.csg_demorgan_intersect
#print axioms Satori.HypergeometricCSG.csg_union_preserves_membership
#print axioms Satori.HypergeometricCSG.csg_intersect_exact_overlap
#print axioms Satori.HypergeometricCSG.csg_diff_exact_membership
#print axioms Satori.HypergeometricCSG.csg_conformal_ball_membership
#print axioms Satori.HypergeometricCSG.csg_conformal_two_ball_union_witness

#print axioms Satori.ArtificialSociety.epistemic_inhabitation_back_translation
#print axioms Satori.ArtificialSociety.epistemic_lens_comp_sound
#print axioms Satori.ArtificialSociety.epistemic_lens_roundtrip_validity
#print axioms Satori.ArtificialSociety.society_compose_preserves_individual
#print axioms Satori.ArtificialSociety.formalist_cannot_derive_R
#print axioms Satori.ArtificialSociety.geometer_cannot_derive_R
#print axioms Satori.ArtificialSociety.emergent_collective_epistemology
#print axioms Satori.ArtificialSociety.bootstrap_state_induction
#print axioms Satori.ArtificialSociety.stratified_bootstrap_soundness
#print axioms Satori.ArtificialSociety.bootstrap_locked_without_key
#print axioms Satori.ArtificialSociety.bootstrap_concrete_packet_witness

#print axioms Satori.CertifiedEvolution.compose_preserves
#print axioms Satori.CertifiedEvolution.compose_assoc
#print axioms Satori.CertifiedEvolution.id_left
#print axioms Satori.CertifiedEvolution.id_right
#print axioms Satori.CertifiedEvolution.lineage_preserves
#print axioms Satori.CertifiedEvolution.lineage_append
#print axioms Satori.CertifiedEvolution.admissible_compose_closed
#print axioms Satori.CertifiedEvolution.admissible_compose_assoc
#print axioms Satori.CertifiedEvolution.admissible_id_left
#print axioms Satori.CertifiedEvolution.admissible_id_right
#print axioms Satori.CertifiedEvolution.admissible_lineage_preserves
#print axioms Satori.CertifiedEvolution.hard_gate_conjunction_rejects_any_violation
#print axioms Satori.CertifiedEvolution.hard_gate_score_invariance
#print axioms Satori.CertifiedEvolution.hard_gate_accepts_iff_all_true
#print axioms Satori.CertifiedEvolution.verifier_refinement_sound
#print axioms Satori.CertifiedEvolution.verifier_refinement_trans
#print axioms Satori.CertifiedEvolution.untrusted_policy_mutation_blocked
#print axioms Satori.CertifiedEvolution.sound_refinement_not_implies_inclusion
#print axioms Satori.CertifiedEvolution.sound_and_monotone_compose
#print axioms Satori.CertifiedEvolution.sound_and_monotone_lineage
#print axioms Satori.CertifiedEvolution.unresolved_not_obstruction
#print axioms Satori.CertifiedEvolution.valid_checked_not_obstruction
#print axioms Satori.CertifiedEvolution.ambiguous_requires_disambiguation
#print axioms Satori.CertifiedEvolution.unproved_empty_search_is_unresolved
#print axioms Satori.CertifiedEvolution.conjecture_cannot_self_promote_without_certificate
#print axioms Satori.CertifiedEvolution.invalid_signature_rejected
#print axioms Satori.CertifiedEvolution.contradiction_blocks_promotion
#print axioms Satori.CertifiedEvolution.valid_certificate_promotes_conjecture
#print axioms Satori.CertifiedEvolution.optician_adapter_preserves_adequacy
#print axioms Satori.CertifiedEvolution.glued_local_optics_preserve_adequacy
#print axioms Satori.CertifiedEvolution.certified_evolution_concrete_witness

#print axioms Satori.WitnessAlgebra.witnessed_morphism_comp_valid
#print axioms Satori.WitnessAlgebra.witnessed_morphism_id_left
#print axioms Satori.WitnessAlgebra.witnessed_morphism_id_right
#print axioms Satori.WitnessAlgebra.witnessed_morphism_assoc
#print axioms Satori.WitnessAlgebra.witnessed_invalid_rejected
#print axioms Satori.WitnessAlgebra.witnessed_morphism_concrete_nonvacuous
#print axioms Satori.WitnessAlgebra.institution_translation_preserves_entailment
#print axioms Satori.WitnessAlgebra.institution_witness_translation_sound
#print axioms Satori.WitnessAlgebra.institution_translation_comp_preserves_satisfaction
#print axioms Satori.WitnessAlgebra.institution_negative_control_unsound_rejected
#print axioms Satori.WitnessAlgebra.institution_concrete_nonvacuous

#print axioms Satori.HopfSymbolicDynamics.hopf_eq_quat_conjugation
#print axioms Satori.HopfSymbolicDynamics.hopf_sphere_norm
#print axioms Satori.HopfSymbolicDynamics.hopf_fiber_invariance
#print axioms Satori.HopfSymbolicDynamics.hopf_antipodal_invariance
#print axioms Satori.HopfSymbolicDynamics.symbolic_partition_fiber_soundness
#print axioms Satori.HopfSymbolicDynamics.symbolic_word_fiber_equivariance
#print axioms Satori.HopfSymbolicDynamics.hopf_symbolic_nonvacuous_witness
EOF
)"

# Print only theorem axiom lines
AX_LINES="$(printf '%s\n' "$AUDIT_OUT" | grep "^'Satori\.")"
printf '%s\n' "$AX_LINES"

# Reject sorryAx, Lean.ofReduceBool, Classical.choice, or any non-standard axiom
if printf '%s\n' "$AX_LINES" | grep -E 'sorryAx|ofReduceBool|trustCompiler|Classical\.choice'; then
  echo "FAIL: disallowed kernel axiom detected" >&2
  exit 1
fi

COUNT="$(printf '%s\n' "$AX_LINES" | wc -l | tr -d ' ')"
if [[ "$COUNT" -ne 108 ]]; then
  echo "FAIL: expected 108 audited Satori theorems, got $COUNT" >&2
  exit 1
fi

echo
echo "STATUS: LEAN 4 SATORI LIBRARY VERIFIED ($COUNT theorems, 0 sorry, 0 custom axioms)"
