/-
  VerifyAxioms — Exhaustive Axiom Audit of All 81 Project-Owned Public Theorems
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorryAx, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Axiom ceiling: strictly <= {propext} (`25` zero-axiom `[]`, `56` `[propext]`).
-/
import UnisonBftCert

/-! ### UnisonBftCert.Core (21 Theorems: 8 `[]`, 13 `[propext]`) -/

/-- info: 'UnisonBftCert.Core.ubCountFin_complement' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Core.ubCountFin_complement

/-- info: 'UnisonBftCert.Core.ubCountFin_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Core.ubCountFin_mono

/-- info: 'UnisonBftCert.Core.ubCountFin_split' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Core.ubCountFin_split

/-- info: 'UnisonBftCert.Core.ubCountFin_and_le_right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Core.ubCountFin_and_le_right

/-- info: 'UnisonBftCert.Core.ubCountFin_and_le_left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Core.ubCountFin_and_le_left

/-- info: 'UnisonBftCert.Core.ubCountFin_and_not_add_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Core.ubCountFin_and_not_add_ge

/-- info: 'UnisonBftCert.Core.ubCountFin_inter_lower' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Core.ubCountFin_inter_lower

/-- info: 'UnisonBftCert.Core.ubCountFin_honest_ge_of_excess' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Core.ubCountFin_honest_ge_of_excess

/-- info: 'UnisonBftCert.Core.ubExists_honest_in_set' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Core.ubExists_honest_in_set

/-- info: 'UnisonBftCert.Core.ubSumInt_rev' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Core.ubSumInt_rev

/-- info: 'UnisonBftCert.Core.ubSumInt_foldl_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Core.ubSumInt_foldl_eq

/-- info: 'UnisonBftCert.Core.ubDotIntList_comm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Core.ubDotIntList_comm

/-- info: 'UnisonBftCert.Core.ubDotIntList_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Core.ubDotIntList_append

/-- info: 'UnisonBftCert.Core.ubDotIntList_rev' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Core.ubDotIntList_rev

/-- info: 'UnisonBftCert.Core.ubInt_lt_of_one_le_sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Core.ubInt_lt_of_one_le_sub

/-- info: 'UnisonBftCert.Core.ubInt_le_of_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Core.ubInt_le_of_lt

/-- info: 'UnisonBftCert.Core.ubInt_not_lt_of_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Core.ubInt_not_lt_of_le

/-- info: 'UnisonBftCert.Core.ubInt_pos_of_one_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Core.ubInt_pos_of_one_le

/-- info: 'UnisonBftCert.Core.ubRatQ_pos_of_int_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Core.ubRatQ_pos_of_int_pos

/-- info: 'UnisonBftCert.Core.ubRatQ_ofIntDen_eqv_of_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Core.ubRatQ_ofIntDen_eqv_of_eq

/-- info: 'UnisonBftCert.Core.ubDigestEq_refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Core.ubDigestEq_refl

/-! ### UnisonBftCert.Proofs — P1 CanonicalIntLayer (10 Theorems: 2 `[]`, 8 `[propext]`) -/

/-- info: 'UnisonBftCert.Proofs.ub01_redTree_eval_eq_sumInt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub01_redTree_eval_eq_sumInt

/-- info: 'UnisonBftCert.Proofs.ub01_heterogeneous_tree_invariance' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub01_heterogeneous_tree_invariance

/-- info: 'UnisonBftCert.Proofs.ub01_dot_three_term_reassoc_comm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub01_dot_three_term_reassoc_comm

/-- info: 'UnisonBftCert.Proofs.ub01_prodTerms_sum_eq_dotIntList' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub01_prodTerms_sum_eq_dotIntList

/-- info: 'UnisonBftCert.Proofs.ub01_dotIntList_reverse_invariance' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub01_dotIntList_reverse_invariance

/-- info: 'UnisonBftCert.Proofs.ub01_dotInt_fin_comm_and_linearity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub01_dotInt_fin_comm_and_linearity

/-- info: 'UnisonBftCert.Proofs.ub02_fixed_point_quant_scale_invariance' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub02_fixed_point_quant_scale_invariance

/-- info: 'UnisonBftCert.Proofs.ub02_quant_layer_tree_determinism' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub02_quant_layer_tree_determinism

/-- info: 'UnisonBftCert.Proofs.ub02_canonical_vs_reversed_layer_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub02_canonical_vs_reversed_layer_eq

/-- info: 'UnisonBftCert.Proofs.p1_w2_exact_int_vs_fp_drift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.p1_w2_exact_int_vs_fp_drift

/-! ### UnisonBftCert.Proofs — P2 VerifiedGenQuorum (6 Theorems: 1 `[]`, 5 `[propext]`) -/

/-- info: 'UnisonBftCert.Proofs.ub03_verified_gen_f_plus_1_honesty' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub03_verified_gen_f_plus_1_honesty

/-- info: 'UnisonBftCert.Proofs.ub03_card_honest_ge_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub03_card_honest_ge_one

/-- info: 'UnisonBftCert.Proofs.ub04_verified_gen_anti_steering' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub04_verified_gen_anti_steering

/-- info: 'UnisonBftCert.Proofs.ub05_liveness_under_f_byzantine' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub05_liveness_under_f_byzantine

/-- info: 'UnisonBftCert.Proofs.p2_verifiedGenCertAccept_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.p2_verifiedGenCertAccept_sound

/-- info: 'UnisonBftCert.Proofs.p2_w1_subthreshold_steering_separation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.p2_w1_subthreshold_steering_separation

/-! ### UnisonBftCert.Proofs — P3 CheckpointEquivocation (7 Theorems: 2 `[]`, 5 `[propext]`) -/

/-- info: 'UnisonBftCert.Proofs.ub06_checkpoint_quorum_intersection' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub06_checkpoint_quorum_intersection

/-- info: 'UnisonBftCert.Proofs.ub07_equivocation_safety_no_conflict' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub07_equivocation_safety_no_conflict

/-- info: 'UnisonBftCert.Proofs.ub07_equivocation_slashing_accountability' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub07_equivocation_slashing_accountability

/-- info: 'UnisonBftCert.Proofs.p3_consensus_election_safety_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.p3_consensus_election_safety_bridge

/-- info: 'UnisonBftCert.Proofs.p3_checkpoint_commit_mono_no_rollback' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.p3_checkpoint_commit_mono_no_rollback

/-- info: 'UnisonBftCert.Proofs.p3_checkpoint_digest_deterministic' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.p3_checkpoint_digest_deterministic

/-- info: 'UnisonBftCert.Proofs.p3_w3_quorum_intersection_slash_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.p3_w3_quorum_intersection_slash_witness

/-! ### UnisonBftCert.Proofs — P4 ArgmaxAndBatchVerify (8 Theorems: 3 `[]`, 5 `[propext]`) -/

/-- info: 'UnisonBftCert.Proofs.ub08_argmax3_lr_eq_rl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub08_argmax3_lr_eq_rl

/-- info: 'UnisonBftCert.Proofs.ub08_argmax_unique_of_canonical_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub08_argmax_unique_of_canonical_spec

/-- info: 'UnisonBftCert.Proofs.ub08_argmaxLR_satisfies_canonical_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub08_argmaxLR_satisfies_canonical_spec

/-- info: 'UnisonBftCert.Proofs.ub08_argmaxRL_satisfies_canonical_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub08_argmaxRL_satisfies_canonical_spec

/-- info: 'UnisonBftCert.Proofs.ub08_argmaxLR_eq_argmaxRL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub08_argmaxLR_eq_argmaxRL

/-- info: 'UnisonBftCert.Proofs.ub09_verifySpecBatch_iff_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub09_verifySpecBatch_iff_eq

/-- info: 'UnisonBftCert.Proofs.ub09_spec_batch_soundness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub09_spec_batch_soundness

/-- info: 'UnisonBftCert.Proofs.ub09_spec_batch_single_poison_rejects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub09_spec_batch_single_poison_rejects

/-! ### UnisonBftCert.Proofs — P5 Channel1SphereLutBridge (5 Theorems: 2 `[]`, 3 `[propext]`) -/

/-- info: 'UnisonBftCert.Proofs.ub10_channel1_zero_float_drift' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub10_channel1_zero_float_drift

/-- info: 'UnisonBftCert.Proofs.ub10_no_integer_flip_of_margin' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub10_no_integer_flip_of_margin

/-- info: 'UnisonBftCert.Proofs.p5_spherelut_packed_exact_zero_drift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.p5_spherelut_packed_exact_zero_drift

/-- info: 'UnisonBftCert.Proofs.p5_channel1_audit_gate_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.p5_channel1_audit_gate_sound

/-- info: 'UnisonBftCert.Proofs.p5_channel1_witness_zero_drift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.p5_channel1_witness_zero_drift

/-! ### UnisonBftCert Root Capstone, Non-Vacuity & WireJson Hygiene (4 Theorems: 2 `[]`, 2 `[propext]`) -/

/-- info: 'UnisonBftCert.unisonbftcert_wire_json_lf_hygiene' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.unisonbftcert_wire_json_lf_hygiene

/-- info: 'UnisonBftCert.unisonbftcert_golden_rows_lf_hygiene' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.unisonbftcert_golden_rows_lf_hygiene

/-- info: 'UnisonBftCert.unisonbftcert_frontier_complete_pack' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.unisonbftcert_frontier_complete_pack

/-- info: 'UnisonBftCert.nonvacuity_valid_unison_inhabitant' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.nonvacuity_valid_unison_inhabitant

/-! ### UnisonBftCert.Proofs — P6 Stephen Cross-View Prophecy (`arXiv:2611.23811`, 20 Theorems: 5 `[]`, 15 `[propext]`) -/

/-- info: 'UnisonBftCert.Proofs.stephen_honest_quorum_overlap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_honest_quorum_overlap

/-- info: 'UnisonBftCert.Proofs.stephen_byz_quorum_honest_witness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_byz_quorum_honest_witness

/-- info: 'UnisonBftCert.Proofs.stephen_crash_quorum_overlap_witness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_crash_quorum_overlap_witness

/-- info: 'UnisonBftCert.Proofs.stephen_view_monotone' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_view_monotone

/-- info: 'UnisonBftCert.Proofs.stephen_rejected_preserves_state' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_rejected_preserves_state

/-- info: 'UnisonBftCert.Proofs.stephen_stale_view_sequencer_msg_rejected' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_stale_view_sequencer_msg_rejected

/-- info: 'UnisonBftCert.Proofs.stephen_nullified_slot_irreversible' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_nullified_slot_irreversible

/-- info: 'UnisonBftCert.Proofs.stephen_nullified_slot_irreversible_reachable' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_nullified_slot_irreversible_reachable

/-- info: 'UnisonBftCert.Proofs.stephen_committed_slot_immutable' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_committed_slot_immutable

/-- info: 'UnisonBftCert.Proofs.stephen_linearizable_prefix_monotone' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_linearizable_prefix_monotone

/-- info: 'UnisonBftCert.Proofs.stephen_prophecy_consistency_preserved' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_prophecy_consistency_preserved

/-- info: 'UnisonBftCert.Proofs.stephen_cross_view_prophecy_agreement' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_cross_view_prophecy_agreement

/-- info: 'UnisonBftCert.Proofs.stephen_prophecy_rules_out_nullify_after_commit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_prophecy_rules_out_nullify_after_commit

/-- info: 'UnisonBftCert.Proofs.stephen_under_quorum_rejected' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_under_quorum_rejected

/-- info: 'UnisonBftCert.Proofs.stephen_prophecy_violation_rejected' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_prophecy_violation_rejected

/-- info: 'UnisonBftCert.Proofs.stephen_nonvacuity_inhabitant' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_nonvacuity_inhabitant

/-- info: 'UnisonBftCert.Proofs.stephen_mutant_m01_under_quorum_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_mutant_m01_under_quorum_disproof

/-- info: 'UnisonBftCert.Proofs.stephen_mutant_m02_overwrite_nullified_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_mutant_m02_overwrite_nullified_disproof

/-- info: 'UnisonBftCert.Proofs.stephen_mutant_m03_stale_view_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_mutant_m03_stale_view_disproof

/-- info: 'UnisonBftCert.Proofs.stephen_mutant_m04_skip_prophecy_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_mutant_m04_skip_prophecy_disproof
