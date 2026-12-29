import Plonky3ArithCodeCert

/-!
# Complete Axiom Audit (`VerifyAxioms.lean`)

Audits all 58 public project-owned theorems across `Plonky3ArithCodeCert` and `BugInjection`
with exact `#guard_msgs (whitespace := lax) in #print axioms` pins (`<= {propext}`,
`0 Classical.choice`, `0 Quot.sound`, `0 sorryAx`, `0 native_decide`).
-/

/-- info: 'Plonky3ArithCodeCert.Spec.allGoldenVectors_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Spec.allGoldenVectors_length
/-- info: 'Plonky3ArithCodeCert.Spec.allGoldenVectors_accept_count' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Spec.allGoldenVectors_accept_count
/-- info: 'Plonky3ArithCodeCert.Spec.allGoldenVectors_reject_count' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Spec.allGoldenVectors_reject_count
/-- info: 'Plonky3ArithCodeCert.Spec.allGoldenVectors_parity_certified' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Spec.allGoldenVectors_parity_certified

/-- info: 'Plonky3ArithCodeCert.Proofs.Mersenne31.mersenne31_canonical_unique' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Mersenne31.mersenne31_canonical_unique
/-- info: 'Plonky3ArithCodeCert.Proofs.Mersenne31.mersenne31_deserialize_rejects_p_zero_alias' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Mersenne31.mersenne31_deserialize_rejects_p_zero_alias
/-- info: 'Plonky3ArithCodeCert.Proofs.Mersenne31.m31New_lt_prime' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Mersenne31.m31New_lt_prime
/-- info: 'Plonky3ArithCodeCert.Proofs.Mersenne31.m31AsCanonical_idempotent_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Mersenne31.m31AsCanonical_idempotent_lt
/-- info: 'Plonky3ArithCodeCert.Proofs.Mersenne31.m31AsCanonical_maps_p_to_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Mersenne31.m31AsCanonical_maps_p_to_zero
/-- info: 'Plonky3ArithCodeCert.Proofs.Mersenne31.m31FromCanonicalChecked_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Mersenne31.m31FromCanonicalChecked_iff
/-- info: 'Plonky3ArithCodeCert.Proofs.Mersenne31.evalMersenne31Deserialize_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Mersenne31.evalMersenne31Deserialize_safe

/-- info: 'Plonky3ArithCodeCert.Proofs.Monty31.babybear_monty_params_valid' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Monty31.babybear_monty_params_valid
/-- info: 'Plonky3ArithCodeCert.Proofs.Monty31.koalabear_monty_params_valid' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Monty31.koalabear_monty_params_valid
/-- info: 'Plonky3ArithCodeCert.Proofs.Monty31.montyReduceCore_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Monty31.montyReduceCore_sound
/-- info: 'Plonky3ArithCodeCert.Proofs.Monty31.babybear_monty_reduce_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Monty31.babybear_monty_reduce_sound
/-- info: 'Plonky3ArithCodeCert.Proofs.Monty31.koalabear_monty_reduce_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Monty31.koalabear_monty_reduce_sound
/-- info: 'Plonky3ArithCodeCert.Proofs.Monty31.monty_roundtrip_canonical' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Monty31.monty_roundtrip_canonical
/-- info: 'Plonky3ArithCodeCert.Proofs.Monty31.evalMontyReduce_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Monty31.evalMontyReduce_safe

/-- info: 'Plonky3ArithCodeCert.Proofs.DuplexChallenger.duplexObserve_clears_outputBuf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.DuplexChallenger.duplexObserve_clears_outputBuf
/-- info: 'Plonky3ArithCodeCert.Proofs.DuplexChallenger.duplexAbsorb_separates_zero_extension' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.DuplexChallenger.duplexAbsorb_separates_zero_extension
/-- info: 'Plonky3ArithCodeCert.Proofs.DuplexChallenger.duplexAbsorb_babybear_separates_zero_extension' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.DuplexChallenger.duplexAbsorb_babybear_separates_zero_extension
/-- info: 'Plonky3ArithCodeCert.Proofs.DuplexChallenger.evalDuplexTransition_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.DuplexChallenger.evalDuplexTransition_safe
/-- info: 'Plonky3ArithCodeCert.Proofs.DuplexChallenger.duplexObsSys_all_reachable_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.DuplexChallenger.duplexObsSys_all_reachable_safe
/-- info: 'Plonky3ArithCodeCert.Proofs.DuplexChallenger.duplexObsSys_blocks_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.DuplexChallenger.duplexObsSys_blocks_mono

/-- info: 'Plonky3ArithCodeCert.Proofs.FriVerifier.computeLogArity_le_max' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.FriVerifier.computeLogArity_le_max
/-- info: 'Plonky3ArithCodeCert.Proofs.FriVerifier.computeLogArity_le_target' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.FriVerifier.computeLogArity_le_target
/-- info: 'Plonky3ArithCodeCert.Proofs.FriVerifier.foldSchedule_reference_examples' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.FriVerifier.foldSchedule_reference_examples
/-- info: 'Plonky3ArithCodeCert.Proofs.FriVerifier.foldScheduleFuel_mem_range' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.FriVerifier.foldScheduleFuel_mem_range
/-- info: 'Plonky3ArithCodeCert.Proofs.FriVerifier.foldSchedule_mem_range' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.FriVerifier.foldSchedule_mem_range
/-- info: 'Plonky3ArithCodeCert.Proofs.FriVerifier.evalFriVerifyShape_rejects_zero_queries' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.FriVerifier.evalFriVerifyShape_rejects_zero_queries
/-- info: 'Plonky3ArithCodeCert.Proofs.FriVerifier.evalFriVerifyShape_rejects_openings_mismatch' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.FriVerifier.evalFriVerifyShape_rejects_openings_mismatch
/-- info: 'Plonky3ArithCodeCert.Proofs.FriVerifier.evalFriVerifyShape_rejects_final_poly_mismatch' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.FriVerifier.evalFriVerifyShape_rejects_final_poly_mismatch
/-- info: 'Plonky3ArithCodeCert.Proofs.FriVerifier.evalFriVerifyShape_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.FriVerifier.evalFriVerifyShape_safe
/-- info: 'Plonky3ArithCodeCert.Proofs.FriVerifier.friObsSys_all_reachable_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.FriVerifier.friObsSys_all_reachable_safe
/-- info: 'Plonky3ArithCodeCert.Proofs.FriVerifier.friObsSys_rounds_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.FriVerifier.friObsSys_rounds_mono

/-- info: 'Plonky3ArithCodeCert.Proofs.Compositional.antiGoodhart_dualTcb_dominates' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Compositional.antiGoodhart_dualTcb_dominates
/-- info: 'Plonky3ArithCodeCert.Proofs.Compositional.antiGoodhart_gaming_control_rejected' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Compositional.antiGoodhart_gaming_control_rejected
/-- info: 'Plonky3ArithCodeCert.Proofs.Compositional.plonky3_end_to_end_crown' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Compositional.plonky3_end_to_end_crown
/-- info: 'Plonky3ArithCodeCert.Proofs.Compositional.plonky3_crown_inhabited' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Compositional.plonky3_crown_inhabited
/-- info: 'Plonky3ArithCodeCert.Proofs.Compositional.plonky3_bugcert_dual_tcb_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Compositional.plonky3_bugcert_dual_tcb_bridge
/-- info: 'Plonky3ArithCodeCert.Proofs.Compositional.plonky3_trustedClosure_qedLeaf_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Compositional.plonky3_trustedClosure_qedLeaf_bridge
/-- info: 'Plonky3ArithCodeCert.Proofs.Compositional.plonky3_u32_add_no_overflow_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Compositional.plonky3_u32_add_no_overflow_bridge
/-- info: 'Plonky3ArithCodeCert.Proofs.Compositional.plonky3_fold_schedule_checkAll_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Compositional.plonky3_fold_schedule_checkAll_bridge

/-- info: 'BugInjection.Mutants.M1_Mersenne31NonCanonicalP.clean_safe_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M1_Mersenne31NonCanonicalP.clean_safe_all
/-- info: 'BugInjection.Mutants.M1_Mersenne31NonCanonicalP.nonvacuous_separation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M1_Mersenne31NonCanonicalP.nonvacuous_separation
/-- info: 'BugInjection.Mutants.M1_Mersenne31NonCanonicalP.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M1_Mersenne31NonCanonicalP.buggy_not_safe
/-- info: 'BugInjection.Mutants.M2_Monty31DropBorrow.clean_safe_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M2_Monty31DropBorrow.clean_safe_all
/-- info: 'BugInjection.Mutants.M2_Monty31DropBorrow.nonvacuous_separation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M2_Monty31DropBorrow.nonvacuous_separation
/-- info: 'BugInjection.Mutants.M2_Monty31DropBorrow.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M2_Monty31DropBorrow.buggy_not_safe
/-- info: 'BugInjection.Mutants.M3_DuplexSkipClearAndTag.clean_safe_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M3_DuplexSkipClearAndTag.clean_safe_all
/-- info: 'BugInjection.Mutants.M3_DuplexSkipClearAndTag.nonvacuous_separation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M3_DuplexSkipClearAndTag.nonvacuous_separation
/-- info: 'BugInjection.Mutants.M3_DuplexSkipClearAndTag.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M3_DuplexSkipClearAndTag.buggy_not_safe
/-- info: 'BugInjection.Mutants.M4_FriZeroQueriesOrShortOpenings.clean_safe_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M4_FriZeroQueriesOrShortOpenings.clean_safe_all
/-- info: 'BugInjection.Mutants.M4_FriZeroQueriesOrShortOpenings.nonvacuous_separation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M4_FriZeroQueriesOrShortOpenings.nonvacuous_separation
/-- info: 'BugInjection.Mutants.M4_FriZeroQueriesOrShortOpenings.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M4_FriZeroQueriesOrShortOpenings.buggy_not_safe
/-- info: 'BugInjection.all_four_bugs_disproved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.all_four_bugs_disproved
/-- info: 'BugInjection.all_four_bugs_nonvacuous' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.all_four_bugs_nonvacuous
/-- info: 'BugInjection.liveBugSlots_all_pass' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.liveBugSlots_all_pass
