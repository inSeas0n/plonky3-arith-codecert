# Mutant M4: FRI Verifier Bypasses `ZeroQueries` & `CommitPhaseOpeningsCountMismatch`

- **Target:** `fri/src/verifier.rs` (`pub fn verify_fri`)
- **Patch:** `patches/m04_fri_allow_zero_queries_or_short_openings.diff`
- **Witness Token:** `WITNESS_M4_FRI_ZERO_QUERIES_OR_SHORT_OPENINGS`
- **Lean Disproof:** `BugInjection.Mutants.M4_FriZeroQueriesOrShortOpenings.buggy_not_safe`
- **Impact:** Bypassing `params.num_queries == 0` admits vacuous zero-query FRI instances, and bypassing `proof.commit_phase_openings.len() != num_rounds` lets trailing folding rounds silently truncate.
