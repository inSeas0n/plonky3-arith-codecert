# Mutant M3: `DuplexChallenger` Omits `output_buffer.clear()` & Capacity Length-Tag

- **Target:** `challenger/src/duplex_challenger.rs` (`DuplexChallenger::duplexing`, `CanObserve::observe`)
- **Patch:** `patches/m03_duplex_skip_output_clear_and_len_tag.diff`
- **Witness Token:** `WITNESS_M3_DUPLEX_FROZEN_HEART`
- **Lean Disproof:** `BugInjection.Mutants.M3_DuplexSkipClearAndTag.buggy_not_safe`
- **Impact:** Omitting `output_buffer.clear()` retains stale squeezed challenges across observations, and omitting `sponge_state[RATE] += F::from_u8(num_absorbed as u8)` collapses `[a]` and `[a, 0]` to identical Fiat-Shamir states.
