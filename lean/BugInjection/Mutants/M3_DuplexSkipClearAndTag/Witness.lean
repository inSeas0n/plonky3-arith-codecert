import Vendor.ConstellationCoreSingle
import Plonky3ArithCodeCert.Spec.DuplexChallengerModel

/-!
# BugInjection Mutant M3 — Witness (`m03_duplex_skip_output_clear_and_len_tag.diff`)

Targets `challenger/src/duplex_challenger.rs`: omitting `self.output_buffer.clear()`
in `observe()` leaves stale challenges buffered, and omitting the capacity length-tag
binding `self.sponge_state[RATE] += F::from_u8(num_absorbed as u8)` in `duplexing()`
collapses `[a]` and `[a, 0]` to identical pre-permutation sponge states (Frozen-Heart).
-/

namespace BugInjection.Mutants.M3_DuplexSkipClearAndTag

open Plonky3ArithCodeCert.Spec

/-- Clean BabyBear Frozen-Heart check on element `a`:
    1. Absorbing `[a]` vs `[a, 0]` yields strictly distinct pre-permutation states.
    2. Observing `a` into a state with buffered output clears `outputBuf`. -/
def m3CleanSafe (a : Nat) : Bool :=
  let st0 := duplexInit DUPLEX_RATE DUPLEX_WIDTH BABYBEAR_P
  let s1 := duplexAbsorbPrePerm { st0 with inputBuf := [a % BABYBEAR_P] }
  let s2 := duplexAbsorbPrePerm { st0 with inputBuf := [a % BABYBEAR_P, 0] }
  let stWithOut := { st0 with outputBuf := [99] }
  let stAfterObs := duplexObserve stWithOut a
  !(p3ListNatEq s1 s2) && Nat.beq stAfterObs.outputBuf.length 0

/-- Buggy pre-permutation absorb omitting capacity length-tag binding
    (mirrors `patches/m03_duplex_skip_output_clear_and_len_tag.diff`). -/
def m3BuggyAbsorbPrePerm (st : DuplexState) : List Nat :=
  let numAbs := st.inputBuf.length
  let s1 := p3OverwriteFrom st.sponge 0 st.prime st.inputBuf
  match numAbs with
  | 0 => s1
  | _ + 1 => p3ZeroRange s1 numAbs (st.rate - numAbs)

/-- Buggy `observe` omitting `output_buffer.clear()`
    (mirrors `patches/m03_duplex_skip_output_clear_and_len_tag.diff`). -/
def m3BuggyObserve (st : DuplexState) (val : Nat) : DuplexState :=
  { st with inputBuf := st.inputBuf ++ [val % st.prime] }

/-- Buggy safety check under `patches/m03_duplex_skip_output_clear_and_len_tag.diff`. -/
def m3BuggySafe (a : Nat) : Bool :=
  let st0 := duplexInit DUPLEX_RATE DUPLEX_WIDTH BABYBEAR_P
  let s1 := m3BuggyAbsorbPrePerm { st0 with inputBuf := [a % BABYBEAR_P] }
  let s2 := m3BuggyAbsorbPrePerm { st0 with inputBuf := [a % BABYBEAR_P, 0] }
  let stWithOut := { st0 with outputBuf := [99] }
  let stAfterObs := m3BuggyObserve stWithOut a
  !(p3ListNatEq s1 s2) && Nat.beq stAfterObs.outputBuf.length 0

/-- Concrete counterexample: `a = 5` (`[5]` vs `[5, 0]` collide and stale `[99]` survives `observe`). -/
def witnessM3 : Nat := 5

end BugInjection.Mutants.M3_DuplexSkipClearAndTag
