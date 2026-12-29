import Plonky3ArithCodeCert

/-!
Negative control 03: falsifies claiming unhardened `DuplexChallenger` (`M3`,
skipping `output_buffer.clear()` and capacity length-tag) passes Frozen-Heart check.
Must fail with Lean kernel refutation (`is false`).
-/

open BugInjection.Mutants.M3_DuplexSkipClearAndTag

theorem neg_03_duplex_frozen_heart_safe :
    m3BuggySafe witnessM3 = true := by
  decide
