import Plonky3ArithCodeCert

/-!
Negative control 01: falsifies claiming `Mersenne31::Deserialize` accepts the
non-canonical zero alias `val = P = 2^31 - 1` (`2147483647`).
Must fail with Lean kernel refutation (`is false`).
-/

open Plonky3ArithCodeCert.Spec

theorem neg_01_m31_noncanonical_p_accepted :
    evalM31DeserVector MERSENNE31_P = true := by
  decide
