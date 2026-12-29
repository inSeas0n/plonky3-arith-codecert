import Plonky3ArithCodeCert

/-!
Negative control 06: falsifies claiming Anti-Goodhart Dual-TCB passes when
project-owned Tier-1 is 10% (`10 / 100`) padded by `20,000` vendored LOC.
Must fail with Lean kernel refutation (`is false`).
-/

open Plonky3ArithCodeCert.Spec

theorem neg_06_anti_goodhart_vendor_padding :
    Plonky3DualTcbDominance 10 100 20000 := by
  unfold Plonky3DualTcbDominance
  decide
