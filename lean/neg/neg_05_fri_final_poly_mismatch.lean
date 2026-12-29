import Plonky3ArithCodeCert

/-!
Negative control 05: falsifies claiming `verify_fri` accepts a mismatched
final polynomial length (`final_poly.len = 2` vs expected `2^0 = 1`).
Must fail with Lean kernel refutation (`is false`).
-/

open Plonky3ArithCodeCert.Spec

theorem neg_05_fri_final_poly_mismatch_accepted :
    evalFriShapeVector 2 1 1 0 1 3 27 3 3 3 2 true true = true := by
  decide
