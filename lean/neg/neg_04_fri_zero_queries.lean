import Plonky3ArithCodeCert

/-!
Negative control 04: falsifies claiming `verify_fri` accepts a vacuous `0`-query
FRI instance (`FriError::ZeroQueries`).
Must fail with Lean kernel refutation (`is false`).
-/

open Plonky3ArithCodeCert.Spec

theorem neg_04_fri_zero_queries_accepted :
    evalFriShapeVector 0 1 1 0 1 3 27 3 3 3 1 true true = true := by
  decide
