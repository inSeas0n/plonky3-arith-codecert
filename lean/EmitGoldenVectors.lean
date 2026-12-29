import Plonky3ArithCodeCert.Spec.VectorSchema

/-!
# Deterministic Golden-Vector Emitter (`EmitGoldenVectors.lean`)

Writes `144` deterministic accept + reject vectors (`72` accept, `72` reject;
`36` per pillar) terminated by a single LF via `IO.print`.
Supports `--stdout` for CI `diff -u ../artifacts/golden_vectors.json -`
or writes directly to `../artifacts/golden_vectors.json` by default.
-/

open Plonky3ArithCodeCert.Spec

def main (args : List String) : IO Unit := do
  let out := renderGoldenFileJson allGoldenVectors
  match args with
  | ["--stdout"] =>
    IO.print out
  | ["--write", path] =>
    IO.FS.writeFile path out
  | _ =>
    IO.FS.writeFile "../artifacts/golden_vectors.json" out
    IO.print out
