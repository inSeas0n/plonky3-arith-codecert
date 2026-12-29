# Security Policy (`Plonky3ArithCodeCert`)

## Scope & Defensive Posture

`Plonky3ArithCodeCert` is an independent Pure-`Init` Lean `4.37.0` and `#![forbid(unsafe_code)]`
Rust formal verification and `BugInjection/` non-vacuity campaign targeting
[`Plonky3/Plonky3`](https://github.com/Plonky3/Plonky3) pinned read-only at commit
`0d803737b681774186cd283b1fd2d8e493655c82` (workspace `0.8.0`, `MIT OR Apache-2.0`).

- **Zero Unpatched Live Security Vulnerabilities Reported:** All 12 live arithmetic,
  sponge-challenger, and FRI verifier security surface checks (`Mersenne31::Deserialize`
  canonical `< P` guard, `Monty31::monty_reduce` borrow correction for `BabyBear` &
  `KoalaBear`, `DuplexChallenger` `output_buffer.clear()` + capacity length-tag binding,
  and `verify_fri` `ZeroQueries` / `ZeroBlowup` / `ZeroFoldingArity` / `NoCommittedMatrices` /
  `GlobalMaxHeightTooLarge` / `CommitPhaseOpeningsCountMismatch` / `FinalPolyLengthMismatch`)
  are verified intact in pinned upstream `Plonky3/Plonky3` (`auto_embargo_latched = false`,
  `unpatched_findings = 0`, `zero_day_embargo_triggered = false`).
- **Defensive-Only Witnesses:** All `patches/m01..m04_*.diff` files inject synthetic safety
  regressions strictly inside disposable `TemporaryDirectory()` copies via
  `scripts/run_cve_reintro.py` to falsify vacuous proofs. Zero crash/DoS exploit payloads or
  weaponized inputs exist in this repository.

## Reporting a Vulnerability in Upstream `Plonky3/Plonky3`

If a future run of `scripts/audit_live_plonky3.py` or `golden_vectors_parity` trips
`auto_embargo_latched = true` or `zero_day_embargo_triggered = true`:

1. **Hold Strict Local Embargo:** Keep the finding strictly local (`0` public issues, `0` public
   PRs, `0` `git push` until coordinated disclosure concludes).
2. **Report Privately to Upstream:** Upstream `Plonky3/Plonky3` does not ship a standalone
   `SECURITY.md` file in its repository root; report vulnerabilities privately through the
   official GitHub Security Advisories channel:
   - GitHub Repository: `https://github.com/Plonky3/Plonky3`
   - Private Security Advisories: `https://github.com/Plonky3/Plonky3/security/advisories`
   - Public Maintainer Community (non-sensitive discussion only): `https://t.me/plonky3`

## Reporting a Proof or Harness Defect in `Plonky3ArithCodeCert`

For soundness bugs, TCB scanner bypasses, or reproducibility issues in `Plonky3ArithCodeCert`
itself, contact **Jordan D. Endres** (`jdendres93@gmail.com`, ORCID `0009-0007-1081-324X`,
`https://jordanendres.com`).

Independent personal research; not affiliated with, endorsed by, or sponsored by the Plonky3
maintainers, Polygon Labs / Polygon Zero, Succinct, Google LLC, Google DeepMind, or Alphabet Inc.
