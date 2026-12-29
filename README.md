<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="Plonky3ArithCodeCert v1.0.0: Pure-Init Lean 4.37.0 and Safe Rust Formal Verification Suite for Plonky3/Plonky3 (0.8.0)" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Cryptography, Decentralized Protocols & Open Source · Formal Verification](https://jordanendres.com) · Related: [`constellation-core`](https://doi.org/10.5281/zenodo.25448872) · [Agent Index](llms.txt) · [Security Policy](SECURITY.md)
<!-- fleet:constellation:end -->

# Plonky3ArithCodeCert: Pure-Init Lean 4.37.0 & Safe Rust Formal Verification Suite for `Plonky3/Plonky3` (`0.8.0`)

[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20Pure--Init-1A73E8)](lean/lean-toolchain)
[![Palomar 5/5](https://img.shields.io/badge/Palomar-5%2F5%20%2B%20K6-0D7A44)](comparator.json)
[![Rust Parity](https://img.shields.io/badge/Safe%20Rust%20Parity-144%2F144%20(r%3D1.0)-7C3AED)](artifacts/rust_parity_receipt.json)
[![BugInjection](https://img.shields.io/badge/TempDir%20Bugs-4%2F4%20Caught-0D7A44)](artifacts/rc_cve_reintro_receipt.json)
[![Dual TCB](https://img.shields.io/badge/Tier--1%20Dual%20TCB-1.4293%25-C5221F)](docs/TRUSTED_BASE.md)
[![License](https://img.shields.io/badge/License-MIT%20%7C%20CC0%20%7C%20CC--BY--4.0-465366)](LICENSE)

Pure-`Init` Lean `4.37.0` (`0` Mathlib, `0 sorry`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`) real-code formal verification and `C3/A` Diffo `BugInjection` disproof suite targeting **`Plonky3/Plonky3`** (`p3-mersenne-31`, `p3-monty-31`, `p3-baby-bear`, `p3-koala-bear`, `p3-challenger`, `p3-fri`) pinned read-only at commit **`0d803737b681774186cd283b1fd2d8e493655c82`** (`0.8.0`, `MIT OR Apache-2.0`). Natively consumes verbatim vendored **`ConstellationCore v3.0.0`** across 6 canon pillars (`20` refs, `0` duplicate candidates) and drives unmodified `Plonky3` directly under `#![forbid(unsafe_code)]` Rust (`144/144` live parity, `r = 1.0`, `4/4` isolated TempDir mutant catches).

## Key Verified Results (`0 B` GPU)

| Gate | Measured Result | Artifact / Command |
|---|---|---|
| **Lean 4.37.0 Proof Tower (`lean/`)** | **79 / 79** Lake jobs (`30` positive modules: `29` project + `1` vendored `ConstellationCore v3.0.0`), **58** audited project public theorems (`34 []`, `24 [propext]`, `0` choice/`Quot.sound`/`sorryAx`) | `cd lean && lake build` · [`lean/VerifyAxioms.lean`](lean/VerifyAxioms.lean) |
| **Palomar `Challenge.lean` 5-Kernel + K6** | **5 / 5 kernels** (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`), **41** `example`s, **41** `#guard_msgs` pins (`23 []`, `18 [propext]`), Kernel #6 `PASS_TRUSTED_CLOSURE` (`0` smuggled) | [`comparator.json`](comparator.json) · [`lean/Challenge.lean`](lean/Challenge.lean) |
| **Live Safe-Rust `C3/A` Diffo Parity** | **144 / 144** Lean-emitted vectors (`72` accept + `72` reject, `36` per pillar; `pearson_r = 1.0`, `0` `unsafe`, `zero_day_embargo_triggered = false`, live tampered-mutant flip verified) | [`artifacts/rust_parity_receipt.json`](artifacts/rust_parity_receipt.json) · [`tests/test_diffo_golden_parity.py`](tests/test_diffo_golden_parity.py) |
| **`BugInjection/` & Isolated TempDir Reintro** | **4 / 4** constructive disproofs (`0 sorry`, `BugInjection.all_four_bugs_disproved`) + **4 / 4 `PASS_BUG_CAUGHT`** in isolated `TemporaryDirectory()` (`live_repo_unchanged = true`, `100%` direct public crate API) | [`artifacts/rc_cve_reintro_receipt.json`](artifacts/rc_cve_reintro_receipt.json) · [`patches/`](patches/) |
| **Anti-Goodhart Dual TCB (`41` Code Files)** | **Tier-1:** `86` LOC (**`1.4293%`** `<= 5.00%` of `6,017` project LOC; transitive `2.4098%`) · **Tier-2:** `779` · **Proofs:** `1,947` · **Safe Host:** `3,205` · **Vendor (`22,500`):** excluded (`28,517` full, `0.3016%`) | [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md) · [`artifacts/trust_boundary_report.json`](artifacts/trust_boundary_report.json) |
| **Negative Controls & Live Surface Audit** | **6 / 6** lowercase `lean/neg/neg_01..06_*.lean` refutations (`rc = 1`); **25 / 25** `trust_audit` self-tests; **12 / 12** live surface guards (`23` pinned files, `0` unpatched) | [`scripts/verify_all.py`](scripts/verify_all.py) · [`docs/REPORT.md`](docs/REPORT.md) |

## Four Certified Arithmetic, Sponge & FRI Mutants (`M1`–`M4`)

| ID | Target Crate & Guard | Pillar | Certified Headline Theorem (`<= {propext}`) | Canonical `WITNESS_*` Token (`4/4` Caught) |
| :---: | :--- | :---: | :--- | :--- |
| `M1` | `p3-mersenne-31` (`val < P` canonical deser) | `P1` | `Plonky3ArithCodeCert.Proofs.Mersenne31.evalMersenne31Deserialize_safe` | `WITNESS_M1_MERSENNE31_NONCANONICAL_P` |
| `M2` | `p3-monty-31` (`BabyBear`/`KoalaBear` borrow `corr`) | `P2` | `Plonky3ArithCodeCert.Proofs.Monty31.montyReduceCore_sound` | `WITNESS_M2_MONTY31_DROP_BORROW` |
| `M3` | `p3-challenger` (`output_buffer.clear` + len tag) | `P3` | `Plonky3ArithCodeCert.Proofs.DuplexChallenger.duplexAbsorb_separates_zero_extension` | `WITNESS_M3_DUPLEX_FROZEN_HEART` |
| `M4` | `p3-fri` (`ZeroQueries` & `openings.len()`) | `P4` | `Plonky3ArithCodeCert.Proofs.FriVerifier.evalFriVerifyShape_safe` | `WITNESS_M4_FRI_ZERO_QUERIES_OR_SHORT_OPENINGS` |

End-to-end compositional crown: `Plonky3ArithCodeCert.Proofs.Compositional.plonky3_end_to_end_crown` with concrete non-vacuity inhabitant `Plonky3ArithCodeCert.Proofs.Compositional.plonky3_crown_inhabited`.

## Quick Local Verification (`0 B` GPU)

```powershell
# Run from the repository root (plonky3-arith-codecert/)
$env:CUDA_VISIBLE_DEVICES = '-1'; $env:HIPPO_TELEMETRY = '0'; $env:CONNECTOME_DISABLE_LEDGER = '1'; $env:ELAN_NO_UPDATE = '1'; $env:PYTHONUTF8 = '1'
Push-Location lean; lake build; Pop-Location
python scripts/pin_upstream.py --verify
python scripts/trust_audit.py self-test
python scripts/verify_all.py --strict
uv run --no-project --with pytest pytest tests/ -v -p no:cacheprovider
```

## Attribution, Licensing & Non-Affiliation

- **Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI · ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · [`jordanendres.com`](https://jordanendres.com))
- **AI Verification Assistance:** Developed with AI assistance from **Gemini 4 Neon (XHigh)**; all Lean `4.37.0` proofs, disproofs, negative controls, `#![forbid(unsafe_code)]` Rust parity checks, isolated TempDir `BugInjection` runs, Kernel #6 closure audit, and `5/5` kernel replays were independently machine-verified.
- **Licenses:** Code: [`MIT`](LICENSE) · Data & receipts: [`CC0-1.0`](LICENSE-DATA-CC0) · Documentation: [`CC-BY-4.0`](LICENSE-DOCS-CC-BY-4.0). Upstream `Plonky3/Plonky3` remains under `MIT OR Apache-2.0`.
- **Affiliation Disclaimer:** Independent personal research by Jordan D. Endres; not affiliated with, endorsed by, or sponsored by the Plonky3 maintainers, Polygon Labs / Polygon Zero, Succinct, Google LLC, Google DeepMind, or Alphabet Inc.
