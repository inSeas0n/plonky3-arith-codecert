# Plonky3ArithCodeCert v1.0.0: Pure-Init Lean 4.37.0 & Safe-Rust Formal Verification of `Plonky3/Plonky3` Arithmetic, `DuplexChallenger` & FRI Verifier

**Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI · ORCID `0009-0007-1081-324X` · `https://jordanendres.com`)  
**AI Verification Assistance:** Gemini 4 Neon (XHigh) — all Lean `4.37.0` proofs, disproofs, negative controls, `#![forbid(unsafe_code)]` Rust parity tests, isolated `TemporaryDirectory()` mutant kills, Kernel #6 closure audit, and `5/5` kernel replays were independently machine-checked.  
**Upstream Anchor:** [`Plonky3/Plonky3`](https://github.com/Plonky3/Plonky3), read-only pinned commit `0d803737b681774186cd283b1fd2d8e493655c82` (workspace `0.8.0`, `MIT OR Apache-2.0`).  
**Vendored Canon:** `ConstellationCore v3.0.0` (`https://doi.org/10.5281/zenodo.25448872`), verbatim `lean/Vendor/ConstellationCoreSingle.lean` (`1,186,139` bytes, SHA-256 `0913be806d54483676e3aad9579486d5737421653eecd404dbee34c8b7ff178e`, excluded from Tier-1 TCB).  
**Affiliation Disclaimer:** Independent personal research by Jordan D. Endres; not affiliated with, endorsed by, or sponsored by the Plonky3 maintainers, Polygon Labs / Polygon Zero, Succinct, Google LLC, Google DeepMind, or Alphabet Inc.

---

## 1. Executive Summary

Zero-knowledge STARK proving systems built on `Plonky3` depend on four foundational soundness boundaries: canonical prime-field deserialization (`p3-mersenne-31`), overflow-free Montgomery modular reduction (`p3-monty-31` instantiated for `p3-baby-bear` and `p3-koala-bear`), prefix-free Fiat-Shamir transcript binding (`p3-challenger` `DuplexChallenger`), and fail-closed FRI verifier parameter, schedule, and degree guards (`p3-fri` `verify_fri`). Subtle regressions across any of these layers enable proof malleability, arithmetic corruption, Frozen-Heart challenge collisions, or vacuous proof acceptance.

`Plonky3ArithCodeCert v1.0.0` delivers an end-to-end Pure-`Init` Lean `4.37.0` (`0` Mathlib, `0 sorry`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`) formal verification and `C3/A` Diffo `BugInjection` disproof suite coupled directly to unmodified upstream `Plonky3` crates via a `#![forbid(unsafe_code)]` Rust harness (`rust_harness/`). Across **30** positive Lean modules (`29` project-owned + `1` verbatim vendored `ConstellationCoreSingle.lean`, `79/79` Lake jobs), the campaign:

1. Proves **58** audited project-owned public theorems (`34` zero-axiom `[]`, `24` `[propext]`) audited 1:1 in `lean/VerifyAxioms.lean` and **41** headline anonymous `example`s with `41` `#guard_msgs` pins (`23 []`, `18 [propext]`) in `lean/Challenge.lean`, replayed across **5/5** independent Lean 4 kernels (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`) with Palomar Kernel #6 `PASS_TRUSTED_CLOSURE` (`0` smuggled constants).
2. Natively consumes **6** `ConstellationCore v3.0.0` pillars (`BugCert`, `CertComb`, `CryptoPrim`, `Protocol`, `TrustedClosure`, `WireJson`; `20` canon refs, `0` duplicate candidates under `rc trust-audit reuse-audit --require-core-pin --strict`).
3. Emits **144** deterministic accept + reject golden vectors (`72` accept, `72` reject; `36` per pillar) verified bit-for-bit (`144/144`, `pearson_r = 1.0`, `0` `unsafe`, `zero_day_embargo_triggered = false`) against live unmodified `Plonky3` crates, backed by a live tampered-mutant negative control in `tests/test_diffo_golden_parity.py`.
4. Proves **4/4** constructive `BugInjection` disproofs (`BugInjection.all_four_bugs_disproved`) paired with **4/4** unified upstream Rust mutation diffs (`patches/m01..m04_*.diff`), all caught (`4/4 PASS_BUG_CAUGHT`, `live_repo_unchanged = true`) in isolated `TemporaryDirectory()` executions via `rc trust-audit cve-reintro`.
5. Enforces Anti-Goodhart Dual-TCB accounting with Tier-1 `SecuritySpec.lean` at **1.4293%** (`86 / 6,017` project-owned LOC; transitive closure `145 / 6,017 = 2.4098% <= 5.00%`; excluding `22,500` LOC vendored canon; `28,517` full-repo LOC, `0.3016%`), backed by **6/6** lowercase semantic negative controls (`lean/neg/neg_01..06_*.lean`) and **25/25** hardened `trust_audit` self-tests.

---

## 2. Five Formal Verification Pillars & Headline Theorems

### Pillar 1 (`P1`): `Mersenne31` Canonicality & Non-Malleability (`mersenne-31/src/mersenne_31.rs`)

In `Mersenne31` (`P = 2^31 - 1 = 2,147,483,647`), internal 31-bit limbs may hold `P` as a second representation of `0`, so wire deserialization must reject `val >= P` to prevent proof re-encoding without a witness.

- `Plonky3ArithCodeCert.Proofs.Mersenne31.mersenne31_canonical_unique` (`[propext]`): proves `a < P` and `b < P` with `a % P = b % P` implies `a = b`.
- `Plonky3ArithCodeCert.Proofs.Mersenne31.mersenne31_deserialize_rejects_p_zero_alias` (`[]`): proves `evalMersenne31Deserialize MERSENNE31_P = none`.
- `Plonky3ArithCodeCert.Proofs.Mersenne31.m31New_lt_prime` (`[]`), `Plonky3ArithCodeCert.Proofs.Mersenne31.m31AsCanonical_idempotent_lt` (`[]`), `Plonky3ArithCodeCert.Proofs.Mersenne31.m31AsCanonical_maps_p_to_zero` (`[]`), and `Plonky3ArithCodeCert.Proofs.Mersenne31.m31FromCanonicalChecked_iff` (`[]`): certify reduction range, canonical idempotence, zero-alias collapse, and exact `[0, P)` checked conversion.
- `Plonky3ArithCodeCert.Proofs.Mersenne31.evalMersenne31Deserialize_safe` (`[]`): proves bidirectional soundness, liveness, and rejection for Tier-1 `Mersenne31CanonicalSpec`.

### Pillar 2 (`P2`): Universal `Monty31` (`BabyBear` & `KoalaBear`) Montgomery Reduction (`monty-31/src/utils.rs`)

Montgomery reduction (Montgomery, 1985) computes `x * R^{-1} mod P` for `R = 2^32` using `t = (x * MU) mod 2^32`, `u = t * P`, and `x_sub_u = x.overflowing_sub(u)` with conditional borrow correction `corr = if over { P } else { 0 }`. Our Pure-`Init` Lean proof establishes universal correctness across the full 64-bit precondition domain `[0, 2^32 * P)` (over `8.6e18` `BabyBear` inputs and `9.1e18` `KoalaBear` inputs) without `Classical.choice` or `Quot.sound`.

- `Plonky3ArithCodeCert.Proofs.Monty31.babybear_monty_params_valid` (`[]`) and `Plonky3ArithCodeCert.Proofs.Monty31.koalabear_monty_params_valid` (`[]`): certify `(P * MU) % 2^32 = 1` and `0 < P < 2^32` for `BabyBear` (`2013265921`, `2281701377`) and `KoalaBear` (`2130706433`, `2164260865`).
- `Plonky3ArithCodeCert.Proofs.Monty31.montyReduceCore_sound` (`[propext]`): proves for any valid `(prime, mu)` and any `x < 2^32 * prime`, `montyReduceCore prime mu x < prime` and `(montyReduceCore prime mu x * 2^32) % prime = x % prime`.
- `Plonky3ArithCodeCert.Proofs.Monty31.babybear_monty_reduce_sound` (`[propext]`) and `Plonky3ArithCodeCert.Proofs.Monty31.koalabear_monty_reduce_sound` (`[propext]`): instantiate universal soundness for `BabyBear` and `KoalaBear`.
- `Plonky3ArithCodeCert.Proofs.Monty31.monty_roundtrip_canonical` (`[propext]`): proves `montyFromMonty prime mu (montyToMonty prime a) = a` for all canonical `a < prime`.
- `Plonky3ArithCodeCert.Proofs.Monty31.evalMontyReduce_safe` (`[propext]`): certifies bidirectional Tier-1 `Monty31ReductionSpec`.

### Pillar 3 (`P3`): `DuplexChallenger` Frozen-Heart Defense (`challenger/src/duplex_challenger.rs`)

Weak Fiat-Shamir transcripts ("Frozen Heart"; Dao et al., 2023) and unpadded sponge absorption collisions (Bertoni et al., 2007/2008; motivated upstream by `GHSA-3g92-f9ch-qjcm` and `GHSA-vj64-rjf3-w3v7`) arise if stale squeezed challenges survive `observe()` or if absorbing `[a]` and `[a, 0]` reach identical sponge states.

- `Plonky3ArithCodeCert.Proofs.DuplexChallenger.duplexObserve_clears_outputBuf` (`[propext]`): proves every non-flushing `observe(v)` leaves `outputBuf = []`.
- `Plonky3ArithCodeCert.Proofs.DuplexChallenger.duplexAbsorb_separates_zero_extension` (`[propext]`) and `Plonky3ArithCodeCert.Proofs.DuplexChallenger.duplexAbsorb_babybear_separates_zero_extension` (`[propext]`): prove that binding `num_absorbed` into `sponge[rate]` strictly separates `[a]` from `[a, 0]` for every field element `a : Nat`.
- `Plonky3ArithCodeCert.Proofs.DuplexChallenger.evalDuplexTransition_safe` (`[propext]`): certifies bidirectional Tier-1 `DuplexFiatShamirBindingSpec`, enforcing `o.capLenTag = (prevCap + numAbsorbed) % prime` and strict modular separation `o.capLenTag ≠ prevCap % prime` directly from the sponge transition state.
- `Plonky3ArithCodeCert.Proofs.DuplexChallenger.duplexObsSys_all_reachable_safe` (`[]`) and `Plonky3ArithCodeCert.Proofs.DuplexChallenger.duplexObsSys_blocks_mono` (`[]`): prove operational reachability safety and monotone block progress over the abstract `ConstellationCore.Protocol.TransSys` (`duplexObsSys` via `ConstellationCore.BugCert.obsSys`).

### Pillar 4 (`P4`): FRI Verifier Shape, Schedule & Degree Soundness (`fri/src/{config,verifier}.rs`)

FRI low-degree testing (Ben-Sasson et al., 2018; Haböck, 2022) requires fail-closed parameter and proof-shape validation before transcript replay and query folding (motivated upstream by FRI parameter/shape advisories `GHSA-m23j-cj9m-ppg9` and `GHSA-f69f-5fx9-w9r9`, alongside the PCS/FRI transcript-binding advisory `GHSA-vrmm-4mm5-38vm`).

- `Plonky3ArithCodeCert.Proofs.FriVerifier.computeLogArity_le_max` (`[propext]`), `Plonky3ArithCodeCert.Proofs.FriVerifier.computeLogArity_le_target` (`[propext]`), `Plonky3ArithCodeCert.Proofs.FriVerifier.foldScheduleFuel_mem_range` (`[propext]`), `Plonky3ArithCodeCert.Proofs.FriVerifier.foldSchedule_mem_range` (`[propext]`), and `Plonky3ArithCodeCert.Proofs.FriVerifier.foldSchedule_reference_examples` (`[]`): certify arity caps, target bounds, universal `1 ≤ a ∧ a ≤ maxLogArity` schedule-entry membership across arbitrary strictly descending input log-heights, and exact `fold_schedule` reference trajectories.
- `Plonky3ArithCodeCert.Proofs.FriVerifier.evalFriVerifyShape_rejects_zero_queries` (`[]`), `Plonky3ArithCodeCert.Proofs.FriVerifier.evalFriVerifyShape_rejects_openings_mismatch` (`[]`), and `Plonky3ArithCodeCert.Proofs.FriVerifier.evalFriVerifyShape_rejects_final_poly_mismatch` (`[]`): certify unconditional rejection of zero-query instances, truncated commit-phase openings, and mismatched final polynomial degrees.
- `Plonky3ArithCodeCert.Proofs.FriVerifier.evalFriVerifyShape_safe` (`[propext]`): certifies full bidirectional Tier-1 `FriVerifierScheduleSpec`.
- `Plonky3ArithCodeCert.Proofs.FriVerifier.friObsSys_all_reachable_safe` (`[propext]`) and `Plonky3ArithCodeCert.Proofs.FriVerifier.friObsSys_rounds_mono` (`[]`): prove monotone folding reachability safety over the abstract `ConstellationCore.Protocol.TransSys` (`friObsSys`).

### Pillar 5 (`P5`): Compositional Crown, Dual-TCB & `ConstellationCore v3.0.0` Bridges

- `Plonky3ArithCodeCert.Proofs.Compositional.plonky3_end_to_end_crown` (`[propext]`): composes Pillars 1–4 (binding tightened `DuplexFiatShamirBindingSpec` alongside concrete `duplexObserve_clears_outputBuf` and `duplexAbsorb_separates_zero_extension`) with Anti-Goodhart Dual-TCB dominance across arbitrary inputs.
- `Plonky3ArithCodeCert.Proofs.Compositional.plonky3_crown_inhabited` (`[propext]`): constructs a concrete simultaneous acceptance witness across all 4 Plonky3 evaluators (`Mersenne31`, `BabyBear` `Monty31`, `DuplexChallenger`, `FRI Verifier`) and Dual-TCB dominance.
- `Plonky3ArithCodeCert.Proofs.Compositional.antiGoodhart_dualTcb_dominates` (`[]`) and `Plonky3ArithCodeCert.Proofs.Compositional.antiGoodhart_gaming_control_rejected` (`[]`): prove ex-vendor dominance and refute vendor-LOC denominator padding.
- `Plonky3ArithCodeCert.Proofs.Compositional.plonky3_bugcert_dual_tcb_bridge` (`[]`), `Plonky3ArithCodeCert.Proofs.Compositional.plonky3_trustedClosure_qedLeaf_bridge` (`[propext]`), `Plonky3ArithCodeCert.Proofs.Compositional.plonky3_u32_add_no_overflow_bridge` (`[propext]`), and `Plonky3ArithCodeCert.Proofs.Compositional.plonky3_fold_schedule_checkAll_bridge` (`[]`): natively bind `ConstellationCore v3.0.0` canon lemmas.
- `Plonky3ArithCodeCert.Spec.allGoldenVectors_length` (`[propext]`), `Plonky3ArithCodeCert.Spec.allGoldenVectors_accept_count` (`[]`), `Plonky3ArithCodeCert.Spec.allGoldenVectors_reject_count` (`[]`), and `Plonky3ArithCodeCert.Spec.allGoldenVectors_parity_certified` (`[]`): certify all 144 deterministic golden vectors (`72` accept, `72` reject).

---

## 3. Complete Per-Module Axiom Audit (`VerifyAxioms.lean`)

All **58** project-owned public theorems satisfy `<= {propext}` (`0 Classical.choice`, `0 Quot.sound`, `0 sorryAx`, `0 native_decide`):

| Lean Namespace / Module | Zero-Axiom `[]` | `[propext]` | Total |
| :--- | :---: | :---: | :---: |
| `Plonky3ArithCodeCert.Spec` (`VectorSchema.lean`) | 3 | 1 | 4 |
| `Plonky3ArithCodeCert.Proofs.Mersenne31` | 6 | 1 | 7 |
| `Plonky3ArithCodeCert.Proofs.Monty31` | 2 | 5 | 7 |
| `Plonky3ArithCodeCert.Proofs.DuplexChallenger` | 2 | 4 | 6 |
| `Plonky3ArithCodeCert.Proofs.FriVerifier` | 5 | 6 | 11 |
| `Plonky3ArithCodeCert.Proofs.Compositional` | 4 | 4 | 8 |
| `BugInjection.Mutants.M1_Mersenne31NonCanonicalP` | 3 | 0 | 3 |
| `BugInjection.Mutants.M2_Monty31DropBorrow` | 2 | 1 | 3 |
| `BugInjection.Mutants.M3_DuplexSkipClearAndTag` | 2 | 1 | 3 |
| `BugInjection.Mutants.M4_FriZeroQueriesOrShortOpenings` | 2 | 1 | 3 |
| `BugInjection` (`All.lean`) | 3 | 0 | 3 |
| **Total Audited Project Public Theorems** | **34** | **24** | **58** |

In `lean/Challenge.lean`, **41** anonymous `example` restatements are paired 1:1 with **41** `#guard_msgs` axiom pins (`23 []` + `18 [propext]`).

---

## 4. `BugInjection/` Non-Vacuity Disproofs & Isolated TempDir Kills (`4/4`)

Each mutant under `lean/BugInjection/Mutants/` includes `Witness.lean`, `NonVacuity.lean` (proving universal `clean_safe_all` and `nonvacuous_separation`), `Disproof.lean` (proving `buggy_not_safe` with `0 sorry`), `witness.json`, `README.md`, and a `git apply --check`-verified unified `.diff` against `third_party/plonky3`. `BugInjection.liveBugSlots` dynamically evaluates every `ClauseResult` from live clean-vs-buggy witness predicates across all 4 slots (including both sub-checks for `M2`–`M4`), and aggregate theorems `BugInjection.all_four_bugs_disproved`, `BugInjection.all_four_bugs_nonvacuous`, and `BugInjection.liveBugSlots_all_pass` all compile with zero axioms (`[]`).

| ID | Patch (`patches/`) | Lean Disproof | Live TempDir Verdict (`rc trust-audit cve-reintro`) |
| :---: | :--- | :--- | :--- |
| `M1` | `m01_mersenne31_accept_noncanonical_p.diff` | `BugInjection.Mutants.M1_Mersenne31NonCanonicalP.buggy_not_safe` | `PASS_BUG_CAUGHT` (`WITNESS_M1_MERSENNE31_NONCANONICAL_P`) |
| `M2` | `m02_monty31_drop_borrow_correction.diff` | `BugInjection.Mutants.M2_Monty31DropBorrow.buggy_not_safe` | `PASS_BUG_CAUGHT` (`WITNESS_M2_MONTY31_DROP_BORROW`) |
| `M3` | `m03_duplex_skip_output_clear_and_len_tag.diff` | `BugInjection.Mutants.M3_DuplexSkipClearAndTag.buggy_not_safe` | `PASS_BUG_CAUGHT` (`WITNESS_M3_DUPLEX_FROZEN_HEART`) |
| `M4` | `m04_fri_allow_zero_queries_or_short_openings.diff` | `BugInjection.Mutants.M4_FriZeroQueriesOrShortOpenings.buggy_not_safe` | `PASS_BUG_CAUGHT` (`WITNESS_M4_FRI_ZERO_QUERIES_OR_SHORT_OPENINGS`) |

All 4 runs execute inside disposable `TemporaryDirectory()` copies (`live_repo_unchanged = true`) using a shared out-of-repo Cargo target cache and per-case `cargo clean --offline --locked -p ...` to prevent stale artifact reuse.

---

## 5. Live Safe-Rust Parity (`144/144`) & Defensive Upstream Audit (`12/12`)

- **Differential Golden Parity:** `lake exe emit_golden_vectors --stdout` matches `artifacts/golden_vectors.json` byte-for-byte (LF-normalized). Executing `rust_harness/tests/golden_vectors_parity.rs` (`#![forbid(unsafe_code)]`) against unmodified upstream `Plonky3` achieves `144/144` matches (`36/36` per pillar: `mersenne31`, `monty31`, `duplex_challenger`, `fri_verifier`; `72` accept + `72` reject; `pearson_r = 1.0`; `zero_day_embargo_triggered = false`). Tampering both `lean_accept` and `expected_accept` on `V001` in `tests/test_diffo_golden_parity.py` triggers `FAIL_PARITY_MISMATCH` with live `rust=true`.
- **Live Upstream Surface Audit (`scripts/audit_live_plonky3.py`):** Verifies `12/12` comment-stripped source guards across `8` audited files (all `23` pinned files verified via LF-canonical SHA-256 in `artifacts/upstream_pin.json`), yielding `0` unpatched defects and `auto_embargo_latched = false`.

---

## 6. References

1. Plonky3 Contributors. *Plonky3: A toolkit for implementing polynomial IOPs (PIOPs)*, commit `0d803737b681774186cd283b1fd2d8e493655c82` (workspace `0.8.0`, `MIT OR Apache-2.0`). GitHub: `https://github.com/Plonky3/Plonky3`. Security Advisories: `https://github.com/Plonky3/Plonky3/security/advisories` (including `GHSA-vrmm-4mm5-38vm`, `GHSA-m23j-cj9m-ppg9`, `GHSA-f69f-5fx9-w9r9`, `GHSA-3g92-f9ch-qjcm`, `GHSA-vj64-rjf3-w3v7`).
2. Peter L. Montgomery (1985). *Modular Multiplication Without Trial Division*. Mathematics of Computation, 44(170):519–521.
3. Eli Ben-Sasson, Iddo Bentov, Yinon Horesh, and Michael Riabzev (2018). *Fast Reed-Solomon Interactive Oracle Proofs of Proximity*. In Proceedings of the 45th International Colloquium on Automata, Languages, and Programming (ICALP 2018), LIPIcs 107, pp. 14:1–14:17.
4. Ulrich Haböck (2022). *A summary on the FRI low degree test*. IACR Cryptology ePrint Archive, Report `2022/1216`, `https://eprint.iacr.org/2022/1216`.
5. Guido Bertoni, Joan Daemen, Michaël Peeters, and Gilles Van Assche (2007/2008). *Sponge functions* (ECRYPT Hash Workshop 2007) and *On the Indifferentiability of the Sponge Construction* (EUROCRYPT 2008, LNCS 4965, pp. 181–197).
6. Quang Dao, Jim Miller, Opal Wright, and Paul Grubbs (2023). *Weak Fiat-Shamir Attacks on Modern Proof Systems*. In IEEE Symposium on Security and Privacy (S&P 2023), IACR Cryptology ePrint Archive `2023/691`, `https://eprint.iacr.org/2023/691`.
7. Jordan D. Endres (2026). *ConstellationCore v3.0.0: Shared Pure-Init Lean 4 Verification Canon*. Zenodo, DOI `10.5281/zenodo.25448872`, `https://doi.org/10.5281/zenodo.25448872`.
