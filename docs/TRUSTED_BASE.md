# Trusted Computing Base & Anti-Goodhart Dual-TCB Audit (`Plonky3ArithCodeCert v1.0.0`)

## 1. Anti-Goodhart Dual-TCB Accounting (4-Strata Project-Owned vs. 5-Strata Full-Repo)

`Plonky3ArithCodeCert` enforces the strict `<= 5.00%` Tier-1 specification ceiling strictly over
the **4-strata project-owned denominator** (`anti_goodhart_vendor_excluded = true`), excluding
verbatim vendored `lean/Vendor/ConstellationCoreSingle.lean` (`22,500` stripped code LOC,
`1,186,139` bytes, SHA-256 `0913be806d54483676e3aad9579486d5737421653eecd404dbee34c8b7ff178e`)
from the denominator so vendoring shared libraries can never dilute a Tier-1 budget breach.
Both the normative Tier-1 file (`SecuritySpec.lean`) and its dynamic BFS transitive project-owned
import closure (`SecuritySpec.lean + Types.lean`) stay well below `5.00%`.

### Table 1: 4-Strata Project-Owned Disjoint Partition (`6,017` LOC = `100.00%`)

| Stratum | Scope | Files | Stripped Code LOC | Share of Project LOC |
| :---: | :--- | :---: | :---: | :---: |
| **Stratum 1** | Tier-1 Normative Security Spec (`lean/Plonky3ArithCodeCert/Spec/SecuritySpec.lean`) | 1 | **86** | **1.4293%** (`<= 5.00%`) |
| **Stratum 2** | Tier-2 Executable Models (`lean/Plonky3ArithCodeCert/Spec/{Types,Mersenne31Model,Monty31Model,DuplexChallengerModel,FriVerifierModel,VectorSchema}.lean`) | 6 | **779** | **12.9467%** |
| **Stratum 3** | Disjoint Lean Proofs, `BugInjection/` Disproofs & Palomar Drivers (`Proofs/*.lean`, `BugInjection/**/*.lean`, `Plonky3ArithCodeCert.lean`, `Challenge.lean`, `VerifyAxioms.lean`, `EmitGoldenVectors.lean`) | 22 | **1,947** | **32.3583%** |
| **Stratum 4** | Safe Host Code (`rust_harness/**/*.rs` with `#![forbid(unsafe_code)]` + `scripts/*.py` + `tests/*.py` with `0` forbidden AST calls) | 11 | **3,205** | **53.2657%** |
| **Total (4-Strata)** | **Project-Owned Disjoint Partition** (`86 + 779 + 1,947 + 3,205`) | **40** | **6,017** | **100.0000%** |

- **Transitive Tier-1 Import Closure (`SecuritySpec.lean` + `Types.lean`):** `86 + 59 = 145` LOC (**`2.4098% <= 5.00%`** of project-owned LOC).

### Table 2: 5-Strata Full-Repository Sum (`28,517` LOC = `100.00%`)

| Stratum | Scope | Files | Stripped Code LOC | Share of Full-Repo LOC |
| :---: | :--- | :---: | :---: | :---: |
| **Strata 1–4** | Project-Owned Code (`Plonky3ArithCodeCert` + `BugInjection` + `rust_harness` + `scripts` + `tests`) | 40 | 6,017 | 21.0997% |
| **Stratum 5** | Verbatim Vendored `ConstellationCore v3.0.0` (`lean/Vendor/ConstellationCoreSingle.lean`, excluded from Tier-1 denominator) | 1 | 22,500 | 78.9003% |
| **Total (5-Strata)** | **Full-Repository Audited Code** | **41** | **28,517** | **100.0000%** |

- **Full-Repo Tier-1 Ratio (informational only, never used for gating):** `86 / 28,517 = 0.3016%`.

### Table 3: Per-File Tier-1 & Tier-2 Breakdown (`artifacts/trust_boundary_report.json`)

| File | Stratum | Stripped Code LOC |
| :--- | :---: | :---: |
| `lean/Plonky3ArithCodeCert/Spec/SecuritySpec.lean` | Stratum 1 (Tier-1) | 86 |
| `lean/Plonky3ArithCodeCert/Spec/Types.lean` | Stratum 2 (Transitive Tier-1) | 59 |
| `lean/Plonky3ArithCodeCert/Spec/Mersenne31Model.lean` | Stratum 2 | 30 |
| `lean/Plonky3ArithCodeCert/Spec/Monty31Model.lean` | Stratum 2 | 46 |
| `lean/Plonky3ArithCodeCert/Spec/DuplexChallengerModel.lean` | Stratum 2 | 153 |
| `lean/Plonky3ArithCodeCert/Spec/FriVerifierModel.lean` | Stratum 2 | 117 |
| `lean/Plonky3ArithCodeCert/Spec/VectorSchema.lean` | Stratum 2 | 374 |

## 2. Exact Reconciliation with `rc trust-audit boundary` & Standalone Commands

Both `scripts/trust_audit.py boundary` and `rc trust-audit boundary . --exclude-dir third_party --exclude-dir neg --pretty` scan the exact same **41 code files** (`30` positive `.lean` + `3` `.rs` + `8` `.py`) and agree to the exact line (`delta = 0` LOC):

| Metric | `scripts/trust_audit.py` | `rc trust-audit boundary` | Delta |
| :--- | :---: | :---: | :---: |
| Files Scanned | 41 | 41 | 0 |
| Lean Files Scanned (ex-`neg/`) | 30 | 30 | 0 |
| Total Code LOC (5-Strata) | 28,517 | 28,517 | 0 |
| Machine-Verified Lean LOC | 25,312 (`86 + 779 + 1,947 + 22,500`) | 25,312 | 0 |
| Safe Host Code LOC (Rust + Python) | 3,205 | 3,205 | 0 |
| Trust-Boundary / Hole Items (`sorry`, `unsafe`, forbidden AST) | 0 | 0 | 0 |

External verifiers without the `rc` CLI can reproduce every trust-boundary and isolated `TemporaryDirectory()` bug-reintroduction gate directly with the self-contained repository scripts:

```bash
python scripts/trust_audit.py self-test
python scripts/trust_audit.py boundary --write artifacts/trust_boundary_report.json
python scripts/run_cve_reintro.py --self-test
python scripts/run_cve_reintro.py --spec artifacts/cve_reintro_spec.json
```

## 3. Palomar 5-Kernel Replay & Kernel #6 (`#trusted_closure`)

- **5 Independent Lean 4.37.0 Kernels:** Every theorem listed in `comparator.json` (`41` flagship theorems mirrored as anonymous `example`s with exact 1:1 `#guard_msgs` axiom pins in `lean/Challenge.lean`) is exported and replayed across `con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, and `nanoda_bin` (`KERNEL_PARANOID`).
- **Palomar Kernel #6 (`PASS_TRUSTED_CLOSURE`):** 100% of definitions referenced in theorem statements reside inside `Plonky3ArithCodeCert/Spec/*.lean` (and `BugInjection/` defs stay strictly inside `BugInjection/`), with **0** definitions inside `Plonky3ArithCodeCert/Proofs/*.lean` and **0** `BugInjection.*` imports inside `Proofs/*.lean`.
- **Axiom Ceiling:** All `58` audited project public theorems (`34 []`, `24 [propext]`) and all `41` `Challenge.lean` pins (`23 []`, `18 [propext]`) satisfy `<= {propext}` with **0** `Classical.choice`, **0** `Quot.sound`, **0** `sorryAx`, and **0** `native_decide`.
- **Anti-Goodhart Scanner Self-Test (`25/25`):** `scripts/trust_audit.py self-test` execution-falsifies Lean interpolation (`s!"`, `m!"`, `f!"`, nested `"--"`, raw strings, primed identifiers, `;axiom`), Rust multiline `unsafe`, char/string-spoofed `#![forbid(unsafe_code)]`, Python AST alias/walrus/`getattr`/`importlib`/`**kw` evasions, vendor-denominator gaming (`anti_goodhart_vendor_excluded`), transitive Tier-1 closure breaches, `rc == 0` silent-pass mirages, and compile-error witness spoofing.

## 4. Modeling Boundaries & Explicit Assumptions

1. **Upstream Crate Scope & Direct Public API Linkage:** `rust_harness/` links directly against unmodified read-only `third_party/plonky3/{mersenne-31,monty-31,baby-bear,koala-bear,challenger,fri,field,commit,dft,matrix,merkle-tree,symmetric}` (`100%` `direct_public_crate_api`, `0` `build.rs` source extractions, `0` inline re-implementations of Plonky3 arithmetic or verifier logic). Zero-`unsafe` claims apply strictly to `rust_harness/` (`#![forbid(unsafe_code)]` on every `.rs` file); upstream `Plonky3` itself uses localized `unsafe` inside SIMD/transpose intrinsics (e.g., `flatten_to_base`, AVX2/AVX-512/NEON packings), which are outside the `#![forbid(unsafe_code)]` harness boundary.
2. **Scalar / Portable Path vs. Architecture-Specific SIMD:** Lean Tier-2 arithmetic models (`Mersenne31Model.lean`, `Monty31Model.lean`) verify the canonical scalar `Deserialize`, `as_canonical_u32`, `monty_reduce`, `to_monty`, and `from_monty` semantics executed by portable Rust (`rustc 1.100.1` without architecture-specific `-Ctarget-cpu=native` AVX-512 overrides). Platform-specific SIMD vector packings (`PackedMersenne31AVX512`, `PackedMontyField31NEON`) are not formally modeled in Lean.
3. **Cryptographic Permutation & Fiat-Shamir Random-Oracle Idealization:** Pillar 3 (`DuplexChallenger`) formally proves structural sponge hygiene (`observe()` clears `output_buffer`, non-empty absorb zero-fills `[num_absorbed..RATE)` and adds `num_absorbed` into `sponge_state[RATE]`, separating `[a]` vs `[a, 0]` for all `a`). Cryptographic pseudorandomness/indifferentiability of concrete permutations such as `Poseidon2` is an external cryptographic assumption, not proved in Pure-`Init` Lean; parity tests exercise both Plonky3's bijective `ReversePermutation` (for exact deterministic sponge-state parity) and live `Poseidon2BabyBear<16>` inside the `TwoAdicFriPcs` prover/verifier.
4. **Abstract Operational Transition Systems (`duplexObsSys` & `friObsSys`) vs. Concrete Models:** `duplexObsSys` (over `DuplexObsCore`) and `friObsSys` (over `FriFoldCore`) are abstract `ConstellationCore.Protocol.TransSys` operational state machines proving reachability safety and epoch monotonicity (`duplexObsSys_all_reachable_safe`, `duplexObsSys_blocks_mono`, `friObsSys_all_reachable_safe`, `friObsSys_rounds_mono`); no refinement relation is claimed between these abstract transition systems and the concrete sponge-array (`DuplexState`) or recursive folding (`foldSchedule`) models. Instead, concrete Frozen-Heart invariants (`duplexObserve_clears_outputBuf`, `duplexAbsorb_separates_zero_extension`), tightened `DuplexFiatShamirBindingSpec` (`evalDuplexTransition_safe`), and universal folding bounds (`foldSchedule_mem_range`) are proved directly over the concrete models and composed directly in `Plonky3EndToEndSafe` / `plonky3_end_to_end_crown`.
5. **FRI Proximity & Soundness Parameters vs. Shape/Schedule Guards:** Pillar 4 certifies `fold_schedule` arity bounds (`1 ≤ a ∧ a ≤ maxLogArity` for arbitrary strictly descending input log-heights), monotone round-height descent (`friObsSys`), and all Phase 1 / Phase 2 verifier shape, parameter, count, and degree guards (`ZeroQueries`, `ZeroBlowup`, `ZeroFoldingArity`, `NoCommittedMatrices`, `GlobalMaxHeightTooLarge`, `CommitPhaseOpeningsCountMismatch`, `CommitRoundCountMismatch`, `CommitPowWitnessCountMismatch`, `FinalPolyLengthMismatch`, sibling width, and canonical zero-PoW witnesses). Reed-Solomon proximity gap theorems (list-decoding radius / ethSTARK conjecture) are outside scope.
6. **Defensive-Only Upstream Disclosure:** All `4/4` `BugInjection` patches (`patches/m01..m04_*.diff`) inject synthetic regressions strictly inside disposable `TemporaryDirectory()` copies (`live_repo_unchanged == true`). Live upstream `Plonky3/Plonky3@0d803737b681774186cd283b1fd2d8e493655c82` passes `144/144` differential parity and `12/12` live surface checks with `0` unpatched defects discovered (`auto_embargo_latched = false`).
