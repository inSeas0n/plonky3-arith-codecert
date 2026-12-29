#!/usr/bin/env python3
"""Isolated TempDir mutant reintroduction runner & shared classifier for Plonky3ArithCodeCert."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

HARNESS_DIR = "rust_harness"
HARNESS_PKG = "plonky3_arith_codecert_harness"
UPSTREAM_PKGS = (
    "p3-mersenne-31",
    "p3-monty-31",
    "p3-baby-bear",
    "p3-koala-bear",
    "p3-challenger",
    "p3-fri",
)
DEFAULT_TARGET_SUBDIR = "plonky3_arith_codecert_reintro_target"
DEFAULT_COPY_IGNORE = frozenset(
    {
        ".git",
        ".lake",
        ".pytest_cache",
        ".ruff_cache",
        ".venv",
        "__pycache__",
        "target",
        "audits",
    }
)

COMPILE_ERROR_MARKERS = (
    "COMPILE_ERROR_NOT_WITNESS",
    "could not compile",
    "error[E",
    "aborting due to",
    "failed to compile",
)


def lf_sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def classify_reintro_result(
    rc: int, combined: str, expected_token: str
) -> tuple[str, bool, str]:
    """Classify a bug-reintroduction verifier run without conflating compile errors or rc=0 mirages."""
    if rc == 0:
        return (
            "FAIL_SILENT_PASS_MIRAGE",
            False,
            "verifier exited rc=0 on injected bug (silent pass mirage)",
        )

    has_runtime_fail = "test result: FAILED" in combined
    has_compile_err = any(marker in combined for marker in COMPILE_ERROR_MARKERS)
    if has_compile_err and not has_runtime_fail:
        return (
            "FAIL_COMPILE_ERROR_NOT_WITNESS",
            False,
            "cargo build failed before executing runtime witness test",
        )

    if not has_runtime_fail or expected_token not in combined:
        return (
            "FAIL_MISSING_WITNESS_TOKEN",
            False,
            f"verifier exited rc={rc} without runtime failure + expected token {expected_token!r}",
        )

    return (
        "PASS_BUG_CAUGHT",
        True,
        f"runtime witness caught injected bug (rc={rc}) with token {expected_token}",
    )


def _shared_cargo_target_dir() -> Path:
    override = os.environ.get("PLONKY3_ARITH_CODECERT_SHARED_TARGET_DIR", "").strip()
    target = Path(override) if override else Path(tempfile.gettempdir()) / DEFAULT_TARGET_SUBDIR
    target.mkdir(parents=True, exist_ok=True)
    return target


def _cargo_env(case_id: str, repo_dir: Path) -> dict[str, str]:
    env = os.environ.copy()
    env["CARGO_TARGET_DIR"] = str(_shared_cargo_target_dir())
    env["CARGO_BUILD_JOBS"] = "4"
    env["CARGO_NET_OFFLINE"] = "true"
    env["RUSTC_WRAPPER"] = ""
    env["CARGO_BUILD_RUSTC_WRAPPER"] = ""
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["ELAN_NO_UPDATE"] = "1"
    env["PYTHONUTF8"] = "1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["PLONKY3_ARITH_CODECERT_REBUILD_NONCE"] = f"{case_id}:{repo_dir.resolve()}:{time.time_ns()}"
    return env


def _run_cargo_witness(
    repo_dir: Path,
    case_id: str,
    test_name: str | None,
    timeout_sec: int = 240,
) -> tuple[int, str]:
    manifest = repo_dir / HARNESS_DIR / "Cargo.toml"
    env = _cargo_env(case_id, repo_dir)

    clean_cmd = [
        "cargo",
        "clean",
        "--offline",
        "--locked",
        "--manifest-path",
        str(manifest),
        "-p",
        HARNESS_PKG,
    ]
    for pkg in UPSTREAM_PKGS:
        clean_cmd.extend(["-p", pkg])

    clean_proc = subprocess.run(
        clean_cmd,
        cwd=str(repo_dir),
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout_sec,
        check=False,
    )
    if clean_proc.returncode != 0:
        combined_clean = f"{clean_proc.stdout}\n{clean_proc.stderr}"
        return clean_proc.returncode, f"COMPILE_ERROR_NOT_WITNESS\ncargo clean failed:\n{combined_clean}"

    test_cmd = [
        "cargo",
        "test",
        "--offline",
        "--locked",
        "--manifest-path",
        str(manifest),
        "--test",
        "bug_injection_witnesses",
    ]
    if test_name:
        test_cmd.append(test_name)
    test_cmd.extend(["--", "--test-threads=1", "--nocapture"])
    if test_name:
        test_cmd.append("--exact")

    proc = subprocess.run(
        test_cmd,
        cwd=str(repo_dir),
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout_sec,
        check=False,
    )
    return proc.returncode, f"{proc.stdout}\n{proc.stderr}"


def _snapshot_mtimes(root: Path) -> dict[str, tuple[int, int]]:
    snap: dict[str, tuple[int, int]] = {}
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = [d for d in dirnames if d not in DEFAULT_COPY_IGNORE]
        for fname in filenames:
            fp = Path(dirpath) / fname
            rel = fp.relative_to(root).as_posix()
            st = fp.stat()
            snap[rel] = (st.st_size, st.st_mtime_ns)
    return snap


def _verify_single_case(
    repo_dir: Path, case_id: str, expected_token: str, test_name: str, timeout_sec: int
) -> int:
    rc, combined = _run_cargo_witness(repo_dir, case_id, test_name, timeout_sec=timeout_sec)
    verdict, passed, detail = classify_reintro_result(rc, combined, expected_token)
    if verdict == "FAIL_COMPILE_ERROR_NOT_WITNESS":
        sanitized = combined.replace(expected_token, "<REDACTED_ON_COMPILE_ERROR>")
        sys.stdout.write(sanitized)
        sys.stderr.write(f"\nCOMPILE_ERROR_NOT_WITNESS ({case_id}): {detail}\n")
        return 2
    sys.stdout.write(combined)
    if passed:
        return 1
    if verdict == "FAIL_SILENT_PASS_MIRAGE":
        return 0
    sys.stderr.write(f"\n{verdict} ({case_id}): {detail}\n")
    return 3


def run_standalone(repo_root: Path, spec_path: Path, timeout_sec: int) -> dict[str, Any]:
    spec = json.loads(spec_path.read_text(encoding="utf-8"))
    cases = spec["cases"]
    extra_ignore = DEFAULT_COPY_IGNORE | frozenset(spec.get("copy_ignore") or [])

    def _ignore(_src: str, names: list[str]) -> set[str]:
        return {n for n in names if n in extra_ignore}

    before_fp = _snapshot_mtimes(repo_root)
    results: list[dict[str, Any]] = []

    with tempfile.TemporaryDirectory(prefix="plonky3_arith_reintro_") as td:
        td_root = Path(td)

        # 1. Clean baseline in isolated TempDir.
        baseline_repo = td_root / "baseline" / repo_root.name
        shutil.copytree(repo_root, baseline_repo, ignore=_ignore)
        base_rc, base_out = _run_cargo_witness(
            baseline_repo, "CLEAN_BASELINE", None, timeout_sec=timeout_sec
        )
        baseline_passed = base_rc == 0 and "test result: ok." in base_out

        # 2. Mutated cases in isolated TempDirs.
        for idx, case in enumerate(cases):
            cid = str(case["case_id"])
            patch_rel = str(case["patch"])
            patch_cwd_rel = str(case.get("patch_cwd") or spec.get("patch_cwd") or ".")
            expected_sha = str(case["patch_sha256"]).lower()
            expected_token = str(
                case.get("expected_witness_token") or case["expected_tokens"][0]
            )
            test_name = str(case["test_name"])

            tmp_repo = td_root / f"case_{idx}_{cid}" / repo_root.name
            shutil.copytree(repo_root, tmp_repo, ignore=_ignore)
            patch_file = tmp_repo / patch_rel
            actual_sha = lf_sha256(patch_file)
            if actual_sha != expected_sha:
                results.append(
                    {
                        "case_id": cid,
                        "category": case.get("category", "Mutants"),
                        "verdict": "FAIL_PATCH_HASH_MISMATCH",
                        "passed": False,
                        "expected_witness_token": expected_token,
                        "detail": f"patch sha256 mismatch: got {actual_sha}, expected {expected_sha}",
                    }
                )
                continue

            apply_cwd = tmp_repo / patch_cwd_rel
            ap = subprocess.run(
                ["git", "apply", str(patch_file.resolve())],
                cwd=str(apply_cwd),
                capture_output=True,
                text=True,
                check=False,
            )
            if ap.returncode != 0:
                results.append(
                    {
                        "case_id": cid,
                        "category": case.get("category", "Mutants"),
                        "verdict": "FAIL_PATCH_APPLY",
                        "passed": False,
                        "expected_witness_token": expected_token,
                        "detail": f"git apply failed: {ap.stderr.strip()}",
                    }
                )
                continue

            rc, combined = _run_cargo_witness(
                tmp_repo, cid, test_name, timeout_sec=timeout_sec
            )
            verdict, passed, detail = classify_reintro_result(rc, combined, expected_token)
            results.append(
                {
                    "case_id": cid,
                    "category": case.get("category", "Mutants"),
                    "verdict": verdict,
                    "passed": passed,
                    "exit_code": rc,
                    "expected_witness_token": expected_token,
                    "detail": detail,
                }
            )

    after_fp = _snapshot_mtimes(repo_root)
    live_repo_unchanged = before_fp == after_fp
    caught = sum(1 for r in results if r["passed"])
    all_passed = baseline_passed and caught == len(cases) and live_repo_unchanged
    return {
        "schema_version": "1.0.0",
        "repo_root": repo_root.name,
        "clean_baseline_passed": baseline_passed,
        "cases_total": len(cases),
        "cases_caught": caught,
        "live_repo_unchanged": live_repo_unchanged,
        "passed": all_passed,
        "cases": results,
    }


def run_self_test() -> dict[str, Any]:
    tok = "WITNESS_M1_MERSENNE31_NONCANONICAL_P"
    checks: list[dict[str, Any]] = []

    v1, p1, _ = classify_reintro_result(0, f"test result: ok. {tok}", tok)
    checks.append(
        {
            "name": "reject_silent_pass_mirage_rc0",
            "ok": (v1 == "FAIL_SILENT_PASS_MIRAGE" and not p1),
            "verdict": v1,
        }
    )

    v2, p2, _ = classify_reintro_result(
        101, f"error[E0425]: cannot find value {tok}\nerror: could not compile `p3-mersenne-31`", tok
    )
    checks.append(
        {
            "name": "reject_compile_error_spoofing_witness",
            "ok": (v2 == "FAIL_COMPILE_ERROR_NOT_WITNESS" and not p2),
            "verdict": v2,
        }
    )

    v3, p3, _ = classify_reintro_result(
        101, "test result: FAILED. 0 passed; 1 failed\nWITNESS_WRONG_TOKEN", tok
    )
    checks.append(
        {
            "name": "reject_missing_witness_token",
            "ok": (v3 == "FAIL_MISSING_WITNESS_TOKEN" and not p3),
            "verdict": v3,
        }
    )

    v4, p4, _ = classify_reintro_result(
        101, f"thread panicked at '{tok}: accepted non-canonical P'\ntest result: FAILED. 0 passed; 1 failed", tok
    )
    checks.append(
        {
            "name": "accept_genuine_runtime_witness",
            "ok": (v4 == "PASS_BUG_CAUGHT" and p4),
            "verdict": v4,
        }
    )

    all_ok = all(c["ok"] for c in checks)
    return {"self_test_passed": all_ok, "checks": checks}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Plonky3ArithCodeCert isolated CVE-reintro runner.")
    parser.add_argument("--verify-case", default="", help="Run single isolated TempDir case.")
    parser.add_argument("--expected-token", default="", help="Expected WITNESS_* token.")
    parser.add_argument("--test-name", default="", help="Specific Rust integration test name.")
    parser.add_argument(
        "--spec", default="artifacts/cve_reintro_spec.json", help="Path to CVE-reintro spec JSON."
    )
    parser.add_argument("--timeout", type=int, default=360, help="Per-case timeout seconds.")
    parser.add_argument("--self-test", action="store_true", help="Run hard-negative classifier tests.")
    parser.add_argument("--write", default="", help="Optional output path for standalone JSON report.")
    ns = parser.parse_args(argv)

    repo_root = Path(__file__).resolve().parent.parent

    if ns.self_test:
        res = run_self_test()
        print(json.dumps(res, indent=2))
        return 0 if res["self_test_passed"] else 1

    if ns.verify_case:
        if not ns.expected_token or not ns.test_name:
            raise SystemExit("--verify-case requires --expected-token and --test-name")
        return _verify_single_case(
            repo_root, ns.verify_case, ns.expected_token, ns.test_name, timeout_sec=ns.timeout
        )

    spec_path = (repo_root / ns.spec).resolve()
    report = run_standalone(repo_root, spec_path, timeout_sec=ns.timeout)
    out_json = json.dumps(report, indent=2) + "\n"
    if ns.write:
        Path(ns.write).write_text(out_json, encoding="utf-8", newline="\n")
    else:
        sys.stdout.write(out_json)
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
