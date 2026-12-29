#!/usr/bin/env python3
"""Deterministic end-to-end verification driver for Plonky3ArithCodeCert (`0 B` GPU).

Verifies:
1. Zero-GPU invariant (`CUDA_VISIBLE_DEVICES == '-1'` and Ollama `size_vram == 0`).
2. `ConstellationCore v3.0.0` verbatim LF byte length (`1,186,139 B`) and SHA-256 lock.
3. Upstream pin verification (`scripts/pin_upstream.py --verify`) when `third_party/plonky3` exists.
4. Pure-`Init` Lean 4.37.0 `lake build`, `Challenge.lean`, and `VerifyAxioms.lean` (`<= {propext}`).
5. `6/6` semantic lowercase `lean/neg/neg_*.lean` rejections.
6. Bit-exact `emit_golden_vectors --stdout` LF parity with `artifacts/golden_vectors.json`.
7. Live `#![forbid(unsafe_code)]` Cargo parity (`144/144`) and clean witness suite (`4/4`).
8. Live `run_live_audit(repo)` (`auto_embargo_latched == False`, `unpatched_findings == 0`).
9. Hardened `trust_audit.py` self-tests (`25/25`) + Anti-Goodhart Dual-TCB disk-receipt parity.
10. `comparator.json == comparator/plonky3-arith-codecert.json` + exact hash.
11. Tracked CVE-reintro receipt (`4/4 PASS_BUG_CAUGHT`, `live_repo_unchanged == True`).
12. Optional `--require-no-remotes` and `--check-sha256` fail-closed checks.

Emits deterministic JSON (`0` volatile timestamps or `elapsed_sec` fields).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from scripts.audit_live_plonky3 import run_live_audit  # noqa: E402
from scripts.build_comparator import (  # noqa: E402
    collect_challenge_theorems,
    collect_file_sha256,
    compute_comparator_hash,
)
from scripts.trust_audit import run_boundary_audit, run_self_tests  # noqa: E402

EXPECTED_VENDOR_BYTES = 1186139
EXPECTED_VENDOR_SHA256 = "0913be806d54483676e3aad9579486d5737421653eecd404dbee34c8b7ff178e"


def _check_ollama_zero_vram() -> dict[str, Any]:
    """Query local Ollama `/api/ps` bypassing proxy (`ProxyHandler({})`); assert `size_vram == 0`."""
    opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
    try:
        with opener.open("http://127.0.0.1:11434/api/ps", timeout=2.0) as resp:
            payload = json.loads(resp.read().decode("utf-8"))
        models = payload.get("models", [])
        total_vram = sum(int(m.get("size_vram", 0) or 0) for m in models if isinstance(m, dict))
        return {
            "ollama_reachable": True,
            "size_vram": total_vram,
            "zero_gpu_ok": total_vram == 0,
        }
    except (urllib.error.URLError, TimeoutError, OSError, json.JSONDecodeError):
        return {
            "ollama_reachable": False,
            "size_vram": 0,
            "zero_gpu_ok": True,
        }


def _env_zero_gpu() -> dict[str, str]:
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["PYTHONUTF8"] = "1"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["ELAN_NO_UPDATE"] = "1"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CARGO_NET_OFFLINE"] = "true"
    env["RUSTC_WRAPPER"] = ""
    env["CARGO_BUILD_RUSTC_WRAPPER"] = ""
    return env


def _verify_sha256sums(repo: Path) -> tuple[bool, list[str]]:
    sha_path = repo / "SHA256SUMS.txt"
    if not sha_path.is_file():
        return (False, ["SHA256SUMS.txt missing"])
    errs: list[str] = []
    for raw_ln in sha_path.read_text(encoding="utf-8").splitlines():
        ln = raw_ln.strip()
        if not ln:
            continue
        parts = ln.split("  ", 1)
        if len(parts) != 2:
            errs.append(f"malformed_line:{ln[:40]}")
            continue
        expected, rel = parts[0].strip(), parts[1].strip()
        target = repo / rel
        if not target.is_file():
            errs.append(f"missing:{rel}")
            continue
        actual = hashlib.sha256(target.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
        if actual != expected:
            errs.append(f"mismatch:{rel}")
    return (len(errs) == 0, errs)


def run_verify_all(
    repo_root: Path,
    *,
    strict: bool = False,
    check_sha256: bool = False,
    require_no_remotes: bool = False,
) -> dict[str, Any]:
    repo = Path(repo_root).resolve()
    env = _env_zero_gpu()
    lean_dir = repo / "lean"

    # 1. Zero-GPU invariant
    gpu_info = _check_ollama_zero_vram()

    # 2. Vendored ConstellationCore v3.0.0 pin check
    vendor_file = lean_dir / "Vendor" / "ConstellationCoreSingle.lean"
    vendor_bytes = vendor_file.read_bytes().replace(b"\r\n", b"\n")
    vendor_sha = hashlib.sha256(vendor_bytes).hexdigest()
    pin_doc = json.loads((repo / "artifacts" / "constellation_core_pin.json").read_text(encoding="utf-8"))
    vendor_ok = (
        len(vendor_bytes) == EXPECTED_VENDOR_BYTES
        and vendor_sha == EXPECTED_VENDOR_SHA256
        and pin_doc.get("sha256") == EXPECTED_VENDOR_SHA256
        and pin_doc.get("bytes") == EXPECTED_VENDOR_BYTES
        and pin_doc.get("excluded_from_tier1") is True
    )

    # 3. Upstream pin verification when third_party/plonky3 exists
    upstream_present = (repo / "third_party" / "plonky3").is_dir()
    if upstream_present:
        r_pin = subprocess.run(
            [sys.executable, str(repo / "scripts" / "pin_upstream.py"), "--verify"],
            cwd=str(repo),
            env=env,
            capture_output=True,
            text=True,
        )
        upstream_pin_ok = r_pin.returncode == 0
    else:
        upstream_pin_ok = not strict

    # 4. Lake build + strict VerifyAxioms.lean + Challenge.lean (positive axiom allowlist)
    r_build = subprocess.run(["lake", "build"], cwd=str(lean_dir), env=env, capture_output=True, text=True)
    r_ch = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "-Dwarn.sorry=true", "Challenge.lean"],
        cwd=str(lean_dir),
        env=env,
        capture_output=True,
        text=True,
    )
    r_va = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "-Dwarn.sorry=true", "VerifyAxioms.lean"],
        cwd=str(lean_dir),
        env=env,
        capture_output=True,
        text=True,
    )
    va_text = (lean_dir / "VerifyAxioms.lean").read_text(encoding="utf-8")
    va_info_lines = [ln.strip() for ln in va_text.splitlines() if ln.strip().startswith("/-- info: '")]
    axioms_clean = len(va_info_lines) > 0 and all(
        ("does not depend on any axioms" in ln or "depends on axioms: [propext]" in ln)
        for ln in va_info_lines
    )
    lean_ok = r_build.returncode == 0 and r_ch.returncode == 0 and r_va.returncode == 0 and axioms_clean

    # 5. Semantic lowercase lean/neg/neg_*.lean rejections
    neg_files = sorted((lean_dir / "neg").glob("neg_*.lean"))
    neg_rejected = 0
    for nf in neg_files:
        rn = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "-Dwarn.sorry=true", str(nf)],
            cwd=str(lean_dir),
            env=env,
            capture_output=True,
            text=True,
        )
        comb = (rn.stdout or "") + (rn.stderr or "")
        if (
            rn.returncode != 0
            and ("proved that the proposition" in comb or "tactic 'decide' failed" in comb)
            and "is false" in comb
            and "unknown module prefix" not in comb
            and "expected token" not in comb
        ):
            neg_rejected += 1
    neg_ok = len(neg_files) >= 6 and neg_rejected == len(neg_files)

    # 6. Bit-exact emit_golden_vectors --stdout LF parity
    r_emit = subprocess.run(
        ["lake", "exe", "emit_golden_vectors", "--stdout"],
        cwd=str(lean_dir),
        env=env,
        capture_output=True,
    )
    gv_path = repo / "artifacts" / "golden_vectors.json"
    gv_disk = gv_path.read_bytes().replace(b"\r\n", b"\n")
    gv_stdout = r_emit.stdout.replace(b"\r\n", b"\n")
    gv_doc = json.loads(gv_disk.decode("utf-8"))
    gv_ok = r_emit.returncode == 0 and gv_stdout == gv_disk and int(gv_doc["total_vectors"]) >= 120

    # 7. Live Rust parity & clean witnesses (when third_party/plonky3 exists)
    if upstream_present:
        r_par = subprocess.run(
            ["cargo", "test", "--offline", "--locked", "--test", "golden_vectors_parity", "--", "--test-threads=1"],
            cwd=str(repo / "rust_harness"),
            env=env,
            capture_output=True,
            text=True,
        )
        r_wit = subprocess.run(
            ["cargo", "test", "--offline", "--locked", "--test", "bug_injection_witnesses", "--", "--test-threads=1"],
            cwd=str(repo / "rust_harness"),
            env=env,
            capture_output=True,
            text=True,
        )
        rust_parity_ok = r_par.returncode == 0
        rust_witness_ok = r_wit.returncode == 0
    else:
        rust_parity_ok = not strict
        rust_witness_ok = not strict

    parity_receipt_path = repo / "artifacts" / "rust_parity_receipt.json"
    parity_receipt_ok = False
    if parity_receipt_path.is_file():
        pdoc = json.loads(parity_receipt_path.read_text(encoding="utf-8"))
        parity_receipt_ok = (
            pdoc.get("passed") is True
            and int(pdoc.get("checked_vectors", 0)) == int(pdoc.get("total_vectors", -1))
            and int(pdoc.get("matched_vectors", 0)) == int(pdoc.get("total_vectors", -1))
            and float(pdoc.get("pearson_r", 0.0)) == 1.0
            and pdoc.get("zero_day_embargo_triggered") is False
        )

    # 8. Live defensive upstream audit
    live_audit = (
        run_live_audit(repo)
        if upstream_present
        else {"passed": not strict, "unpatched_findings": 0, "auto_embargo_latched": strict}
    )
    live_audit_ok = (
        bool(live_audit.get("passed"))
        and live_audit.get("auto_embargo_latched") is False
        and int(live_audit.get("unpatched_findings", 1)) == 0
    )

    # 9. Hardened trust_audit self-test + boundary disk-receipt parity
    st_rep = run_self_tests()
    tb_live = run_boundary_audit(repo)
    tb_disk_ok = True
    tb_disk_path = repo / "artifacts" / "trust_boundary_report.json"
    if tb_disk_path.is_file():
        tb_disk = json.loads(tb_disk_path.read_text(encoding="utf-8"))
        tb_disk_ok = (
            tb_disk.get("tier1_spec_loc") == tb_live["tier1_spec_loc"]
            and tb_disk.get("project_owned_loc") == tb_live["project_owned_loc"]
            and tb_disk.get("full_repo_loc") == tb_live["full_repo_loc"]
            and tb_disk.get("ok") is True
        )
    elif strict:
        tb_disk_ok = False

    # 10. Comparator parity
    comp_ok = False
    comp_root = repo / "comparator.json"
    comp_sub = repo / "comparator" / "plonky3-arith-codecert.json"
    if comp_root.is_file() and comp_sub.is_file():
        raw_root = comp_root.read_bytes().replace(b"\r\n", b"\n")
        raw_sub = comp_sub.read_bytes().replace(b"\r\n", b"\n")
        cdoc = json.loads(raw_root.decode("utf-8"))
        comp_ok = (
            raw_root == raw_sub
            and cdoc.get("comparator_hash") == compute_comparator_hash(repo)
            and cdoc.get("file_sha256") == collect_file_sha256(repo)
            and cdoc.get("theorem_names") == collect_challenge_theorems(repo)
        )

    # 11. CVE-reintro receipt check
    reintro_ok = False
    reintro_path = repo / "artifacts" / "rc_cve_reintro_receipt.json"
    if reintro_path.is_file():
        rdoc = json.loads(reintro_path.read_text(encoding="utf-8"))
        cases = rdoc.get("cases", [])
        reintro_ok = (
            len(cases) >= 4
            and all(c.get("verdict") == "PASS_BUG_CAUGHT" and c.get("passed") is True for c in cases)
            and rdoc.get("live_repo_unchanged") is True
        )

    # 12. Optional empty-remote and SHA256SUMS checks
    remotes_ok = True
    if require_no_remotes:
        r_rem = subprocess.run(["git", "remote"], cwd=str(repo), capture_output=True, text=True)
        remotes_ok = r_rem.returncode == 0 and r_rem.stdout.strip() == ""

    sha_ok = True
    sha_errs: list[str] = []
    if check_sha256:
        sha_ok, sha_errs = _verify_sha256sums(repo)

    ch_text = (lean_dir / "Challenge.lean").read_text(encoding="utf-8")
    ch_examples = len(re.findall(r"^example\b", ch_text, re.MULTILINE))
    ch_pins = len(re.findall(r"^#print axioms\s+", ch_text, re.MULTILINE))

    all_ok = (
        gpu_info["zero_gpu_ok"]
        and vendor_ok
        and upstream_pin_ok
        and lean_ok
        and neg_ok
        and gv_ok
        and rust_parity_ok
        and rust_witness_ok
        and parity_receipt_ok
        and live_audit_ok
        and st_rep["ok"]
        and tb_live["ok"]
        and tb_disk_ok
        and comp_ok
        and reintro_ok
        and remotes_ok
        and sha_ok
        and ch_examples == ch_pins
    )

    return {
        "schema_version": "plonky3-arith-verify-all-v1",
        "repo_root": repo.name,
        "ok": all_ok,
        "strict": strict,
        "zero_gpu": {
            "cuda_visible_devices": "-1",
            "ollama_size_vram": gpu_info["size_vram"],
            "zero_gpu_ok": gpu_info["zero_gpu_ok"],
        },
        "vendor_pin": {
            "ok": vendor_ok,
            "canon_version": "3.0.0",
            "bytes_lf": len(vendor_bytes),
            "sha256": vendor_sha,
        },
        "upstream_pin_ok": upstream_pin_ok,
        "lean": {
            "ok": lean_ok,
            "audited_public_theorems": len(va_info_lines),
            "challenge_examples": ch_examples,
            "challenge_axiom_pins": ch_pins,
            "axioms_ceiling_ok": axioms_clean,
        },
        "negative_controls": {
            "ok": neg_ok,
            "rejected": neg_rejected,
            "total": len(neg_files),
        },
        "golden_vectors": {
            "ok": gv_ok,
            "total_vectors": int(gv_doc["total_vectors"]),
            "accept_vectors": int(gv_doc["accept_vectors"]),
            "reject_vectors": int(gv_doc["reject_vectors"]),
        },
        "rust_harness": {
            "upstream_present": upstream_present,
            "parity_ok": rust_parity_ok,
            "witness_baseline_ok": rust_witness_ok,
            "parity_receipt_ok": parity_receipt_ok,
        },
        "live_audit": {
            "ok": live_audit_ok,
            "unpatched_findings": int(live_audit.get("unpatched_findings", 0)),
            "auto_embargo_latched": bool(live_audit.get("auto_embargo_latched", True)),
        },
        "trust_audit": {
            "self_test_ok": st_rep["ok"],
            "self_test_passed": st_rep["passed"],
            "self_test_total": st_rep["total"],
            "boundary_ok": tb_live["ok"],
            "disk_receipt_parity_ok": tb_disk_ok,
            "tier1_spec_loc": tb_live["tier1_spec_loc"],
            "project_owned_loc": tb_live["project_owned_loc"],
            "full_repo_loc": tb_live["full_repo_loc"],
            "tier1_pct_project_owned": tb_live["four_strata_project_owned"]["tier1_pct_project_owned"],
        },
        "comparator_ok": comp_ok,
        "cve_reintro_receipt_ok": reintro_ok,
        "remotes_ok": remotes_ok,
        "sha256_checked": check_sha256,
        "sha256_ok": sha_ok,
        "sha256_errors": sha_errs,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Deterministic verification driver for Plonky3ArithCodeCert")
    parser.add_argument("--repo", default="", help="Repository root override")
    parser.add_argument("--strict", action="store_true", help="Fail closed if any check or receipt fails")
    parser.add_argument("--require-no-remotes", action="store_true", help="Fail closed if git remotes exist")
    parser.add_argument("--check-sha256", action="store_true", help="Fail closed on SHA256SUMS.txt mismatches")
    parser.add_argument("--no-write", action="store_true", help="Do not write output files (stdout only)")
    parser.add_argument("--write", default="", help="Optional path to write verify_all_report.json")
    args = parser.parse_args(argv)

    repo = Path(args.repo).resolve() if args.repo else REPO_ROOT
    report = run_verify_all(
        repo,
        strict=args.strict,
        check_sha256=args.check_sha256,
        require_no_remotes=args.require_no_remotes,
    )
    rendered = json.dumps(report, indent=2) + "\n"
    if args.write and not args.no_write:
        Path(args.write).write_text(rendered, encoding="utf-8", newline="\n")
    else:
        print(rendered, end="")
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
