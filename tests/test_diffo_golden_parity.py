#!/usr/bin/env python3
"""Diffo C3/A end-to-end Lean-to-Rust golden-vector parity & live tampered-mutant control."""

from __future__ import annotations

import copy
import hashlib
import json
import os
import shutil
import subprocess
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent


def _check_lean_vs_receipt_parity(golden_doc: dict, rust_receipt: dict) -> list[str]:
    """Compare Lean 4.37.0 golden-vector counts & outcomes against the Rust reference receipt."""
    errors: list[str] = []
    vectors = golden_doc.get("vectors", [])
    accept_count = sum(1 for v in vectors if v.get("lean_accept") is True)
    reject_count = sum(1 for v in vectors if v.get("lean_accept") is False)

    for v in vectors:
        if bool(v.get("lean_accept")) != bool(v.get("expected_accept")):
            errors.append(f"lean_vs_expected_drift:{v.get('id')}")
    if len(vectors) != int(golden_doc.get("total_vectors", -1)):
        errors.append("total_vectors_count_mismatch")
    if accept_count != int(golden_doc.get("accept_vectors", -1)):
        errors.append("accept_vectors_count_mismatch")
    if reject_count != int(golden_doc.get("reject_vectors", -1)):
        errors.append("reject_vectors_count_mismatch")
    if int(rust_receipt.get("total_vectors", -1)) != len(vectors):
        errors.append("rust_receipt_total_mismatch")
    if int(rust_receipt.get("checked_vectors", -1)) != len(vectors):
        errors.append("rust_receipt_checked_mismatch")
    if int(rust_receipt.get("matched_vectors", -1)) != len(vectors):
        errors.append("rust_receipt_matched_mismatch")
    if float(rust_receipt.get("pearson_r", 0.0)) != 1.0:
        errors.append("rust_receipt_pearson_drift")
    if rust_receipt.get("passed") is not True:
        errors.append("rust_receipt_not_passed")
    if rust_receipt.get("zero_day_embargo_triggered") is not False:
        errors.append("rust_receipt_embargo_triggered")
    return errors


def _run_live_cargo_parity(golden_path: Path) -> subprocess.CompletedProcess[str]:
    cargo_bin = shutil.which("cargo")
    assert cargo_bin is not None, "cargo binary required for live Rust parity check"
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["CARGO_NET_OFFLINE"] = "true"
    env["CARGO_BUILD_JOBS"] = "4"
    env["RUSTC_WRAPPER"] = ""
    env["CARGO_BUILD_RUSTC_WRAPPER"] = ""
    env["PLONKY3_ARITH_CODECERT_GOLDEN_JSON"] = str(golden_path.resolve())
    env.pop("PLONKY3_ARITH_CODECERT_PARITY_RECEIPT", None)
    return subprocess.run(
        [
            cargo_bin,
            "test",
            "--offline",
            "--locked",
            "--manifest-path",
            str(REPO_ROOT / "rust_harness" / "Cargo.toml"),
            "--test",
            "golden_vectors_parity",
            "--",
            "--nocapture",
            "--test-threads=1",
        ],
        cwd=str(REPO_ROOT),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=360,
        check=False,
    )


def test_diffo_lean_emit_lf_byte_equality_and_live_rust_parity() -> None:
    """Verify bit-exact `emit_golden_vectors --stdout` LF parity AND 144/144 live Plonky3 Rust parity."""
    golden_path = REPO_ROOT / "artifacts" / "golden_vectors.json"
    receipt_path = REPO_ROOT / "artifacts" / "rust_parity_receipt.json"
    assert golden_path.is_file() and receipt_path.is_file()

    disk_bytes = golden_path.read_bytes()
    assert b"\r" not in disk_bytes, "CR byte detected in artifacts/golden_vectors.json"
    assert disk_bytes.endswith(b"}\n") and not disk_bytes.endswith(b"}\n\n")

    if shutil.which("lake"):
        env = os.environ.copy()
        env["CUDA_VISIBLE_DEVICES"] = "-1"
        env["ELAN_NO_UPDATE"] = "1"
        emit_proc = subprocess.run(
            ["lake", "exe", "emit_golden_vectors", "--stdout"],
            cwd=str(REPO_ROOT / "lean"),
            env=env,
            capture_output=True,
            timeout=120,
            check=False,
        )
        assert emit_proc.returncode == 0, f"emit_golden_vectors failed: {emit_proc.stderr}"
        assert emit_proc.stdout.replace(b"\r\n", b"\n") == disk_bytes, (
            "emit_golden_vectors --stdout drifted from artifacts/golden_vectors.json"
        )

    lean_doc = json.loads(disk_bytes.decode("utf-8"))
    rust_out = json.loads(receipt_path.read_text(encoding="utf-8"))

    assert lean_doc["total_vectors"] == 144
    assert lean_doc["accept_vectors"] == 72
    assert lean_doc["reject_vectors"] == 72
    assert _check_lean_vs_receipt_parity(lean_doc, rust_out) == []

    upstream_dir = REPO_ROOT / "third_party" / "plonky3"
    if shutil.which("cargo") and upstream_dir.is_dir():
        proc = _run_live_cargo_parity(golden_path)
        assert proc.returncode == 0, f"Live Rust parity failed:\n{proc.stdout}\n{proc.stderr}"


def test_diffo_planted_mutation_negative_control_must_fail(tmp_path: Path) -> None:
    """Live tampered-mutant negative control: flipping BOTH `lean_accept` and `expected_accept`
    on V001 to `false` MUST fail live Rust execution with `FAIL_PARITY_MISMATCH` and `rust=true`."""
    golden_path = REPO_ROOT / "artifacts" / "golden_vectors.json"
    receipt_path = REPO_ROOT / "artifacts" / "rust_parity_receipt.json"
    lean_doc = json.loads(golden_path.read_text(encoding="utf-8"))
    rust_out = json.loads(receipt_path.read_text(encoding="utf-8"))

    drift_doc = copy.deepcopy(lean_doc)
    drift_doc["vectors"][0]["lean_accept"] = not bool(drift_doc["vectors"][0]["lean_accept"])
    errs = _check_lean_vs_receipt_parity(drift_doc, rust_out)
    assert len(errs) >= 1 and any("lean_vs_expected_drift" in e for e in errs)

    mutant_doc = copy.deepcopy(lean_doc)
    assert mutant_doc["vectors"][0]["lean_accept"] is True
    mutant_doc["vectors"][0]["lean_accept"] = False
    mutant_doc["vectors"][0]["expected_accept"] = False
    mutant_path = tmp_path / "tampered_plonky3_golden.json"
    mutant_path.write_text(json.dumps(mutant_doc) + "\n", encoding="utf-8", newline="\n")

    orig_sha = hashlib.sha256(golden_path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
    mut_sha = hashlib.sha256(mutant_path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
    assert mut_sha != orig_sha

    upstream_dir = REPO_ROOT / "third_party" / "plonky3"
    if shutil.which("cargo") and upstream_dir.is_dir():
        proc = _run_live_cargo_parity(mutant_path)
        combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
        assert proc.returncode != 0, "Tampered golden-vector mutant must fail live Rust parity"
        assert "FAIL_PARITY_MISMATCH" in combined, (
            f"Expected FAIL_PARITY_MISMATCH in tampered parity run, got:\n{combined[:800]}"
        )
        assert "rust=true" in combined, (
            f"Expected live Rust outcome rust=true to drive mismatch, got:\n{combined[:800]}"
        )
