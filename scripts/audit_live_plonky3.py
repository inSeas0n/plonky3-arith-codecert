#!/usr/bin/env python3
"""Defensive-only live upstream security surface audit for pinned Plonky3/Plonky3 (0.8.0)."""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from collections.abc import Callable
from pathlib import Path
from typing import Any

CHAR_LIT_RE = re.compile(
    r"'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F_]{1,6}\}|[^\n\r])|[^'\\\n\r])'"
)


def lf_sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def strip_rust_comments(src: str) -> str:
    """Strip Rust // line comments and nested /* ... */ block comments while preserving string/char literals."""
    out: list[str] = []
    i = 0
    n = len(src)
    while i < n:
        ch = src[i]
        if ch in ("r", "b", "c"):
            j = i
            if ch in ("b", "c") and j + 1 < n and src[j + 1] == "r":
                j += 1
            if src[j] == "r":
                k = j + 1
                while k < n and src[k] == "#":
                    k += 1
                if k < n and src[k] == '"':
                    hashes = k - (j + 1)
                    end_delim = '"' + ("#" * hashes)
                    end_idx = src.find(end_delim, k + 1)
                    if end_idx == -1:
                        out.append(src[i:])
                        break
                    end_pos = end_idx + len(end_delim)
                    out.append(src[i:end_pos])
                    i = end_pos
                    continue
        if ch == '"':
            j = i + 1
            while j < n:
                if src[j] == "\\" and j + 1 < n:
                    j += 2
                    continue
                if src[j] == '"':
                    j += 1
                    break
                j += 1
            out.append(src[i:j])
            i = j
            continue
        if ch == "'":
            m = CHAR_LIT_RE.match(src, i)
            if m:
                out.append(m.group(0))
                i = m.end()
                continue
        if ch == "/" and i + 1 < n and src[i + 1] == "/":
            nl = src.find("\n", i + 2)
            if nl == -1:
                break
            out.append("\n")
            i = nl + 1
            continue
        if ch == "/" and i + 1 < n and src[i + 1] == "*":
            depth = 1
            j = i + 2
            while j < n and depth > 0:
                if src[j] == "/" and j + 1 < n and src[j + 1] == "*":
                    depth += 1
                    j += 2
                elif src[j] == "*" and j + 1 < n and src[j + 1] == "/":
                    depth -= 1
                    j += 2
                else:
                    if src[j] == "\n":
                        out.append("\n")
                    j += 1
            i = j
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _extract_block(code: str, anchor_re: str) -> str | None:
    m = re.search(anchor_re, code, flags=re.DOTALL)
    if not m:
        return None
    start = code.find("{", m.end() - 1)
    if start == -1:
        return None
    depth = 0
    for idx in range(start, len(code)):
        ch = code[idx]
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return code[start + 1 : idx]
    return None


def _check_m1_m31_deser(code: str) -> tuple[bool, str]:
    body = _extract_block(code, r"impl<'a>\s+Deserialize<'a>\s+for\s+Mersenne31\s*\{")
    if body is None:
        return False, "Deserialize for Mersenne31 not found"
    ok = (
        "if val < P" in body
        and "if val <= P" not in body
        and "Value is out of range" in body
    )
    return (
        ok,
        "Mersenne31::Deserialize strictly enforces val < P"
        if ok
        else "Mersenne31::Deserialize missing strict val < P guard",
    )


def _check_m1_m31_checked(code: str) -> tuple[bool, str]:
    body = _extract_block(code, r"impl\s+QuotientMap<u32>\s+for\s+Mersenne31\s*\{")
    if body is None:
        return False, "QuotientMap<u32> for Mersenne31 not found"
    ok = "fn from_canonical_checked(int: u32)" in body and "int < Self::ORDER_U32" in body
    return (
        ok,
        "Mersenne31::from_canonical_checked enforces int < ORDER_U32"
        if ok
        else "Mersenne31::from_canonical_checked guard missing",
    )


def _check_m2_monty_reduce(code: str) -> tuple[bool, str]:
    body = _extract_block(code, r"pub\(crate\)\s+const\s+fn\s+monty_reduce\b[^{]*\{")
    if body is None:
        return False, "monty_reduce not found"
    ok = (
        "let (x_sub_u, over) = x.overflowing_sub(u);" in body
        and "let corr = if over { MP::PRIME } else { 0 };" in body
        and "x_sub_u_hi.wrapping_add(corr)" in body
    )
    return (
        ok,
        "monty_reduce applies conditional borrow correction corr = if over { MP::PRIME } else { 0 }"
        if ok
        else "monty_reduce borrow correction missing or altered",
    )


def _check_m2_babybear_params(code: str) -> tuple[bool, str]:
    body = _extract_block(code, r"impl\s+MontyParameters\s+for\s+BabyBearParameters\s*\{")
    if body is None:
        return False, "MontyParameters for BabyBearParameters not found"
    ok = "const PRIME: u32 = 0x78000001;" in body and "const MONTY_MU: u32 = 0x88000001;" in body
    return (
        ok,
        "BabyBearParameters locks PRIME=0x78000001 and MONTY_MU=0x88000001"
        if ok
        else "BabyBearParameters constants drifted",
    )


def _check_m2_koalabear_params(code: str) -> tuple[bool, str]:
    body = _extract_block(code, r"impl\s+MontyParameters\s+for\s+KoalaBearParameters\s*\{")
    if body is None:
        return False, "MontyParameters for KoalaBearParameters not found"
    ok = "const PRIME: u32 = 0x7f000001;" in body and "const MONTY_MU: u32 = 0x81000001;" in body
    return (
        ok,
        "KoalaBearParameters locks PRIME=0x7f000001 and MONTY_MU=0x81000001"
        if ok
        else "KoalaBearParameters constants drifted",
    )


def _check_m2_monty_deser(code: str) -> tuple[bool, str]:
    body = _extract_block(code, r"impl<'de,\s*FP:\s*FieldParameters>\s+Deserialize<'de>\s+for\s+MontyField31<FP>\s*\{")
    if body is None:
        return False, "Deserialize for MontyField31 not found"
    ok = "if val < FP::PRIME" in body and "Value is out of range" in body
    return (
        ok,
        "MontyField31::Deserialize enforces val < FP::PRIME"
        if ok
        else "MontyField31::Deserialize range guard missing",
    )


def _check_m3_duplex_len_tag(code: str) -> tuple[bool, str]:
    body = _extract_block(code, r"pub\(crate\)\s+fn\s+duplexing\b[^{]*\{")
    if body is None:
        return False, "DuplexChallenger::duplexing not found"
    ok = (
        "self.sponge_state[num_absorbed..RATE].fill(F::ZERO);" in body
        and "self.sponge_state[RATE] += F::from_u8(num_absorbed as u8);" in body
    )
    return (
        ok,
        "DuplexChallenger::duplexing zero-fills trailing rate slots and binds capacity length tag"
        if ok
        else "DuplexChallenger::duplexing missing rate zero-fill or capacity length tag",
    )


def _check_m3_duplex_obs_clear(code: str) -> tuple[bool, str]:
    body = _extract_block(
        code,
        r"impl<F,\s*P,\s*const\s+WIDTH:\s*usize,\s*const\s+RATE:\s*usize>\s+CanObserve<F>\s+for\s+DuplexChallenger<F,\s*P,\s*WIDTH,\s*RATE>[^{]*\{",
    )
    if body is None:
        return False, "CanObserve<F> for DuplexChallenger not found"
    clr_idx = body.find("self.output_buffer.clear();")
    push_idx = body.find("self.input_buffer.push(value);")
    ok = clr_idx != -1 and push_idx != -1 and clr_idx < push_idx
    return (
        ok,
        "DuplexChallenger::observe clears output_buffer before pushing input"
        if ok
        else "DuplexChallenger::observe missing output_buffer.clear()",
    )


def _check_m4_fri_zero_queries(code: str) -> tuple[bool, str]:
    body = _extract_block(code, r"pub\s+fn\s+verify_fri\b[^{]*\{")
    if body is None:
        return False, "verify_fri not found"
    ok = (
        "if params.num_queries == 0" in body
        and "FriError::ZeroQueries" in body
        and "if false && params.num_queries == 0" not in body
    )
    return (
        ok,
        "verify_fri enforces ZeroQueries guard"
        if ok
        else "verify_fri ZeroQueries guard missing or bypassed",
    )


def _check_m4_fri_blowup_arity_mats(code: str) -> tuple[bool, str]:
    body = _extract_block(code, r"pub\s+fn\s+verify_fri\b[^{]*\{")
    if body is None:
        return False, "verify_fri not found"
    ok = (
        "FriError::ZeroBlowup" in body
        and "FriError::ZeroFoldingArity" in body
        and "FriError::NoCommittedMatrices" in body
        and "FriError::GlobalMaxHeightTooLarge" in body
    )
    return (
        ok,
        "verify_fri enforces ZeroBlowup, ZeroFoldingArity, NoCommittedMatrices, GlobalMaxHeightTooLarge"
        if ok
        else "verify_fri missing parameter/domain guards",
    )


def _check_m4_fri_openings_and_final(code: str) -> tuple[bool, str]:
    body = _extract_block(code, r"pub\s+fn\s+verify_fri\b[^{]*\{")
    if body is None:
        return False, "verify_fri not found"
    ok = (
        "if proof.commit_phase_openings.len() != num_rounds" in body
        and "if false && proof.commit_phase_openings.len() != num_rounds" not in body
        and "FriError::CommitPhaseOpeningsCountMismatch" in body
        and "if proof.final_poly.len() != params.final_poly_len()" in body
        and "FriError::FinalPolyLengthMismatch" in body
    )
    return (
        ok,
        "verify_fri enforces CommitPhaseOpeningsCountMismatch and FinalPolyLengthMismatch"
        if ok
        else "verify_fri openings or final-poly length guard missing or bypassed",
    )


def _check_m4_fri_fold_schedule(code: str) -> tuple[bool, str]:
    body = _extract_block(code, r"pub\s+fn\s+fold_schedule\b[^{]*\{")
    if body is None:
        return False, "fold_schedule not found"
    ok = "compute_log_arity_for_round(" in body and "pair[0] > pair[1]" in body
    return (
        ok,
        "fold_schedule enforces strictly decreasing heights and positive per-round arities"
        if ok
        else "fold_schedule guard missing",
    )


SURFACE_CHECKS: tuple[tuple[str, str, str, Callable[[str], tuple[bool, str]]], ...] = (
    ("M1_deser", "MUTANT-MERSENNE31-NONCANONICAL-P", "mersenne-31/src/mersenne_31.rs", _check_m1_m31_deser),
    ("M1_checked", "MUTANT-MERSENNE31-NONCANONICAL-P", "mersenne-31/src/mersenne_31.rs", _check_m1_m31_checked),
    ("M2_reduce", "MUTANT-MONTY31-DROP-BORROW", "monty-31/src/utils.rs", _check_m2_monty_reduce),
    ("M2_babybear", "MUTANT-MONTY31-DROP-BORROW", "baby-bear/src/baby_bear.rs", _check_m2_babybear_params),
    ("M2_koalabear", "MUTANT-MONTY31-DROP-BORROW", "koala-bear/src/koala_bear.rs", _check_m2_koalabear_params),
    ("M2_monty_deser", "MUTANT-MONTY31-DROP-BORROW", "monty-31/src/monty_31.rs", _check_m2_monty_deser),
    ("M3_len_tag", "MUTANT-DUPLEX-FROZEN-HEART", "challenger/src/duplex_challenger.rs", _check_m3_duplex_len_tag),
    ("M3_obs_clear", "MUTANT-DUPLEX-FROZEN-HEART", "challenger/src/duplex_challenger.rs", _check_m3_duplex_obs_clear),
    ("M4_zero_q", "MUTANT-FRI-ZERO-QUERIES-OR-SHORT-OPENINGS", "fri/src/verifier.rs", _check_m4_fri_zero_queries),
    ("M4_params", "MUTANT-FRI-ZERO-QUERIES-OR-SHORT-OPENINGS", "fri/src/verifier.rs", _check_m4_fri_blowup_arity_mats),
    ("M4_openings", "MUTANT-FRI-ZERO-QUERIES-OR-SHORT-OPENINGS", "fri/src/verifier.rs", _check_m4_fri_openings_and_final),
    ("M4_schedule", "MUTANT-FRI-ZERO-QUERIES-OR-SHORT-OPENINGS", "fri/src/config.rs", _check_m4_fri_fold_schedule),
)


def run_live_audit(repo_root: Path) -> dict[str, Any]:
    upstream_dir = repo_root / "third_party" / "plonky3"
    pin_path = repo_root / "artifacts" / "upstream_pin.json"
    receipt_path = repo_root / "artifacts" / "rc_cve_reintro_receipt.json"

    pin_data = json.loads(pin_path.read_text(encoding="utf-8"))
    pinned_files = set(pin_data.get("files", []))
    pinned_hashes: dict[str, str] = dict(pin_data.get("file_sha256", {}))

    checkout_present = upstream_dir.is_dir()
    audited_files = sorted({rel for _, _, rel, _ in SURFACE_CHECKS})
    missing_from_pin = [
        rel for rel in audited_files if rel not in pinned_files or rel not in pinned_hashes
    ]

    checks_out: list[dict[str, Any]] = []
    sha_mismatches: list[str] = []

    for check_id, advisory, rel_path, fn in SURFACE_CHECKS:
        full_path = upstream_dir / rel_path
        if not checkout_present or not full_path.is_file():
            checks_out.append(
                {
                    "check_id": check_id,
                    "advisory": advisory,
                    "file": rel_path,
                    "passed": False,
                    "detail": "upstream checkout or target file missing",
                }
            )
            continue
        actual_sha = lf_sha256(full_path)
        expected_sha = pinned_hashes.get(rel_path)
        if expected_sha and actual_sha != expected_sha and rel_path not in sha_mismatches:
            sha_mismatches.append(rel_path)
        stripped = strip_rust_comments(full_path.read_text(encoding="utf-8"))
        ok, detail = fn(stripped)
        checks_out.append(
            {
                "check_id": check_id,
                "advisory": advisory,
                "file": rel_path,
                "passed": bool(ok),
                "detail": detail,
            }
        )

    passed_checks = sum(1 for c in checks_out if c["passed"])
    unpatched = len(SURFACE_CHECKS) - passed_checks
    pin_complete = (len(missing_from_pin) == 0) and (len(sha_mismatches) == 0)

    receipt_present = receipt_path.is_file()
    mutants_caught_verified = False
    if receipt_present:
        try:
            rec = json.loads(receipt_path.read_text(encoding="utf-8"))
            cases = rec.get("cases", [])
            mutants_caught_verified = (
                bool(rec.get("ok") or rec.get("passed"))
                and bool(rec.get("live_repo_unchanged"))
                and len(cases) >= 4
                and all(c.get("verdict") == "PASS_BUG_CAUGHT" and c.get("passed") for c in cases)
            )
        except (OSError, json.JSONDecodeError, TypeError, KeyError, AttributeError):
            mutants_caught_verified = False

    auto_embargo_latched = (unpatched > 0) or (not pin_complete) or (not checkout_present)
    passed = (not auto_embargo_latched) and (unpatched == 0)

    return {
        "schema_version": "1.0.0",
        "repo_root": repo_root.name,
        "upstream_repo": pin_data["upstream_repo"],
        "crate_version": pin_data["crate_version"],
        "commit_sha": pin_data["commit_sha"],
        "disclosure_policy": "defensive_only_zero_dos_payloads",
        "upstream_security_advisories_url": "https://github.com/Plonky3/Plonky3/security/advisories",
        "checkout_present": checkout_present,
        "audited_files_count": len(audited_files),
        "pin_complete": pin_complete,
        "missing_from_pin": missing_from_pin,
        "sha_mismatches": sha_mismatches,
        "total_checks": len(SURFACE_CHECKS),
        "passed_checks": passed_checks,
        "unpatched_findings": unpatched,
        "cve_reintro_receipt_present": receipt_present,
        "mutants_caught_verified": mutants_caught_verified,
        "auto_embargo_latched": auto_embargo_latched,
        "passed": passed,
        "checks": checks_out,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Defensive live surface audit for Plonky3.")
    parser.add_argument(
        "--write",
        default="",
        help="Optional repo-relative or absolute path to write sanitized JSON report.",
    )
    ns = parser.parse_args(argv)
    repo_root = Path(__file__).resolve().parent.parent
    report = run_live_audit(repo_root)
    payload = json.dumps(report, indent=2) + "\n"
    if ns.write:
        out_path = Path(ns.write)
        if not out_path.is_absolute():
            out_path = repo_root / out_path
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(payload, encoding="utf-8", newline="\n")
    else:
        sys.stdout.write(payload)
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
