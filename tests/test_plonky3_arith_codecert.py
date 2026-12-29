#!/usr/bin/env python3
"""Comprehensive verification and anti-regression test suite for Plonky3ArithCodeCert v1.0.0."""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

from scripts.audit_live_plonky3 import run_live_audit
from scripts.build_comparator import (
    collect_challenge_theorems,
    collect_file_sha256,
    compute_comparator_hash,
)
from scripts.trust_audit import (
    run_boundary_audit,
    run_self_tests,
    strip_lean_preserving_interpolations,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
EXPECTED_VENDOR_BYTES = 1186139
EXPECTED_VENDOR_SHA256 = "0913be806d54483676e3aad9579486d5737421653eecd404dbee34c8b7ff178e"

# Strictly verified SHIPPED_ZENODO public CodeCert slugs + this repository
ALLOWED_PUBLIC_CODECERT_SLUGS: frozenset[str] = frozenset(
    {
        "plonky3-arith-codecert",
        "libcrux-codecert",
        "wasmtime-codecert",
    }
)

# Split fragments so this test file never false-triggers workstation-path leak scans.
_HOST_LEAK_RE = re.compile(
    r"(?:[A-Za-z]:[/\\]+(?:Us"
    r"ers|Anti"
    r"gravity)|App"
    r"Data[/\\]+Lo"
    r"cal[/\\]+Te"
    r"mp)"
)
_CODECERT_SLUG_RE = re.compile(r"\b[a-z0-9][a-z0-9_-]*-codecert\b")
_EMBARGO_STATUSES: frozenset[str] = frozenset(
    {
        "T2_EMBARGOED_COORDINATED_DISCLOSURE",
        "FREEZE_IMMUTABLE",
        "T2_ACTIVE_IN_FLIGHT",
    }
)


def _lf_sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def _collect_defined_and_public_theorems() -> tuple[set[str], set[str], set[str]]:
    """Collect all defined Lean identifiers, all public project theorem FQNs, and VerifyAxioms pins."""
    defined: set[str] = set()
    public_theorems: set[str] = set()
    decl_re = re.compile(
        r"^\s*(?:(?:private|protected|noncomputable|local)\s+)*"
        r"(?:def|abbrev|theorem|lemma|structure|inductive)\s+([A-Za-z_][A-Za-z0-9_']*)\b"
    )
    pub_thm_re = re.compile(r"^\s*theorem\s+([A-Za-z_][A-Za-z0-9_']*)\b")
    ns_re = re.compile(r"^\s*namespace\s+([A-Za-z0-9_.]+)")

    for root_dir in (REPO_ROOT / "lean" / "Plonky3ArithCodeCert", REPO_ROOT / "lean" / "BugInjection"):
        for lf in sorted(root_dir.rglob("*.lean")):
            ns = ""
            for _, code in strip_lean_preserving_interpolations(lf.read_text(encoding="utf-8")):
                m_ns = ns_re.match(code)
                if m_ns:
                    ns = m_ns.group(1)
                m_decl = decl_re.match(code)
                if m_decl:
                    leaf = m_decl.group(1)
                    defined.add(leaf)
                    if ns:
                        defined.add(f"{ns}.{leaf}")
                        parts = ns.split(".")
                        for idx in range(len(parts)):
                            defined.add(".".join(parts[idx:]) + "." + leaf)
                m_pt = pub_thm_re.match(code)
                if m_pt:
                    leaf = m_pt.group(1)
                    public_theorems.add(f"{ns}.{leaf}" if ns else leaf)

    va_text = (REPO_ROOT / "lean" / "VerifyAxioms.lean").read_text(encoding="utf-8")
    va_stripped = "\n".join(code for _, code in strip_lean_preserving_interpolations(va_text))
    audited = set(re.findall(r"^#print\s+axioms\s+([A-Za-z0-9_.']+)", va_stripped, re.MULTILINE))
    return defined, public_theorems, audited


def test_constellation_core_v300_pin_exact() -> None:
    vendor = REPO_ROOT / "lean" / "Vendor" / "ConstellationCoreSingle.lean"
    assert vendor.is_file()
    lf_bytes = vendor.read_bytes().replace(b"\r\n", b"\n")
    assert len(lf_bytes) == EXPECTED_VENDOR_BYTES
    assert hashlib.sha256(lf_bytes).hexdigest() == EXPECTED_VENDOR_SHA256

    pin = json.loads((REPO_ROOT / "artifacts" / "constellation_core_pin.json").read_text(encoding="utf-8"))
    assert pin["canon_version"] == "3.0.0"
    assert pin["bytes"] == EXPECTED_VENDOR_BYTES
    assert pin["sha256"] == EXPECTED_VENDOR_SHA256
    assert pin["excluded_from_tier1"] is True


def test_upstream_pin_verify_cli_and_lf_sha256() -> None:
    pin = json.loads((REPO_ROOT / "artifacts" / "upstream_pin.json").read_text(encoding="utf-8"))
    assert pin["upstream_repo"] == "https://github.com/Plonky3/Plonky3"
    assert pin["crate_version"] == "0.8.0"
    assert pin["commit_sha"] == "0d803737b681774186cd283b1fd2d8e493655c82"
    assert pin["license"] == "MIT OR Apache-2.0"
    assert set(pin["file_sha256"].keys()) == set(pin["files"])
    assert len(pin["files"]) >= 20

    up_root = REPO_ROOT / "third_party" / "plonky3"
    if up_root.is_dir():
        proc = subprocess.run(
            [sys.executable, str(REPO_ROOT / "scripts" / "pin_upstream.py"), "--verify"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        assert proc.returncode == 0, f"pin_upstream.py --verify failed:\n{proc.stdout}\n{proc.stderr}"
        parsed = json.loads(proc.stdout)
        assert parsed["verified"] is True


def test_verify_axioms_completeness_and_zero_choice_zero_quot() -> None:
    _, discovered, audited = _collect_defined_and_public_theorems()
    assert discovered == audited, (
        f"VerifyAxioms.lean drift: omitted={sorted(discovered - audited)}, extra={sorted(audited - discovered)}"
    )
    assert len(audited) == 58

    for fname, expected_pins in (("VerifyAxioms.lean", 58), ("Challenge.lean", 41)):
        txt = (REPO_ROOT / "lean" / fname).read_text(encoding="utf-8")
        info_lines = [ln.strip() for ln in txt.splitlines() if ln.strip().startswith("/-- info: '")]
        assert len(info_lines) == expected_pins
        for line in info_lines:
            assert "Classical.choice" not in line, f"Disallowed axiom in {fname}: {line}"
            assert "Quot.sound" not in line, f"Disallowed axiom in {fname}: {line}"
            assert "sorryAx" not in line, f"sorryAx in {fname}: {line}"
            assert "Lean.ofReduceBool" not in line, f"ofReduceBool in {fname}: {line}"
            assert "Lean.trustCompiler" not in line, f"trustCompiler in {fname}: {line}"
            assert (
                "does not depend on any axioms" in line
                or "depends on axioms: [propext]" in line
            ), f"Unexpected axiom line in {fname}: {line}"

    ch_txt = (REPO_ROOT / "lean" / "Challenge.lean").read_text(encoding="utf-8")
    ch_examples = len(re.findall(r"^example\b", ch_txt, re.MULTILINE))
    ch_pins = len(re.findall(r"^#print\s+axioms\s+", ch_txt, re.MULTILINE))
    assert ch_examples == ch_pins == 41


def test_comparator_parity_and_hash() -> None:
    comp_root = REPO_ROOT / "comparator.json"
    comp_sub = REPO_ROOT / "comparator" / "plonky3-arith-codecert.json"
    b_root = comp_root.read_bytes().replace(b"\r\n", b"\n")
    assert b_root == comp_sub.read_bytes().replace(b"\r\n", b"\n")
    doc = json.loads(b_root.decode("utf-8"))
    assert doc["schema_version"] == "palomar-comparator-v1"
    assert doc["solution_module"] == "Plonky3ArithCodeCert"
    assert doc["permitted_axioms"] == ["propext"]
    assert doc["comparator_hash"] == compute_comparator_hash(REPO_ROOT)
    assert doc["file_sha256"] == collect_file_sha256(REPO_ROOT)
    assert doc["theorem_names"] == collect_challenge_theorems(REPO_ROOT)
    assert doc["paranoid_kernel_receipt"]["paranoid_theorems_checked"] == len(doc["theorem_names"])


def test_formalization_yaml_main_results_parity() -> None:
    fy = (REPO_ROOT / "formalization.yaml").read_text(encoding="utf-8")
    decls = re.findall(r'^\s*-\s*declaration:\s*"([^"]+)"', fy, re.MULTILINE)
    assert len(decls) >= 12
    _, _, audited = _collect_defined_and_public_theorems()
    ch_pins = set(collect_challenge_theorems(REPO_ROOT))
    for d in decls:
        assert d in audited, f"formalization.yaml declaration `{d}` missing from VerifyAxioms.lean"
        assert d in ch_pins, f"formalization.yaml declaration `{d}` missing from Challenge.lean"


def test_negative_controls_lowercase_semantic_rejection_and_zero_sorry() -> None:
    neg_dir = REPO_ROOT / "lean" / "neg"
    assert [p.name for p in neg_dir.glob("*.lean") if p.name.startswith("Neg")] == []
    neg_files = sorted(p for p in neg_dir.glob("*.lean") if p.name.startswith("neg_"))
    assert len(neg_files) == 6
    env = os.environ.copy()
    env["ELAN_NO_UPDATE"] = "1"
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    for nf in neg_files:
        txt = nf.read_text(encoding="utf-8")
        stripped = "\n".join(code for _, code in strip_lean_preserving_interpolations(txt))
        assert not re.search(r"\b(?:sorry|sorryAx|admit)\b", stripped), f"sorry/admit in {nf.name}"
        assert "import Plonky3ArithCodeCert" in stripped
        if shutil.which("lake"):
            rn = subprocess.run(
                ["lake", "env", "lean", "-DwarningAsError=true", "-Dwarn.sorry=true", str(nf)],
                cwd=str(REPO_ROOT / "lean"),
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            comb = (rn.stdout or "") + (rn.stderr or "")
            assert rn.returncode != 0, f"{nf.name} unexpectedly passed!"
            assert "is false" in comb, f"{nf.name} failed incidentally instead of semantic decide:\n{comb}"
            assert "unknown module prefix" not in comb and "expected token" not in comb


def test_dynamic_sorry_rejection_in_tmp_path(tmp_path: Path) -> None:
    if not shutil.which("lake"):
        return
    probe = tmp_path / "sorry_probe.lean"
    probe.write_text("theorem bad_sorry : False := sorry\n", encoding="utf-8", newline="\n")
    env = os.environ.copy()
    env["ELAN_NO_UPDATE"] = "1"
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    r = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "-Dwarn.sorry=true", str(probe)],
        cwd=str(REPO_ROOT / "lean"),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert r.returncode != 0
    assert "sorry" in (r.stdout + r.stderr).lower()


def test_golden_vectors_counts_locked_across_docs() -> None:
    gv = json.loads((REPO_ROOT / "artifacts" / "golden_vectors.json").read_text(encoding="utf-8"))
    pr = json.loads((REPO_ROOT / "artifacts" / "rust_parity_receipt.json").read_text(encoding="utf-8"))
    total = int(gv["total_vectors"])
    assert total == 144 and total >= 120
    assert gv["accept_vectors"] == 72 and gv["reject_vectors"] == 72
    assert len(gv["vectors"]) == total
    assert pr["total_vectors"] == total
    assert pr["checked_vectors"] == total
    assert pr["matched_vectors"] == total
    assert pr["pearson_r"] == 1.0
    assert pr["passed"] is True
    assert pr["zero_day_embargo_triggered"] is False

    for doc_rel in ("README.md", "llms.txt", "docs/REPORT.md", "formalization.yaml"):
        txt = (REPO_ROOT / doc_rel).read_text(encoding="utf-8")
        assert str(total) in txt, f"golden vector count {total} missing from {doc_rel}"


def test_bugs_patches_and_cve_reintro_receipt() -> None:
    spec = json.loads((REPO_ROOT / "artifacts" / "cve_reintro_spec.json").read_text(encoding="utf-8"))
    reintro = json.loads((REPO_ROOT / "artifacts" / "rc_cve_reintro_receipt.json").read_text(encoding="utf-8"))

    assert len(spec["cases"]) == 4
    assert reintro["live_repo_unchanged"] is True
    assert len(reintro["cases"]) == 4
    assert all(c["verdict"] == "PASS_BUG_CAUGHT" and c["passed"] is True for c in reintro["cases"])

    for s_case, r_case in zip(spec["cases"], reintro["cases"], strict=True):
        assert s_case["case_id"] == r_case["case_id"]
        patch_p = REPO_ROOT / s_case["patch"]
        assert patch_p.is_file()
        assert _lf_sha256(patch_p) == s_case["patch_sha256"]


def test_live_audit_latches_embargo_on_missing_guard_and_missing_checkout(tmp_path: Path) -> None:
    empty_repo = tmp_path / "missing_checkout"
    (empty_repo / "artifacts").mkdir(parents=True)
    shutil.copy2(REPO_ROOT / "artifacts" / "upstream_pin.json", empty_repo / "artifacts" / "upstream_pin.json")
    rep_missing = run_live_audit(empty_repo)
    assert rep_missing["passed"] is False
    assert rep_missing["auto_embargo_latched"] is True

    up_src = REPO_ROOT / "third_party" / "plonky3"
    if not up_src.is_dir():
        return
    fake_repo = tmp_path / "mutated_plonky3_repo"
    (fake_repo / "artifacts").mkdir(parents=True)
    shutil.copy2(REPO_ROOT / "artifacts" / "upstream_pin.json", fake_repo / "artifacts" / "upstream_pin.json")
    if (REPO_ROOT / "artifacts" / "rc_cve_reintro_receipt.json").is_file():
        shutil.copy2(
            REPO_ROOT / "artifacts" / "rc_cve_reintro_receipt.json",
            fake_repo / "artifacts" / "rc_cve_reintro_receipt.json",
        )
    pin = json.loads((REPO_ROOT / "artifacts" / "upstream_pin.json").read_text(encoding="utf-8"))
    for rel in pin["files"]:
        src_f = up_src / rel
        dst_f = fake_repo / "third_party" / "plonky3" / rel
        dst_f.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src_f, dst_f)
    m31_rs = fake_repo / "third_party" / "plonky3" / "mersenne-31/src/mersenne_31.rs"
    mutated = m31_rs.read_text(encoding="utf-8").replace("if val < P {", "if val <= P {", 1)
    m31_rs.write_text(mutated, encoding="utf-8", newline="\n")
    rep_mut = run_live_audit(fake_repo)
    assert rep_mut["passed"] is False
    assert rep_mut["auto_embargo_latched"] is True
    assert rep_mut["unpatched_findings"] >= 1


def test_trust_audit_self_tests_ast_scanner_and_dual_tcb_parity() -> None:
    st = run_self_tests()
    assert st["ok"] is True
    assert st["passed"] == st["total"] == 25

    audit_src = (REPO_ROOT / "scripts" / "trust_audit.py").read_text(encoding="utf-8")
    assert "token" + "ize" not in audit_src.lower()

    live = run_boundary_audit(REPO_ROOT)
    disk = json.loads((REPO_ROOT / "artifacts" / "trust_boundary_report.json").read_text(encoding="utf-8"))
    assert live["ok"] is True and disk["ok"] is True
    assert live["anti_goodhart_vendor_excluded"] is True
    assert live["tier1_spec_loc"] == disk["tier1_spec_loc"] > 0
    assert live["project_owned_loc"] == disk["project_owned_loc"]
    assert live["full_repo_loc"] == disk["full_repo_loc"]
    assert live["four_strata_project_owned"]["tier1_pct_project_owned"] <= 5.0
    assert live["four_strata_project_owned"]["transitive_tier1_pct_project_owned"] <= 5.0


def test_docs_backticked_lean_identifiers_exist_verbatim() -> None:
    defined, _, audited = _collect_defined_and_public_theorems()
    audited_leaves = {fqn.split(".")[-1] for fqn in audited}
    fqn_re = re.compile(r"`((?:Plonky3ArithCodeCert|BugInjection)\.[A-Za-z0-9_.']+)`")

    for doc_rel in ("docs/REPORT.md", "README.md"):
        txt = (REPO_ROOT / doc_rel).read_text(encoding="utf-8")
        fqn_hits = fqn_re.findall(txt)
        assert len(fqn_hits) >= 5, f"Expected qualified Lean identifiers in {doc_rel}"
        for sym in fqn_hits:
            leaf = sym.split(".")[-1]
            if leaf == "lean" or not leaf[0].islower():
                continue
            assert sym in defined or leaf in defined, (
                f"Backticked Lean identifier `{sym}` in {doc_rel} not found under lean/"
            )
            if sym.startswith(("Plonky3ArithCodeCert.Proofs.", "BugInjection.")) and leaf not in {
                "liveBugSlots",
                "witnessM1",
                "witnessM2",
                "witnessM3",
                "witnessM4",
                "m1CleanSafe",
                "m1BuggySafe",
                "m2CleanSafe",
                "m2BuggySafe",
                "m3CleanSafe",
                "m3BuggySafe",
                "m4CleanSafe",
                "m4BuggySafe",
            }:
                assert sym in audited or leaf in audited_leaves, (
                    f"Theorem `{sym}` in {doc_rel} not pinned in lean/VerifyAxioms.lean"
                )


def test_verify_all_report_zero_gpu_and_deterministic() -> None:
    rep = json.loads((REPO_ROOT / "artifacts" / "verify_all_report.json").read_text(encoding="utf-8"))
    assert rep["ok"] is True
    assert rep["zero_gpu"]["ollama_size_vram"] == 0
    assert rep["zero_gpu"]["zero_gpu_ok"] is True
    assert "elapsed_sec" not in rep
    assert "duration_sec" not in rep


def test_zero_workstation_path_and_embargo_leaks_and_ux_budgets() -> None:
    sample_json = json.dumps({"repo_root": "C:" + "\\" + "Anti" + "gravity" + "\\" + "x"})
    assert _HOST_LEAK_RE.search(sample_json) is not None

    embargo_terms: set[str] = set()
    ledger = REPO_ROOT.parent / "Research" / "decision_workbench" / "constellation_freeze_ledger.json"
    if ledger.is_file():
        ldata = json.loads(ledger.read_text(encoding="utf-8"))
        entries = ldata.get("entries", ldata.get("repos", []))
        if isinstance(entries, dict):
            entries = list(entries.values())
        for entry in entries:
            if not isinstance(entry, dict):
                continue
            status = str(entry.get("status", ""))
            slug = str(entry.get("repo", entry.get("slug", entry.get("name", "")))).strip().lower()
            if status in _EMBARGO_STATUSES and slug and slug != "plonky3-arith-codecert":
                embargo_terms.add(slug)

    skip = {".git", ".lake", "third_party", "target", "__pycache__", ".pytest_cache", ".ruff_cache", ".venv"}
    for root, dirs, files in os.walk(REPO_ROOT):
        dirs[:] = [d for d in dirs if d not in skip]
        for fname in files:
            p = Path(root) / fname
            if p.suffix.lower() not in {
                ".md", ".json", ".yaml", ".yml", ".toml", ".cff", ".txt", ".py", ".rs", ".lean", ".svg", ".diff"
            }:
                continue
            raw = p.read_bytes()
            assert not raw.startswith(b"\xef\xbb\xbf"), f"BOM in {p}"
            assert b"\r" not in raw, f"CR byte in {p}"
            txt = raw.decode("utf-8")
            assert _HOST_LEAK_RE.search(txt) is None, f"Workstation path leak in {p.relative_to(REPO_ROOT)}"
            for slug in _CODECERT_SLUG_RE.findall(txt):
                assert slug in ALLOWED_PUBLIC_CODECERT_SLUGS, (
                    f"Non-allowlisted codecert slug `{slug}` in {p.relative_to(REPO_ROOT)}"
                )
            txt_low = txt.lower()
            for term in embargo_terms:
                assert term not in txt_low, (
                    f"Embargoed ledger term `{term}` leaked in {p.relative_to(REPO_ROOT)}"
                )

    assert len((REPO_ROOT / "README.md").read_bytes()) <= 12288
    assert len((REPO_ROOT / "llms.txt").read_bytes()) <= 2560
    assert len((REPO_ROOT / "AGENTS.md").read_bytes()) <= 2048
