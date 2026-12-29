#!/usr/bin/env python3
"""Programmatic upstream & ConstellationCore v3.0.0 SHA-256 pinner for Plonky3ArithCodeCert."""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

EXPECTED_UPSTREAM_SHA = "0d803737b681774186cd283b1fd2d8e493655c82"
EXPECTED_CORE_SHA = "0913be806d54483676e3aad9579486d5737421653eecd404dbee34c8b7ff178e"
EXPECTED_CORE_BYTES = 1186139

CORE_UPSTREAM_FILES = (
    "Cargo.toml",
    "mersenne-31/Cargo.toml",
    "mersenne-31/src/lib.rs",
    "mersenne-31/src/mersenne_31.rs",
    "monty-31/Cargo.toml",
    "monty-31/src/lib.rs",
    "monty-31/src/monty_31.rs",
    "monty-31/src/utils.rs",
    "baby-bear/Cargo.toml",
    "baby-bear/src/lib.rs",
    "baby-bear/src/baby_bear.rs",
    "koala-bear/Cargo.toml",
    "koala-bear/src/lib.rs",
    "koala-bear/src/koala_bear.rs",
    "challenger/Cargo.toml",
    "challenger/src/lib.rs",
    "challenger/src/duplex_challenger.rs",
    "fri/Cargo.toml",
    "fri/src/lib.rs",
    "fri/src/config.rs",
    "fri/src/proof.rs",
    "fri/src/transcript.rs",
    "fri/src/verifier.rs",
)


def lf_sha256(path: Path) -> str:
    data = path.read_bytes().replace(b"\r\n", b"\n")
    return hashlib.sha256(data).hexdigest()


def parse_workspace_field(cargo_toml: Path, field: str) -> str:
    txt = cargo_toml.read_text(encoding="utf-8")
    in_ws_pkg = False
    for line in txt.splitlines():
        st = line.strip()
        if st.startswith("["):
            in_ws_pkg = st == "[workspace.package]"
            continue
        if in_ws_pkg:
            m = re.match(rf'^{re.escape(field)}\s*=\s*"([^"]+)"', st)
            if m:
                return m.group(1)
    raise ValueError(f"Could not locate [workspace.package].{field} in {cargo_toml}")


def build_pins(root: Path) -> tuple[dict[str, Any], dict[str, Any]]:
    upstream_dir = root / "third_party" / "plonky3"
    if not upstream_dir.exists():
        raise FileNotFoundError(f"Missing read-only upstream checkout: {upstream_dir}")

    head_sha = subprocess.check_output(
        ["git", "-C", str(upstream_dir), "rev-parse", "HEAD"], text=True
    ).strip()
    if head_sha != EXPECTED_UPSTREAM_SHA:
        raise ValueError(f"Upstream SHA mismatch: got {head_sha}, expected {EXPECTED_UPSTREAM_SHA}")

    root_cargo = upstream_dir / "Cargo.toml"
    license_spdx = parse_workspace_field(root_cargo, "license")
    crate_ver = parse_workspace_field(root_cargo, "version")

    file_hashes: dict[str, str] = {}
    for rel in CORE_UPSTREAM_FILES:
        fp = upstream_dir / rel
        if not fp.is_file():
            raise FileNotFoundError(f"Expected upstream file missing: {fp}")
        file_hashes[rel] = lf_sha256(fp)

    upstream_pin: dict[str, Any] = {
        "schema_version": "1.0.0",
        "upstream_repo": "https://github.com/Plonky3/Plonky3",
        "branch_anchor": "main",
        "crate_version": crate_ver,
        "commit_sha": head_sha,
        "license": license_spdx,
        "files": list(CORE_UPSTREAM_FILES),
        "file_sha256": file_hashes,
    }

    vendor_path = root / "lean" / "Vendor" / "ConstellationCoreSingle.lean"
    if not vendor_path.is_file():
        raise FileNotFoundError(f"Missing vendored ConstellationCoreSingle.lean: {vendor_path}")
    vendor_bytes = vendor_path.read_bytes().replace(b"\r\n", b"\n")
    core_sha = hashlib.sha256(vendor_bytes).hexdigest()
    if core_sha != EXPECTED_CORE_SHA or len(vendor_bytes) != EXPECTED_CORE_BYTES:
        raise ValueError(
            f"ConstellationCore mismatch: sha={core_sha} bytes={len(vendor_bytes)}, "
            f"expected sha={EXPECTED_CORE_SHA} bytes={EXPECTED_CORE_BYTES}"
        )

    core_pin: dict[str, Any] = {
        "schema_version": "1.0.0",
        "canon_name": "ConstellationCore",
        "canon_version": "3.0.0",
        "concept_doi": "10.5281/zenodo.25448872",
        "vendored_path": "lean/Vendor/ConstellationCoreSingle.lean",
        "sha256": core_sha,
        "bytes": len(vendor_bytes),
        "excluded_from_tier1": True,
    }
    return upstream_pin, core_pin


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Pin or verify Plonky3ArithCodeCert upstream & canon SHA-256s."
    )
    parser.add_argument("--verify", action="store_true", help="Verify written pin JSONs match disk.")
    ns = parser.parse_args(argv)

    root = Path(__file__).resolve().parent.parent
    art = root / "artifacts"
    art.mkdir(parents=True, exist_ok=True)
    up_path = art / "upstream_pin.json"
    core_path = art / "constellation_core_pin.json"

    upstream_pin, core_pin = build_pins(root)
    if ns.verify:
        disk_up = json.loads(up_path.read_text(encoding="utf-8"))
        disk_core = json.loads(core_path.read_text(encoding="utf-8"))
        assert disk_up == upstream_pin, "upstream_pin.json drift detected!"
        assert disk_core == core_pin, "constellation_core_pin.json drift detected!"
        print(
            json.dumps(
                {
                    "verified": True,
                    "upstream_sha": upstream_pin["commit_sha"],
                    "crate_version": upstream_pin["crate_version"],
                    "license": upstream_pin["license"],
                    "pinned_files": len(upstream_pin["files"]),
                    "core_sha": core_pin["sha256"],
                },
                indent=2,
            )
        )
        return 0

    up_path.write_text(json.dumps(upstream_pin, indent=2) + "\n", encoding="utf-8", newline="\n")
    core_path.write_text(json.dumps(core_pin, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(
        json.dumps(
            {
                "written": True,
                "upstream_sha": upstream_pin["commit_sha"],
                "crate_version": upstream_pin["crate_version"],
                "license": upstream_pin["license"],
                "pinned_files": len(upstream_pin["files"]),
                "core_sha": core_pin["sha256"],
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
