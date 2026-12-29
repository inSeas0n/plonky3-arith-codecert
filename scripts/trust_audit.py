#!/usr/bin/env python3
"""Day-0 ESC-02 & ESC-10 Hardened Dual-TCB Trust-Boundary Auditor for Plonky3ArithCodeCert.

Implements:
- Anti-Goodhart Dual-TCB accounting (`anti_goodhart_vendor_excluded = True`, Tier-1
  `SecuritySpec.lean <= 5.0%` of 4-strata project-owned LOC, plus dynamic BFS transitive
  Tier-1 import closure over project-owned imports excluding `Vendor.*`, plus 5-strata
  inclusive sum with `ConstellationCoreSingle.lean` v3.0.0).
- Zero-exemption Python `ast.parse` / `ast.walk` forbidden-call scanner catching direct
  builtins, `Import`/`ImportFrom` aliases, star-imports, fixed-point `Assign`/`AnnAssign`/
  `NamedExpr`/tuple-unpacking aliases, `importlib.import_module`, `getattr`, `ast.Subscript`
  lookups on `__builtins__`/`builtins`/`os`/`importlib`, and non-`False` `shell=` / `**kw` kwargs.
- Full interpolation-preserving Lean 4 lexer handling arbitrary `<ident>!"..."` openers
  (`s!"`, `m!"`, `f!"`, `panic!"`) with brace-depth nested-string tracking, `r#*"..."#*`
  raw strings, single/double-backtick Name literals, primed identifiers `s'`, nested
  `/- ... -/` block comments, and `@[...] axiom` / `;axiom` / `sorry` / `native_decide`.
- String-, raw-string-, and char-literal-aware multiline `re.DOTALL` Rust scanner enforcing
  `#![forbid(unsafe_code)]`.
- 25 hard-negative self-tests (`self-test` subcommand, binding `"ok"` directly to `passed == total`,
  invoking shared `scripts.run_cve_reintro.classify_reintro_result`).
"""

from __future__ import annotations

import argparse
import ast
import json
import os
import re
import sys
import tempfile
from collections import deque
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from scripts.run_cve_reintro import classify_reintro_result  # noqa: E402

SKIP_DIRS: frozenset[str] = frozenset(
    {
        ".git",
        ".lake",
        ".venv",
        "venv",
        "third_party",
        "target",
        "__pycache__",
        ".pytest_cache",
        ".ruff_cache",
        "node_modules",
        "neg",
    }
)

_LEAN_RAW_STR_START_RE = re.compile(r'r(#*)"')
_LEAN_INTERP_START_RE = re.compile(r'[A-Za-z_][A-Za-z0-9_]*!"')
_LEAN_CHAR_LITERAL_RE = re.compile(
    r"'(?:\\(?:u\{[0-9a-fA-F_]{1,6}\}|x[0-9a-fA-F]{2}|[0-7]{1,3}|[^\n])|[^'\\\n])'"
)
_LEAN_NAME_LITERAL_RE = re.compile(
    r"`{1,2}(?!`)[A-Za-z_][A-Za-z0-9_'?]*(?:\.[A-Za-z_][A-Za-z0-9_'?]*)*"
)
_LEAN_IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z_][A-Za-z0-9_.]*)\s*$")
_LEAN_HOLE_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("lean_sorry", re.compile(r"\b(?:sorry|sorryAx|admit)\b")),
    ("lean_native_decide", re.compile(r"\b(?:native_decide|ofReduceBool|trustCompiler)\b")),
    ("lean_implemented_by", re.compile(r"\bimplemented_by\b")),
    ("lean_axiom", re.compile(r"(?:^|[\s;\]])axiom\b")),
    ("lean_extern_or_export", re.compile(r"@\[[^\]]*\b(?:extern|export)\b[^\]]*\]")),
    ("lean_unsafe", re.compile(r"\bunsafe\b")),
)

_RUST_CHAR_LITERAL_RE = re.compile(
    r"'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F_]{1,6}\}|[^\n\r])|[^'\\\n\r])'"
)
_RUST_RAW_START_RE = re.compile(r'b?r(#*)"')
_RUST_FORBID_UNSAFE_RE = re.compile(r"#!\[\s*forbid\s*\(\s*unsafe_code\s*\)\s*\]")
_RUST_UNSAFE_RE = re.compile(
    r"\bunsafe\s*(?:\{|(?:async\s+|const\s+)?fn\b|(?:auto\s+)?trait\b|impl\b|extern\b)"
    r"|#\[\s*unsafe\s*\("
    r'|\bextern\s+"[^"]*"',
    re.DOTALL,
)

_PY_FORBIDDEN_DIRECT_NAMES: frozenset[str] = frozenset({"eval", "exec", "compile", "__import__"})
_PY_FORBIDDEN_ATTR_CALLS: frozenset[tuple[str, str]] = frozenset(
    {
        ("os", "system"),
        ("os", "popen"),
        ("builtins", "eval"),
        ("builtins", "exec"),
        ("builtins", "compile"),
        ("builtins", "__import__"),
        ("importlib", "import_module"),
    }
)
_PY_FORBIDDEN_DYNAMIC_ATTRS: frozenset[str] = frozenset(
    {"eval", "exec", "compile", "__import__", "system", "popen", "import_module"}
)
_PY_FORBIDDEN_MODULES: frozenset[str] = frozenset({"ctypes", "cffi"})


def strip_lean_preserving_interpolations(text: str) -> list[tuple[int, str]]:
    """Return 1-indexed `(line_no, code_line)` with comments, plain strings, raw strings
    `r#*"..."#*`, char literals, and quoted Name literals (`foo, ``sorryAx) blanked,
    while preserving executable expressions inside interpolated strings (`s!"`, `m!"`, `f!"`, etc.)
    including nested inner strings such as `s!"{"--"} {sorry}"`."""
    out: list[tuple[int, str]] = []
    block_depth = 0
    raw_str_hashes: int | None = None
    str_stack: list[list[Any]] = []

    for idx, raw in enumerate(text.splitlines(), start=1):
        buf: list[str] = []
        i = 0
        n = len(raw)
        while i < n:
            ch = raw[i]
            nxt = raw[i + 1] if i + 1 < n else ""

            if block_depth > 0:
                if ch == "/" and nxt == "-":
                    block_depth += 1
                    i += 2
                    continue
                if ch == "-" and nxt == "/":
                    block_depth -= 1
                    i += 2
                    continue
                i += 1
                continue

            if raw_str_hashes is not None:
                close_seq = '"' + ("#" * raw_str_hashes)
                if raw.startswith(close_seq, i):
                    buf.append(close_seq)
                    i += len(close_seq)
                    raw_str_hashes = None
                else:
                    buf.append(" ")
                    i += 1
                continue

            if str_stack and str_stack[-1][1] == 0:
                kind = str_stack[-1][0]
                if ch == "\\" and i + 1 < n:
                    buf.append("  ")
                    i += 2
                    continue
                if kind == "interp" and ch == "{":
                    str_stack[-1][1] = 1
                    buf.append("{")
                    i += 1
                    continue
                if ch == '"':
                    str_stack.pop()
                    buf.append('"')
                else:
                    buf.append(" ")
                i += 1
                continue

            if ch == "-" and nxt == "-":
                break
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
                continue
            if str_stack and str_stack[-1][1] > 0:
                if ch == "{":
                    str_stack[-1][1] += 1
                    buf.append("{")
                    i += 1
                    continue
                if ch == "}":
                    str_stack[-1][1] -= 1
                    buf.append("}")
                    i += 1
                    continue

            if i == 0 or not (raw[i - 1].isalnum() or raw[i - 1] in "_'"):
                im = _LEAN_INTERP_START_RE.match(raw, i)
                if im is not None:
                    str_stack.append(["interp", 0])
                    buf.append(im.group(0))
                    i = im.end()
                    continue

            if ch == "r" and (i == 0 or not (raw[i - 1].isalnum() or raw[i - 1] in "_'")):
                rm = _LEAN_RAW_STR_START_RE.match(raw, i)
                if rm is not None:
                    raw_str_hashes = len(rm.group(1))
                    buf.append(rm.group(0))
                    i = rm.end()
                    continue

            if ch == "`" and (i == 0 or raw[i - 1] != "`"):
                nm = _LEAN_NAME_LITERAL_RE.match(raw, i)
                if nm is not None:
                    buf.append(" " * (nm.end() - i))
                    i = nm.end()
                    continue

            if ch == "'" and (i == 0 or not (raw[i - 1].isalnum() or raw[i - 1] in "_'")):
                cm = _LEAN_CHAR_LITERAL_RE.match(raw, i)
                if cm is not None:
                    buf.append(" " * (cm.end() - i))
                    i = cm.end()
                    continue

            if ch == '"':
                str_stack.append(["plain", 0])
                buf.append('"')
                i += 1
                continue

            buf.append(ch)
            i += 1
        out.append((idx, "".join(buf)))
    return out


def scan_lean_holes(text: str) -> list[dict[str, Any]]:
    hits: list[dict[str, Any]] = []
    for line_no, code in strip_lean_preserving_interpolations(text):
        for kind, pat in _LEAN_HOLE_PATTERNS:
            if pat.search(code):
                hits.append({"line": line_no, "kind": kind, "snippet": code.strip()[:120]})
    return hits


def count_lean_loc(text: str) -> int:
    return sum(1 for _, code in strip_lean_preserving_interpolations(text) if code.strip())


def extract_lean_imports(text: str) -> list[str]:
    mods: list[str] = []
    for _, code in strip_lean_preserving_interpolations(text):
        m = _LEAN_IMPORT_RE.match(code)
        if m:
            mods.append(m.group(1))
    return mods


def strip_rust_comments_and_mask_literals(text: str, *, mask_strings: bool = True) -> str:
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_line = False
    in_str = False
    raw_hashes: int | None = None

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        if in_line:
            if ch == "\n":
                in_line = False
                out.append("\n")
            i += 1
            continue
        if block_depth > 0:
            if ch == "/" and nxt == "*":
                block_depth += 1
                i += 2
                continue
            if ch == "*" and nxt == "/":
                block_depth -= 1
                i += 2
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue
        if raw_hashes is not None:
            close_seq = '"' + ("#" * raw_hashes)
            if text.startswith(close_seq, i):
                out.append(close_seq if not mask_strings else '"')
                i += len(close_seq)
                raw_hashes = None
            else:
                out.append("\n" if ch == "\n" else (" " if mask_strings else ch))
                i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                out.append("  " if mask_strings else text[i : i + 2])
                i += 2
                continue
            if ch == '"':
                in_str = False
                out.append('"')
            else:
                out.append("\n" if ch == "\n" else (" " if mask_strings else ch))
            i += 1
            continue

        if ch == "/" and nxt == "/":
            in_line = True
            i += 2
            continue
        if ch == "/" and nxt == "*":
            block_depth = 1
            i += 2
            continue
        if ch in ("r", "b") and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_")):
            rm = _RUST_RAW_START_RE.match(text, i)
            if rm is not None:
                raw_hashes = len(rm.group(1))
                out.append('"' if mask_strings else rm.group(0))
                i = rm.end()
                continue
        if ch == "'":
            cm = _RUST_CHAR_LITERAL_RE.match(text, i)
            if cm is not None:
                out.append("' '" if mask_strings else cm.group(0))
                i = cm.end()
                continue
        if ch == '"':
            in_str = True
            out.append('"')
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def scan_rust_file(text: str) -> tuple[bool, list[dict[str, Any]], int]:
    masked = strip_rust_comments_and_mask_literals(text, mask_strings=True)
    has_forbid = bool(_RUST_FORBID_UNSAFE_RE.search(masked))
    hits: list[dict[str, Any]] = []
    for m in _RUST_UNSAFE_RE.finditer(masked):
        line_no = masked.count("\n", 0, m.start()) + 1
        snippet = m.group(0).replace("\n", " ").strip()[:120]
        hits.append({"line": line_no, "snippet": snippet})
    loc = sum(1 for line in masked.splitlines() if line.strip())
    return has_forbid, hits, loc


def _is_const_false(node: ast.AST) -> bool:
    return isinstance(node, ast.Constant) and node.value is False


def _resolve_forbidden_expr(
    val: ast.AST,
    module_aliases: dict[str, str],
    func_aliases: dict[str, str],
) -> str | None:
    if isinstance(val, ast.Name):
        if val.id in _PY_FORBIDDEN_DIRECT_NAMES:
            return val.id
        if val.id in func_aliases:
            return func_aliases[val.id]
    elif isinstance(val, ast.Attribute) and isinstance(val.value, ast.Name):
        mod_name = module_aliases.get(val.value.id, val.value.id)
        if (mod_name, val.attr) in _PY_FORBIDDEN_ATTR_CALLS:
            return f"{mod_name}.{val.attr}"
    return None


def _dict_has_non_false_shell(node: ast.Dict) -> bool:
    for k, v in zip(node.keys, node.values, strict=False):
        if isinstance(k, ast.Constant) and k.value == "shell" and not _is_const_false(v):
            return True
    return False


def scan_python_ast_forbidden(text: str) -> tuple[list[dict[str, Any]], int]:
    """Scan Python source strictly via `ast.parse` + `ast.walk` with fixed-point alias propagation."""
    tree = ast.parse(text)
    hits: list[dict[str, Any]] = []

    module_aliases: dict[str, str] = {}
    func_aliases: dict[str, str] = {}
    unsafe_kw_dicts: set[str] = set()

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                bound = alias.asname or root_mod
                module_aliases[bound] = root_mod
                if root_mod in _PY_FORBIDDEN_MODULES:
                    hits.append({"line": node.lineno, "kind": f"import:{root_mod}"})
        elif isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".")[0]
            if mod in _PY_FORBIDDEN_MODULES:
                hits.append({"line": node.lineno, "kind": f"from_import:{mod}"})
            for alias in node.names:
                if alias.name == "*" and mod in {"os", "builtins", "importlib"}:
                    hits.append({"line": node.lineno, "kind": f"star_import:{mod}"})
                    continue
                bound = alias.asname or alias.name
                if (mod, alias.name) in _PY_FORBIDDEN_ATTR_CALLS:
                    func_aliases[bound] = f"{mod}.{alias.name}"

    def _bind_pair(tgt: ast.AST, val: ast.AST) -> bool:
        changed = False
        if isinstance(tgt, ast.Name):
            if isinstance(val, ast.Dict) and _dict_has_non_false_shell(val):
                if tgt.id not in unsafe_kw_dicts:
                    unsafe_kw_dicts.add(tgt.id)
                    changed = True
            kind = _resolve_forbidden_expr(val, module_aliases, func_aliases)
            if kind is not None and func_aliases.get(tgt.id) != kind:
                func_aliases[tgt.id] = kind
                changed = True
        elif isinstance(tgt, (ast.Tuple, ast.List)) and isinstance(val, (ast.Tuple, ast.List)):
            for sub_t, sub_v in zip(tgt.elts, val.elts, strict=False):
                if _bind_pair(sub_t, sub_v):
                    changed = True
        return changed

    all_nodes = list(ast.walk(tree))
    for _ in range(8):
        progressed = False
        for node in all_nodes:
            if isinstance(node, ast.Assign):
                for tgt in node.targets:
                    if _bind_pair(tgt, node.value):
                        progressed = True
            elif isinstance(node, ast.AnnAssign) and node.value is not None:
                if _bind_pair(node.target, node.value):
                    progressed = True
            elif isinstance(node, ast.NamedExpr):
                if _bind_pair(node.target, node.value):
                    progressed = True
        if not progressed:
            break

    for node in all_nodes:
        if isinstance(node, ast.Subscript) and isinstance(node.value, ast.Name):
            base_mod = module_aliases.get(node.value.id, node.value.id)
            if base_mod in {"__builtins__", "builtins", "os", "importlib"} and isinstance(node.slice, ast.Constant):
                if isinstance(node.slice.value, str) and node.slice.value in _PY_FORBIDDEN_DYNAMIC_ATTRS:
                    hits.append({"line": node.lineno, "kind": f"subscript:{base_mod}[{node.slice.value}]"})
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name):
                if fn.id in _PY_FORBIDDEN_DIRECT_NAMES:
                    hits.append({"line": node.lineno, "kind": f"call:{fn.id}"})
                elif fn.id in func_aliases:
                    hits.append({"line": node.lineno, "kind": f"aliased_call:{func_aliases[fn.id]}"})
                elif fn.id == "getattr" and len(node.args) >= 2:
                    arg1 = node.args[1]
                    if isinstance(arg1, ast.Constant) and isinstance(arg1.value, str):
                        if arg1.value in _PY_FORBIDDEN_DYNAMIC_ATTRS:
                            hits.append({"line": node.lineno, "kind": f"getattr:{arg1.value}"})
            elif isinstance(fn, ast.NamedExpr):
                kind = _resolve_forbidden_expr(fn.value, module_aliases, func_aliases)
                if kind is not None:
                    hits.append({"line": node.lineno, "kind": f"walrus_call:{kind}"})
            elif isinstance(fn, ast.Attribute) and isinstance(fn.value, ast.Name):
                mod_name = module_aliases.get(fn.value.id, fn.value.id)
                if (mod_name, fn.attr) in _PY_FORBIDDEN_ATTR_CALLS:
                    hits.append({"line": node.lineno, "kind": f"attr_call:{mod_name}.{fn.attr}"})

            for kw in node.keywords:
                if kw.arg == "shell" and not _is_const_false(kw.value):
                    hits.append({"line": node.lineno, "kind": "kwarg:shell_non_false"})
                elif kw.arg is None and isinstance(kw.value, ast.Dict):
                    if _dict_has_non_false_shell(kw.value):
                        hits.append({"line": node.lineno, "kind": "kwarg_dict:shell_non_false"})
                elif kw.arg is None and isinstance(kw.value, ast.Name) and kw.value.id in unsafe_kw_dicts:
                    hits.append({"line": node.lineno, "kind": "kwarg_var_dict:shell_non_false"})

    docstring_lines: set[int] = set()
    for node in ast.walk(tree):
        if isinstance(node, (ast.Module, ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
            if node.body and isinstance(node.body[0], ast.Expr):
                val = node.body[0].value
                if isinstance(val, ast.Constant) and isinstance(val.value, str):
                    start_ln = node.body[0].lineno
                    end_ln = getattr(node.body[0], "end_lineno", start_ln) or start_ln
                    docstring_lines.update(range(start_ln, end_ln + 1))

    loc = 0
    for idx, line in enumerate(text.splitlines(), start=1):
        if idx in docstring_lines:
            continue
        st = line.strip()
        if st and not st.startswith("#"):
            loc += 1
    return hits, loc


def _lean_rel_to_module(rel: str) -> str | None:
    if not rel.startswith("lean/") or not rel.endswith(".lean"):
        return None
    inner = rel[len("lean/") : -len(".lean")]
    return inner.replace("/", ".")


def run_boundary_audit(repo_root: Path, *, tier1_cap_pct: float = 5.0) -> dict[str, Any]:
    repo = Path(repo_root).resolve()
    strata: dict[str, list[dict[str, Any]]] = {
        "stratum1_tier1_security_spec": [],
        "stratum2_tier2_models": [],
        "stratum3_disjoint_proofs": [],
        "stratum4_safe_host_code": [],
        "stratum5_vendored_canon": [],
    }
    lean_holes_found: dict[str, list[dict[str, Any]]] = {}
    rust_unsafe_found: dict[str, list[dict[str, Any]]] = {}
    rust_missing_forbid_unsafe: list[str] = []
    python_forbidden_calls_found: dict[str, list[dict[str, Any]]] = {}
    per_file: dict[str, dict[str, Any]] = {}
    lean_mod_loc: dict[str, int] = {}
    lean_mod_imports: dict[str, list[str]] = {}
    tier1_seed_mods: list[str] = []

    for dirpath, dirnames, filenames in os.walk(repo):
        dirnames[:] = sorted(d for d in dirnames if d not in SKIP_DIRS)
        base = Path(dirpath)
        for fname in sorted(filenames):
            p = base / fname
            rel = p.relative_to(repo).as_posix()
            suffix = p.suffix.lower()
            if suffix not in {".lean", ".rs", ".py"}:
                continue
            text = p.read_text(encoding="utf-8")

            if suffix == ".lean":
                loc = count_lean_loc(text)
                mod = _lean_rel_to_module(rel)
                if rel.startswith("lean/Vendor/"):
                    strata["stratum5_vendored_canon"].append({"path": rel, "loc": loc})
                    per_file[rel] = {"stratum": "stratum5_vendored_canon", "loc": loc}
                else:
                    if mod is not None:
                        lean_mod_loc[mod] = loc
                        lean_mod_imports[mod] = extract_lean_imports(text)
                    holes = scan_lean_holes(text)
                    if holes:
                        lean_holes_found[rel] = holes
                    if rel.endswith("/Spec/SecuritySpec.lean"):
                        strata["stratum1_tier1_security_spec"].append({"path": rel, "loc": loc})
                        per_file[rel] = {"stratum": "stratum1_tier1_security_spec", "loc": loc}
                        if mod is not None:
                            tier1_seed_mods.append(mod)
                    elif "/Spec/" in rel:
                        strata["stratum2_tier2_models"].append({"path": rel, "loc": loc})
                        per_file[rel] = {"stratum": "stratum2_tier2_models", "loc": loc}
                    else:
                        strata["stratum3_disjoint_proofs"].append({"path": rel, "loc": loc})
                        per_file[rel] = {"stratum": "stratum3_disjoint_proofs", "loc": loc}
            elif suffix == ".rs":
                has_forbid, uhits, loc = scan_rust_file(text)
                if not has_forbid:
                    rust_missing_forbid_unsafe.append(rel)
                if uhits:
                    rust_unsafe_found[rel] = uhits
                strata["stratum4_safe_host_code"].append({"path": rel, "loc": loc})
                per_file[rel] = {"stratum": "stratum4_safe_host_code", "loc": loc}
            elif suffix == ".py":
                phits, loc = scan_python_ast_forbidden(text)
                if phits:
                    python_forbidden_calls_found[rel] = phits
                strata["stratum4_safe_host_code"].append({"path": rel, "loc": loc})
                per_file[rel] = {"stratum": "stratum4_safe_host_code", "loc": loc}

    visited: set[str] = set()
    q: deque[str] = deque(tier1_seed_mods)
    while q:
        cur = q.popleft()
        if cur in visited or cur.startswith("Vendor.") or cur not in lean_mod_loc:
            continue
        visited.add(cur)
        for imp in lean_mod_imports.get(cur, []):
            if not imp.startswith("Vendor.") and imp in lean_mod_loc and imp not in visited:
                q.append(imp)
    transitive_tier1_mods = sorted(visited)
    transitive_tier1_loc = sum(lean_mod_loc[m] for m in transitive_tier1_mods)

    s1 = sum(x["loc"] for x in strata["stratum1_tier1_security_spec"])
    s2 = sum(x["loc"] for x in strata["stratum2_tier2_models"])
    s3 = sum(x["loc"] for x in strata["stratum3_disjoint_proofs"])
    s4 = sum(x["loc"] for x in strata["stratum4_safe_host_code"])
    s5 = sum(x["loc"] for x in strata["stratum5_vendored_canon"])

    owned_total = s1 + s2 + s3 + s4
    five_total = owned_total + s5
    tier1_pct_owned = round((100.0 * s1 / owned_total), 4) if owned_total > 0 else 100.0
    tier1_pct_five = round((100.0 * s1 / five_total), 4) if five_total > 0 else 100.0
    transitive_tier1_pct = round((100.0 * transitive_tier1_loc / owned_total), 4) if owned_total > 0 else 100.0

    verified_lean_loc = s2 + s3
    disjoint_proof_lean_loc = verified_lean_loc - s2

    ok = (
        s1 > 0
        and owned_total > 0
        and tier1_pct_owned <= tier1_cap_pct
        and transitive_tier1_pct <= tier1_cap_pct
        and not lean_holes_found
        and not rust_unsafe_found
        and not rust_missing_forbid_unsafe
        and not python_forbidden_calls_found
    )

    return {
        "schema_version": "anti-goodhart-dual-tcb-v1",
        "anti_goodhart_vendor_excluded": True,
        "tier1_cap_pct": tier1_cap_pct,
        "ok": ok,
        "tier1_spec_loc": s1,
        "project_owned_loc": owned_total,
        "full_repo_loc": five_total,
        "verified_lean_loc": verified_lean_loc,
        "tier2_model_loc": s2,
        "disjoint_proof_lean_loc": disjoint_proof_lean_loc,
        "beta_audit": round(s1 / owned_total, 6) if owned_total > 0 else 1.0,
        "four_strata_project_owned": {
            "stratum1_tier1_security_spec_loc": s1,
            "stratum2_tier2_models_loc": s2,
            "stratum3_disjoint_proofs_loc": s3,
            "stratum4_safe_host_code_loc": s4,
            "project_owned_total_loc": owned_total,
            "tier1_pct_project_owned": tier1_pct_owned,
            "transitive_tier1_closure_modules": transitive_tier1_mods,
            "transitive_tier1_closure_loc": transitive_tier1_loc,
            "transitive_tier1_pct_project_owned": transitive_tier1_pct,
            "partition_sum_exact": (s1 + s2 + s3 + s4 == owned_total),
        },
        "strata_4_project_owned": {
            "tier1_percent": tier1_pct_owned,
            "transitive_tier1_percent": transitive_tier1_pct,
            "project_owned_total_loc": owned_total,
        },
        "five_strata_repo_sum": {
            "stratum5_vendored_canon_loc": s5,
            "five_strata_total_loc": five_total,
            "tier1_pct_five_strata": tier1_pct_five,
        },
        "security_scans": {
            "lean_holes_found": lean_holes_found,
            "rust_unsafe_found": rust_unsafe_found,
            "rust_missing_forbid_unsafe": rust_missing_forbid_unsafe,
            "python_forbidden_calls_found": python_forbidden_calls_found,
        },
        "files_by_stratum": {k: len(v) for k, v in strata.items()},
        "strata": strata,
        "per_file": per_file,
    }


def run_self_tests() -> dict[str, Any]:
    cases: list[tuple[str, bool]] = []

    def check(name: str, cond: bool) -> None:
        cases.append((name, bool(cond)))

    check(
        "reject_lean_sorry_after_s_interp_string",
        len(scan_lean_holes('def bad : String := s!"{sorry}"\n')) >= 1,
    )
    check(
        "reject_lean_sorry_after_m_interp_string",
        len(scan_lean_holes('def bad : String := m!"{sorry}"\n')) >= 1,
    )
    check(
        "reject_lean_sorry_after_f_interp_string",
        len(scan_lean_holes('def bad := f!"hi {(sorry : Nat)}"\n')) >= 1,
    )
    check(
        "reject_lean_sorry_after_nested_dash_dash_interp",
        len(scan_lean_holes('def bad : String := s!"{"--"} {sorry}"\n')) >= 1,
    )
    check(
        "reject_lean_sorry_after_raw_string_backslash",
        len(scan_lean_holes('def s := r#"\\"#\ndef bad : Nat := sorry\n')) >= 1,
    )
    check(
        "reject_lean_sorry_after_raw_string_dash_dash",
        len(scan_lean_holes('def bad := r#"a" -- "# ++ sorry\n')) >= 1,
    )
    check(
        "allow_lean_double_backtick_name_literal",
        len(scan_lean_holes("def sym := ``sorryAx\n")) == 0,
    )
    check(
        "reject_lean_sorry_after_dash_dash_string_same_line",
        len(scan_lean_holes('def bad : String := "https://example.com -- not a comment" ++ sorry\n')) >= 1,
    )
    check(
        "reject_lean_sorry_after_quote_char_literal",
        len(scan_lean_holes("def c := '\"'; def bad := sorry\n")) >= 1,
    )
    check(
        "reject_lean_hole_after_primed_ident_and_semicolon_axiom",
        len(scan_lean_holes("theorem foo (s s' : Nat) : s = s := rfl\ndef x := 1;axiom evil : False\n")) >= 1,
    )

    _, hits_r1, _ = scan_rust_file('#![forbid(unsafe_code)]\nfn f() { let _ = "/*"; unsafe { } }\n')
    check("reject_rust_unsafe_after_slash_star_string_literal", len(hits_r1) >= 1)

    _, hits_r2, _ = scan_rust_file("#![forbid(unsafe_code)]\nfn f() { let _ = '\"'; unsafe { } }\n")
    check("reject_rust_unsafe_after_quote_char_literal", len(hits_r2) >= 1)

    forbid_r3, _, _ = scan_rust_file('fn f() { let _ = "#![forbid(unsafe_code)]"; }\n')
    check("reject_rust_string_spoofed_forbid_unsafe", not forbid_r3)

    forbid_r4, _, _ = scan_rust_file("// #![forbid(unsafe_code)]\nfn f() {}\n")
    check("reject_rust_comment_spoofed_forbid_unsafe", not forbid_r4)

    hits_p1, _ = scan_python_ast_forbidden('e = eval\ne(\n    "1 + 1"\n)\n')
    check("reject_python_ast_eval_alias_and_multiline", len(hits_p1) >= 1)

    hits_p2, _ = scan_python_ast_forbidden('import os\ngetattr(os, "system")("id")\n')
    check("reject_python_ast_getattr_system", len(hits_p2) >= 1)

    hits_p3, _ = scan_python_ast_forbidden('f = __builtins__["eval"]\nimport subprocess\nsubprocess.run("ls", shell=True)\n')
    check("reject_python_ast_subscript_and_shell_true", len(hits_p3) >= 2)

    hits_p4, _ = scan_python_ast_forbidden('msg = "eval(1 + 1) and os.system(\'ls\')"\n')
    check("allow_python_eval_inside_string_literal", len(hits_p4) == 0)

    with tempfile.TemporaryDirectory(prefix="tcb_goodhart_") as td:
        tmp = Path(td)
        (tmp / "lean" / "Pkg" / "Spec").mkdir(parents=True)
        (tmp / "lean" / "Pkg" / "Proofs").mkdir(parents=True)
        (tmp / "lean" / "Vendor").mkdir(parents=True)
        (tmp / "lean" / "Pkg" / "Spec" / "SecuritySpec.lean").write_text(
            "\n".join(f"def p{i} : Prop := True" for i in range(10)) + "\n", encoding="utf-8"
        )
        (tmp / "lean" / "Pkg" / "Proofs" / "P.lean").write_text(
            "\n".join(f"theorem t{i} : True := trivial" for i in range(90)) + "\n", encoding="utf-8"
        )
        (tmp / "lean" / "Vendor" / "ConstellationCoreSingle.lean").write_text(
            "\n".join(f"def v{i} : Nat := {i}" for i in range(500)) + "\n", encoding="utf-8"
        )
        rep = run_boundary_audit(tmp)
        check(
            "anti_goodhart_vendor_excluded",
            (not rep["ok"])
            and rep["anti_goodhart_vendor_excluded"] is True
            and rep["four_strata_project_owned"]["tier1_pct_project_owned"] == 10.0
            and rep["five_strata_repo_sum"]["tier1_pct_five_strata"] < 5.0,
        )

    with tempfile.TemporaryDirectory(prefix="tcb_bfs_") as td:
        tmp = Path(td)
        (tmp / "lean" / "Pkg" / "Spec").mkdir(parents=True)
        (tmp / "lean" / "Pkg" / "Proofs").mkdir(parents=True)
        (tmp / "lean" / "Pkg" / "Spec" / "SecuritySpec.lean").write_text(
            "import Pkg.Spec.HiddenBig\ndef p0 : Prop := True\n", encoding="utf-8"
        )
        (tmp / "lean" / "Pkg" / "Spec" / "HiddenBig.lean").write_text(
            "\n".join(f"def h{i} : Nat := {i}" for i in range(20)) + "\n", encoding="utf-8"
        )
        (tmp / "lean" / "Pkg" / "Proofs" / "P.lean").write_text(
            "\n".join(f"theorem t{i} : True := trivial" for i in range(100)) + "\n", encoding="utf-8"
        )
        rep_bfs = run_boundary_audit(tmp)
        check(
            "reject_tier1_transitive_import_closure_breach",
            (not rep_bfs["ok"])
            and rep_bfs["four_strata_project_owned"]["tier1_pct_project_owned"] <= 5.0
            and rep_bfs["four_strata_project_owned"]["transitive_tier1_pct_project_owned"] > 5.0,
        )

    v_rc0, caught_rc0, _ = classify_reintro_result(
        0, "WITNESS_M1_MERSENNE31_NONCANONICAL_P", "WITNESS_M1_MERSENNE31_NONCANONICAL_P"
    )
    check("reject_silent_pass_mirage_rc0", v_rc0 == "FAIL_SILENT_PASS_MIRAGE" and not caught_rc0)

    v_ce, caught_ce, _ = classify_reintro_result(
        101,
        "error[E0425]: could not compile WITNESS_M1_MERSENNE31_NONCANONICAL_P",
        "WITNESS_M1_MERSENNE31_NONCANONICAL_P",
    )
    check("reject_compile_error_spoofing_witness", v_ce == "FAIL_COMPILE_ERROR_NOT_WITNESS" and not caught_ce)

    _, hits_r5, _ = scan_rust_file(
        "#![forbid(unsafe_code)]\nfn f() {\n    unsafe\n    {\n    }\n}\nunsafe auto trait T {}\n"
    )
    check("reject_rust_multiline_unsafe_and_auto_trait", len(hits_r5) >= 2)

    hits_p5, _ = scan_python_ast_forbidden(
        'e: object = eval\na, _ = e, 1\nb = a\nb("1")\n(w := eval)("2")\n'
    )
    check("reject_python_ast_annassign_tuple_chained_walrus", len(hits_p5) >= 2)

    hits_p6, _ = scan_python_ast_forbidden(
        'import importlib, subprocess\nimportlib.import_module("os")\nkw = {"shell": True}\nsubprocess.run("ls", **kw)\n'
    )
    check("reject_python_ast_importlib_and_kw_dict_shell", len(hits_p6) >= 2)

    passed_count = sum(1 for _, ok in cases if ok)
    all_passed = passed_count == len(cases)
    return {
        "schema_version": "plonky3-arith-trust-selftest-v1",
        "ok": all_passed,
        "passed": passed_count,
        "total": len(cases),
        "cases": [{"name": name, "ok": ok} for name, ok in cases],
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Hardened Dual-TCB auditor for Plonky3ArithCodeCert.")
    parser.add_argument("cmd", nargs="?", default="boundary", choices=["boundary", "self-test"])
    parser.add_argument("--repo", default="", help="Repository root override.")
    parser.add_argument("--self-test", action="store_true", help="Alias for self-test subcommand.")
    parser.add_argument("--write", default="", help="Optional output JSON path.")
    parser.add_argument("--pretty", action="store_true", help="Pretty-print JSON output.")
    ns = parser.parse_args(argv)

    if ns.self_test or ns.cmd == "self-test":
        res = run_self_tests()
        rendered = json.dumps(res, indent=2) + "\n"
        if ns.write:
            Path(ns.write).write_text(rendered, encoding="utf-8", newline="\n")
        else:
            sys.stdout.write(rendered)
        return 0 if res["ok"] else 1

    repo = Path(ns.repo).resolve() if ns.repo else REPO_ROOT
    rep = run_boundary_audit(repo)
    rendered = (json.dumps(rep, indent=2) if ns.pretty or ns.write else json.dumps(rep)) + "\n"
    if ns.write:
        out_p = Path(ns.write)
        if not out_p.is_absolute():
            out_p = repo / out_p
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(rendered, encoding="utf-8", newline="\n")
    else:
        sys.stdout.write(rendered)
    return 0 if rep["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
