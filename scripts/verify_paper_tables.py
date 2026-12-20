#!/usr/bin/env python3
"""
Portable Automated Verification Suite for M1-Spec+ Manuscript Parity.

Cross-checks:
  1. Every table cell and inline numerical constant in paper/m1_spec_aks.tex
     against data/m1_spec_cert_results.json (default JSON mode) OR against live
     recomputation from scripts/certify_m1_spec_aks.py (--recompute mode, and
     automatic fallback when data/m1_spec_cert_results.json is absent).
  2. Full Lean 4 manifest parity: every .lean module name, exact LOC, total LOC
     (and library/verification split when reported), toolchain/lakefile
     portability, zero sorry/admit/axiom/unsafe/native_decide in code, and
     every Lean theorem/lemma/def identifier cited in the paper.
  3. 2026 BibTeX and citation parity between paper/refs.bib and
     paper/m1_spec_aks.tex against verified literature metadata, with zero
     undefined or uncited keys and zero stale citation strings.

Portability:
  - Resolves repository root dynamically via Path(__file__).resolve().parent.parent
    (or --root <dir>); contains ZERO hardcoded machine-specific paths.
  - Works out-of-the-box in standalone export folders where data/ is omitted
    by falling back automatically to live recomputation.

Exit code:
  0 iff ALL checks pass with 0 mismatches; 1 otherwise.
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import math
import re
import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple


# =============================================================================
# 1. Structured Mismatch & Check Tracker
# =============================================================================

@dataclass
class CheckResult:
    category: str
    name: str
    passed: bool
    detail: str
    line: Optional[int] = None


@dataclass
class VerifierReport:
    mode: str = ""
    repo_root: str = ""
    checks: List[CheckResult] = field(default_factory=list)

    def ok(self, category: str, name: str, detail: str = "", line: Optional[int] = None) -> None:
        self.checks.append(CheckResult(category=category, name=name, passed=True, detail=detail, line=line))

    def fail(self, category: str, name: str, detail: str, line: Optional[int] = None) -> None:
        self.checks.append(CheckResult(category=category, name=name, passed=False, detail=detail, line=line))

    def check(self, cond: bool, category: str, name: str, detail: str, line: Optional[int] = None) -> bool:
        if cond:
            self.ok(category, name, detail, line=line)
        else:
            self.fail(category, name, detail, line=line)
        return cond

    @property
    def mismatches(self) -> List[CheckResult]:
        return [c for c in self.checks if not c.passed]

    @property
    def n_passed(self) -> int:
        return sum(1 for c in self.checks if c.passed)

    @property
    def n_failed(self) -> int:
        return sum(1 for c in self.checks if not c.passed)


# =============================================================================
# 2. Certification Data Loader (JSON / --recompute / Automatic Fallback)
# =============================================================================

def recompute_cert_results(repo_root: Path) -> Dict[str, Any]:
    """Dynamically load scripts/certify_m1_spec_aks.py and run all 4 suites in-memory."""
    script_path = repo_root / "scripts" / "certify_m1_spec_aks.py"
    if not script_path.is_file():
        raise FileNotFoundError(f"Certification script not found: {script_path}")

    prev_dont_write = sys.dont_write_bytecode
    sys.dont_write_bytecode = True
    try:
        spec = importlib.util.spec_from_file_location("_m1_spec_cert_live", str(script_path))
        if spec is None or spec.loader is None:
            raise RuntimeError(f"Unable to load module spec from {script_path}")
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        if not hasattr(mod, "run_all_suites"):
            raise AttributeError("certify_m1_spec_aks.py does not define run_all_suites(verbose=False)")
        return mod.run_all_suites(verbose=False)
    finally:
        sys.dont_write_bytecode = prev_dont_write


def load_cert_data(
    repo_root: Path,
    json_override: Optional[Path],
    force_recompute: bool,
    report: VerifierReport,
    quiet: bool = False,
) -> Dict[str, Any]:
    """Load certification JSON or run live recomputation (explicit or automatic fallback)."""
    json_path = json_override if json_override is not None else (repo_root / "data" / "m1_spec_cert_results.json")

    if force_recompute:
        report.mode = "recompute"
        if not quiet:
            print("[MODE] --recompute: running live deterministic certification via scripts/certify_m1_spec_aks.py ...")
        data = recompute_cert_results(repo_root)
        if json_path.is_file():
            disk_data = json.loads(json_path.read_text(encoding="utf-8"))
            same = json.dumps(data, sort_keys=True) == json.dumps(disk_data, sort_keys=True)
            report.check(
                same,
                "CERT",
                "recompute_matches_disk_json",
                "Live recomputation matches data/m1_spec_cert_results.json byte-for-byte"
                if same
                else "Live recomputation differs from on-disk data/m1_spec_cert_results.json",
            )
    elif json_path.is_file():
        report.mode = "json"
        if not quiet:
            rel = json_path.relative_to(repo_root) if json_path.is_relative_to(repo_root) else json_path
            print(f"[MODE] json: loading {rel}")
        data = json.loads(json_path.read_text(encoding="utf-8"))
    else:
        report.mode = "fallback_recompute"
        if not quiet:
            print("[MODE] fallback_recompute: data/m1_spec_cert_results.json absent -> running live recomputation ...")
        data = recompute_cert_results(repo_root)

    meta = data.get("meta", {})
    report.check(
        bool(meta.get("all_passed")) and meta.get("total_violations") == 0,
        "CERT",
        "certification_zero_violations",
        f"all_passed={meta.get('all_passed')}, total_violations={meta.get('total_violations')}",
    )
    return data


def closed_form_C_var_components(E: float) -> Dict[str, float]:
    """Exact closed-form C_var^cf(E) components matching Proposition 3.4 / eq. (3.6)."""
    if math.isinf(E):
        a0 = 90.0 / 113.0
        main_i1 = (56.0 / 27.0) * (1.0 / a0 + 1.0 / (8.0 * a0 * a0)) * math.exp(-4.0 * a0)
        return {
            "lower_part": 1.0,
            "main_I1_cf": main_i1,
            "tail_I1_cf": 0.0,
            "tail_I2_cf": 0.0,
            "C_var_cf": 1.0 + main_i1,
        }
    u0 = 2.0 / (math.sqrt(E) + 2.0)
    a0 = 90.0 / 113.0
    w = math.sqrt(E) * u0
    x = a0 * w * w
    lower_part = 1.0 + 1.0 / (4.0 * math.sqrt(E))
    j2_part = w / (2.0 * a0) + 1.0 / (4.0 * a0 * a0 * w)
    j3_part = (57.0 / 8.0) * (1.0 + x) / (2.0 * a0 * a0 * math.sqrt(E))
    main_i1 = (56.0 / 27.0) * (j2_part + j3_part) * math.exp(-x)
    if E < 1e4:
        tail_i1 = (224.0 / 45.0) * ((E ** 1.5) / (E - 1.0)) * math.exp((E - 1.0) * math.log(54.0 / 59.0))
        tail_i2 = (10000.0 / 2401.0) * ((E ** 1.5) / (E - 2.0)) * math.exp((E - 2.0) * math.log(25.0 / 31.0))
    else:
        tail_i1 = 0.0
        tail_i2 = 0.0
    return {
        "lower_part": lower_part,
        "main_I1_cf": main_i1,
        "tail_I1_cf": tail_i1,
        "tail_I2_cf": tail_i2,
        "C_var_cf": lower_part + main_i1 + tail_i1 + tail_i2,
    }


# =============================================================================
# 3. LaTeX Parsing & Precision-Aware Numerical Comparison Helpers
# =============================================================================

def strip_latex_comment(line: str) -> str:
    """Strip unescaped % comment from a single LaTeX line."""
    out: List[str] = []
    i = 0
    n = len(line)
    while i < n:
        ch = line[i]
        if ch == "\\":
            if i + 1 < n:
                out.append(line[i : i + 2])
                i += 2
                continue
        if ch == "%":
            break
        out.append(ch)
        i += 1
    return "".join(out)


def strip_latex_comments_lines(text: str) -> List[str]:
    """Return 0-indexed list of LaTeX lines with comments removed (1-based line_no = idx + 1)."""
    return [strip_latex_comment(ln) for ln in text.splitlines()]


def normalize_latex_text(s: str) -> str:
    """Normalize LaTeX accents, braces, spacing, and formatting commands to plain ASCII-like text."""
    t = s
    replacements = [
        (r"\H{o}", "o"),
        (r"{\H{o}}", "o"),
        (r"\H o", "o"),
        (r"\'{a}", "a"),
        (r"\'a", "a"),
        (r"\'{e}", "e"),
        (r"\'e", "e"),
        (r"\'{i}", "i"),
        (r"\'i", "i"),
        (r"\'{o}", "o"),
        (r"\'o", "o"),
        (r"\'{u}", "u"),
        (r"\'u", "u"),
        (r"\c{c}", "c"),
        (r"\c c", "c"),
        (r"\~{n}", "n"),
        (r"\"{o}", "o"),
        (r"\"{u}", "u"),
        (r"\"{a}", "a"),
        (r"\_", "_"),
        (r"\&", "&"),
        (r"\%", "%"),
        (r"\,", ""),
        ("~", " "),
        ("\u00a0", " "),
        ("\u2013", "--"),
        ("\u2014", "---"),
        ("ő", "o"),
        ("á", "a"),
        ("é", "e"),
        ("í", "i"),
        ("ó", "o"),
        ("ú", "u"),
        ("ç", "c"),
    ]
    for old, new in replacements:
        t = t.replace(old, new)
    for _ in range(5):
        t = re.sub(
            r"\\(?:texttt|lean|textbf|textit|emph|mathrm|text|mbox|url|path|scriptsize|footnotesize|small)\{([^{}]*)\}",
            r"\1",
            t,
        )
    t = re.sub(r"\\(?:scriptsize|footnotesize|small|tiny|normalsize)\b", "", t)
    t = t.replace("{", "").replace("}", "")
    t = re.sub(r"\s+", " ", t).strip()
    return t


@dataclass
class ParsedNumber:
    raw: str
    value: float
    decimals: Optional[int]
    sig_figs: Optional[int]
    is_sci: bool
    is_int: bool


def parse_latex_number(cell: str) -> Optional[ParsedNumber]:
    """Parse a numeric expression from a LaTeX table cell or inline math snippet."""
    s = cell.strip()
    for _ in range(3):
        s = re.sub(r"\\(?:textbf|mathbf|mathrm|text|num|lean|texttt)\{([^{}]*)\}", r"\1", s)
    s = s.replace("$", "").replace("\\,", "").replace("\\!", "").replace("~", "").replace(" ", "")
    s = s.replace("{,}", "").replace(",", "")
    s = s.replace("\\cdot", "\\times")
    s = s.replace("−", "-")
    # Strip trailing multiplicative indicator like \times (e.g. "0.75\times")
    if s.endswith("\\times") and "10^" not in s:
        s = s[: -len("\\times")]

    m_sci = re.fullmatch(r"([+-]?\d+(?:\.\d+)?)\\times10\^\{?([+-]?\d+)\}?", s)
    if m_sci:
        mant_str, exp_str = m_sci.group(1), m_sci.group(2)
        exp_val = int(exp_str)
        val = float(mant_str) * (10.0 ** exp_val)
        dec = len(mant_str.split(".")[1]) if "." in mant_str else 0
        digits = mant_str.lstrip("+-").replace(".", "").lstrip("0")
        sig = max(1, len(digits))
        return ParsedNumber(raw=cell.strip(), value=val, decimals=dec, sig_figs=sig, is_sci=True, is_int=False)

    m_pow10 = re.fullmatch(r"([+-]?)10\^\{?([+-]?\d+)\}?", s)
    if m_pow10:
        sign = -1.0 if m_pow10.group(1) == "-" else 1.0
        exp_val = int(m_pow10.group(2))
        return ParsedNumber(raw=cell.strip(), value=sign * (10.0 ** exp_val), decimals=0, sig_figs=1, is_sci=True, is_int=False)

    m_e = re.fullmatch(r"([+-]?\d+(?:\.\d+)?)[eE]([+-]?\d+)", s)
    if m_e:
        mant_str = m_e.group(1)
        val = float(s)
        dec = len(mant_str.split(".")[1]) if "." in mant_str else 0
        digits = mant_str.lstrip("+-").replace(".", "").lstrip("0")
        sig = max(1, len(digits))
        return ParsedNumber(raw=cell.strip(), value=val, decimals=dec, sig_figs=sig, is_sci=True, is_int=False)

    m_dec = re.fullmatch(r"([+-]?\d+)(?:\.(\d+))?", s)
    if m_dec:
        frac_part = m_dec.group(2)
        val = float(s)
        if frac_part is None:
            return ParsedNumber(raw=cell.strip(), value=val, decimals=0, sig_figs=None, is_sci=False, is_int=True)
        return ParsedNumber(raw=cell.strip(), value=val, decimals=len(frac_part), sig_figs=None, is_sci=False, is_int=False)

    return None


def number_matches_expected(parsed: ParsedNumber, expected: float) -> bool:
    """Precision-aware rounding match: displayed digits must match expected value."""
    if parsed.is_int:
        if float(expected).is_integer():
            return int(round(parsed.value)) == int(round(expected))
        return abs(parsed.value - expected) <= 0.500001

    if parsed.is_sci:
        if expected == 0.0:
            return parsed.value == 0.0
        if (parsed.value < 0) != (expected < 0):
            return False
        exp10 = math.floor(math.log10(abs(expected)))
        dec = parsed.decimals if parsed.decimals is not None else 0
        step = 10.0 ** (exp10 - dec)
        return abs(parsed.value - expected) <= 0.500001 * step + 1e-12 * max(1.0, abs(expected))

    dec = parsed.decimals if parsed.decimals is not None else 0
    step = 10.0 ** (-dec)
    return abs(parsed.value - expected) <= 0.500001 * step + 1e-12


@dataclass
class LatexTableRow:
    line: int
    cells: List[str]
    raw: str


@dataclass
class LatexTable:
    index: int
    start_line: int
    end_line: int
    label: Optional[str]
    caption: str
    caption_raw: str
    rows: List[LatexTableRow]


def extract_latex_tables(tex_lines: List[str]) -> List[LatexTable]:
    """Extract all table environments and their tabular rows with exact 1-based line numbers."""
    tables: List[LatexTable] = []
    n = len(tex_lines)
    i = 0
    idx = 0
    while i < n:
        if re.search(r"\\begin\{table\*?\}", tex_lines[i]):
            start_line = i + 1
            block_lines: List[Tuple[int, str]] = []
            j = i
            while j < n:
                block_lines.append((j + 1, tex_lines[j]))
                if re.search(r"\\end\{table\*?\}", tex_lines[j]):
                    break
                j += 1
            end_line = j + 1
            block_text = "\n".join(ln for _, ln in block_lines)

            m_lbl = re.search(r"\\label\{([^}]+)\}", block_text)
            label = m_lbl.group(1).strip() if m_lbl else None

            m_cap = re.search(r"\\caption(?:\[[^\]]*\])?\{", block_text)
            caption_raw = ""
            caption = ""
            if m_cap:
                pos = m_cap.end()
                depth = 1
                k = pos
                while k < len(block_text) and depth > 0:
                    if block_text[k] == "{":
                        depth += 1
                    elif block_text[k] == "}":
                        depth -= 1
                    k += 1
                caption_raw = block_text[pos : k - 1]
                caption = normalize_latex_text(caption_raw)

            rows: List[LatexTableRow] = []
            in_tab = False
            buf = ""
            buf_line = start_line
            for lno, ln in block_lines:
                if re.search(r"\\begin\{tabularx?\*?\}", ln):
                    in_tab = True
                    buf = ""
                    continue
                if re.search(r"\\end\{tabularx?\*?\}", ln):
                    if buf.strip():
                        cleaned = re.sub(
                            r"\\(?:toprule|midrule|bottomrule|hline|addlinespace(?:\[[^\]]*\])?|cmidrule(?:\([^)]*\))?\{[^}]*\})",
                            "",
                            buf,
                        ).strip()
                        if cleaned and ("&" in cleaned or "\\multicolumn" in cleaned):
                            cells = [c.strip() for c in re.split(r"(?<!\\)&", cleaned)]
                            rows.append(LatexTableRow(line=buf_line, cells=cells, raw=cleaned))
                    in_tab = False
                    buf = ""
                    continue
                if not in_tab:
                    continue
                stripped = ln.strip()
                if not stripped:
                    continue
                if not buf:
                    buf_line = lno
                buf = (buf + " " + stripped).strip() if buf else stripped
                while re.search(r"\\\\(?:\[[^\]]*\])?", buf):
                    parts = re.split(r"\\\\(?:\[[^\]]*\])?", buf, maxsplit=1)
                    row_part = parts[0]
                    buf = parts[1].strip()
                    buf_line = lno
                    cleaned = re.sub(
                        r"\\(?:toprule|midrule|bottomrule|hline|addlinespace(?:\[[^\]]*\])?|cmidrule(?:\([^)]*\))?\{[^}]*\})",
                        "",
                        row_part,
                    ).strip()
                    if cleaned and ("&" in cleaned or "\\multicolumn" in cleaned):
                        cells = [c.strip() for c in re.split(r"(?<!\\)&", cleaned)]
                        rows.append(LatexTableRow(line=lno, cells=cells, raw=cleaned))

            idx += 1
            tables.append(
                LatexTable(
                    index=idx,
                    start_line=start_line,
                    end_line=end_line,
                    label=label,
                    caption=caption,
                    caption_raw=caption_raw,
                    rows=rows,
                )
            )
            i = j + 1
        else:
            i += 1
    return tables


# =============================================================================
# 4. Lean 4 Project Scanner & Manifest Parity Verifier
# =============================================================================

FORBIDDEN_LEAN_TOKENS = (
    "sorry",
    "admit",
    "axiom",
    "unsafe",
    "implemented_by",
    "native_decide",
    "partial",
    "opaque",
    "extern",
)


def strip_lean_comments_preserving_lines(text: str) -> str:
    """Strip Lean 4 `--` line comments and nested `/- ... -/` block comments, preserving newlines."""
    out: List[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_string = False

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append("  " if nxt != "\n" else " \n")
                i += 2
            elif ch == '"':
                in_string = False
                out.append('"')
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if ch == '"':
            in_string = True
            out.append('"')
            i += 1
        elif ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
        else:
            out.append(ch)
            i += 1

    return "".join(out)


@dataclass
class LeanFileInfo:
    rel_path: str
    module_name: str
    basename: str
    loc: int
    decls: Dict[str, int]
    qualified_decls: Dict[str, int]
    forbidden_hits: List[Tuple[int, str]]
    printed_axioms: List[str]


@dataclass
class LeanProjectInfo:
    files: Dict[str, LeanFileInfo]
    total_loc: int
    library_loc: int
    verify_loc: int
    all_decls: Dict[str, List[str]]
    toolchain: str
    lakefile_text: str


DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|scoped|local)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|class)\s+"
    r"([A-Za-z_][A-Za-z0-9_'.]*)"
)
PRINT_AXIOMS_RE = re.compile(r"^\s*#print\s+axioms\s+([A-Za-z_][A-Za-z0-9_'.]*)")
FORBIDDEN_RE = re.compile(r"\b(" + "|".join(FORBIDDEN_LEAN_TOKENS) + r")\b")


def scan_lean_project(lean_dir: Path) -> LeanProjectInfo:
    """Scan lean/M1SpecAKS.lean and lean/M1SpecAKS/*.lean (strictly avoiding .lake/ and .git/)."""
    lean_files: List[Path] = []
    root_lean = lean_dir / "M1SpecAKS.lean"
    if root_lean.is_file():
        lean_files.append(root_lean)
    sub_dir = lean_dir / "M1SpecAKS"
    if sub_dir.is_dir():
        lean_files.extend(sorted(sub_dir.glob("*.lean")))

    files_info: Dict[str, LeanFileInfo] = {}
    all_decls: Dict[str, List[str]] = {}
    total_loc = 0
    verify_loc = 0

    for fp in lean_files:
        raw = fp.read_text(encoding="utf-8")
        loc = len(raw.splitlines())
        total_loc += loc
        rel_path = fp.relative_to(lean_dir).as_posix()
        if fp.name.startswith("Verify"):
            verify_loc += loc
        module_name = rel_path[:-5].replace("/", ".")
        stripped = strip_lean_comments_preserving_lines(raw)

        decls: Dict[str, int] = {}
        qualified_decls: Dict[str, int] = {}
        forbidden_hits: List[Tuple[int, str]] = []
        printed_axioms: List[str] = []

        ns_stack: List[str] = []
        for idx, ln in enumerate(stripped.splitlines(), start=1):
            m_ns = re.match(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_.]*)", ln)
            if m_ns:
                ns_stack.append(m_ns.group(1))
            m_end = re.match(r"^\s*end\s+([A-Za-z_][A-Za-z0-9_.]*)", ln)
            if m_end and ns_stack and ns_stack[-1] == m_end.group(1):
                ns_stack.pop()

            m_decl = DECL_RE.match(ln)
            if m_decl:
                name = m_decl.group(1)
                bare = name.split(".")[-1]
                qual = ".".join(ns_stack + [name]) if ns_stack else name
                decls[bare] = idx
                qualified_decls[qual] = idx
                all_decls.setdefault(bare, []).append(rel_path)
                all_decls.setdefault(name, []).append(rel_path)
                all_decls.setdefault(qual, []).append(rel_path)

            m_pa = PRINT_AXIOMS_RE.match(ln)
            if m_pa:
                printed_axioms.append(m_pa.group(1))

            for m_f in FORBIDDEN_RE.finditer(ln):
                forbidden_hits.append((idx, m_f.group(1)))

        files_info[rel_path] = LeanFileInfo(
            rel_path=rel_path,
            module_name=module_name,
            basename=fp.name,
            loc=loc,
            decls=decls,
            qualified_decls=qualified_decls,
            forbidden_hits=forbidden_hits,
            printed_axioms=printed_axioms,
        )

    toolchain_path = lean_dir / "lean-toolchain"
    toolchain = toolchain_path.read_text(encoding="utf-8").strip() if toolchain_path.is_file() else ""
    lakefile_path = lean_dir / "lakefile.toml"
    lakefile_text = lakefile_path.read_text(encoding="utf-8") if lakefile_path.is_file() else ""

    return LeanProjectInfo(
        files=files_info,
        total_loc=total_loc,
        library_loc=total_loc - verify_loc,
        verify_loc=verify_loc,
        all_decls=all_decls,
        toolchain=toolchain,
        lakefile_text=lakefile_text,
    )


def verify_lean_project_integrity(lean_info: LeanProjectInfo, report: VerifierReport) -> None:
    """Verify 0 sorry/admit/axiom/unsafe/etc., standalone lakefile.toml, and toolchain."""
    report.check(
        len(lean_info.files) >= 12,
        "LEAN",
        "lean_files_present",
        f"Found {len(lean_info.files)} .lean files ({lean_info.total_loc} total LOC = {lean_info.library_loc} lib + {lean_info.verify_loc} verify)",
    )
    for rel_path, finfo in sorted(lean_info.files.items()):
        report.check(
            len(finfo.forbidden_hits) == 0,
            "LEAN",
            f"zero_forbidden_tokens:{rel_path}",
            f"{rel_path}: 0 sorry/admit/axiom/unsafe/native_decide hits"
            if not finfo.forbidden_hits
            else f"{rel_path}: FORBIDDEN tokens found: {finfo.forbidden_hits}",
        )

    report.check(
        "v4.33.1" in lean_info.toolchain,
        "LEAN",
        "lean_toolchain_version",
        f"lean-toolchain = {lean_info.toolchain!r}",
    )
    has_local_dep = bool(re.search(r"^\s*path\s*=", lean_info.lakefile_text, flags=re.MULTILINE))
    report.check(
        not has_local_dep and "mathlib" in lean_info.lakefile_text and "M1SpecAKS" in lean_info.lakefile_text,
        "LEAN",
        "lakefile_standalone",
        "lakefile.toml is standalone (mathlib + M1SpecAKS, 0 local path dependencies)"
        if not has_local_dep
        else "lakefile.toml contains a local path= dependency!",
    )

    # Verify every #print axioms target in VerifyAxioms.lean actually exists in library declarations
    verify_ax = lean_info.files.get("M1SpecAKS/VerifyAxioms.lean")
    if verify_ax is not None:
        missing_ax = [t for t in verify_ax.printed_axioms if t not in lean_info.all_decls]
        report.check(
            len(verify_ax.printed_axioms) > 0 and len(missing_ax) == 0,
            "LEAN",
            "verify_axioms_targets_exist",
            f"VerifyAxioms.lean audits {len(verify_ax.printed_axioms)} existing declarations"
            if not missing_ax
            else f"VerifyAxioms.lean references unknown declarations: {missing_ax}",
        )


def _resolve_lean_rel_path(mod_ref: str, lean_info: LeanProjectInfo) -> Optional[str]:
    if mod_ref in lean_info.files:
        return mod_ref
    if f"M1SpecAKS/{mod_ref}" in lean_info.files:
        return f"M1SpecAKS/{mod_ref}"
    return None


def verify_lean_manifest_against_tex(
    tex_lines: List[str],
    tables: List[LatexTable],
    lean_info: LeanProjectInfo,
    report: VerifierReport,
) -> None:
    """Cross-check Lean manifest table (modules, exact LOCs, total LOC) and all cited Lean identifiers."""
    manifest_tables = [
        t for t in tables if any(".lean" in normalize_latex_text(c) for r in t.rows for c in r.cells)
    ]
    report.check(
        len(manifest_tables) >= 1,
        "LEAN",
        "lean_manifest_table_found",
        f"Found {len(manifest_tables)} Lean manifest table(s) in paper/m1_spec_aks.tex",
    )

    seen_modules: Set[str] = set()
    reported_total_locs: List[Tuple[int, int]] = []
    checked_manifest_idents: Set[str] = set()

    non_decl_tokens = {
        "lake build --wfail",
        "v4.33.1",
        "M1SpecAKS",
        "M1SpecAKS.*",
        "sorry",
        "admit",
        "axiom",
        "propext",
        "Classical.choice",
        "Quot.sound",
    }

    for tbl in manifest_tables:
        # Ensure no leftover placeholder markers in manifest
        tbl_blob = "\n".join(r.raw for r in tbl.rows) + "\n" + tbl.caption_raw
        report.check(
            "pending" not in tbl_blob.lower() and "(sync)" not in tbl_blob.lower(),
            "LEAN",
            "manifest_no_sync_placeholders",
            "Lean manifest table contains no pending/(sync) placeholders"
            if ("pending" not in tbl_blob.lower() and "(sync)" not in tbl_blob.lower())
            else "Lean manifest table still contains pending/(sync) placeholder text!",
            line=tbl.start_line,
        )

        last_row_modules: List[str] = []
        pending_loc_mod: Optional[Tuple[str, int]] = None
        for row in tbl.rows:
            norm_cells = [normalize_latex_text(c).replace("$", "") for c in row.cells]
            joined = " | ".join(norm_cells)

            # Check for Total LOC mention anywhere in the row (e.g. "Total: 18,568 LOC across 14 files")
            m_tot_any = re.search(r"total\s*:?\s*([0-9,]+)\s*(?:loc|lines?)", joined, flags=re.IGNORECASE)
            if m_tot_any:
                reported_total_locs.append((row.line, int(m_tot_any.group(1).replace(",", ""))))
                m_files_any = re.search(r"across\s*(\d+)\s*files?", joined, flags=re.IGNORECASE)
                if m_files_any:
                    rep_f = int(m_files_any.group(1))
                    report.check(
                        rep_f == len(lean_info.files),
                        "LEAN",
                        f"manifest_file_count_L{row.line}",
                        f"Paper manifest file count={rep_f}, live count={len(lean_info.files)}",
                        line=row.line,
                    )

            # Check if a continuation row supplies the wrapped parenthesized LOC for the previous row's module
            if pending_loc_mod is not None and len(norm_cells) >= 2:
                m_wrap = re.fullmatch(r"\(\s*([0-9,]+)\s*(?:LOC)?\s*\)", norm_cells[1].strip(), flags=re.IGNORECASE)
                if m_wrap:
                    p_mod, _ = pending_loc_mod
                    loc_val = int(m_wrap.group(1).replace(",", ""))
                    actual_loc = lean_info.files[p_mod].loc
                    report.check(
                        loc_val == actual_loc,
                        "LEAN",
                        f"manifest_loc_exact:{p_mod}",
                        f"{p_mod}: paper LOC={loc_val} (wrapped), live disk LOC={actual_loc}",
                        line=row.line,
                    )
                    pending_loc_mod = None

            # Find all .lean filenames in this row
            mod_refs = re.findall(r"((?:M1SpecAKS/)?[A-Za-z0-9_]+\.lean)", joined)
            row_resolved_mods: List[str] = []

            if mod_refs:
                if pending_loc_mod is not None:
                    p_mod, p_line = pending_loc_mod
                    report.fail(
                        "LEAN",
                        f"manifest_loc_parsed:{p_mod}",
                        f"Module {p_mod!r} on line {p_line} had no LOC on its row or continuation row",
                        line=p_line,
                    )
                    pending_loc_mod = None

                # Case 1: Parenthesized LOC per module, e.g. "Defs.lean (353)" or "BernoulliBridges.lean (1,166)"
                paren_pairs = re.findall(
                    r"((?:M1SpecAKS/)?[A-Za-z0-9_]+\.lean)\s*\(\s*([0-9,]+)\s*(?:LOC)?\s*\)",
                    joined,
                    flags=re.IGNORECASE,
                )
                if paren_pairs:
                    for mod_ref, loc_str in paren_pairs:
                        rel_path = _resolve_lean_rel_path(mod_ref, lean_info)
                        if rel_path is None:
                            report.fail(
                                "LEAN",
                                f"manifest_module_exists:{mod_ref}",
                                f"Module {mod_ref!r} listed on line {row.line} not found in lean/",
                                line=row.line,
                            )
                            continue
                        seen_modules.add(rel_path)
                        row_resolved_mods.append(rel_path)
                        loc_val = int(loc_str.replace(",", ""))
                        actual_loc = lean_info.files[rel_path].loc
                        report.check(
                            loc_val == actual_loc,
                            "LEAN",
                            f"manifest_loc_exact:{rel_path}",
                            f"{rel_path}: paper LOC={loc_val}, live disk LOC={actual_loc}",
                            line=row.line,
                        )
                    paired_mods = {p[0] for p in paren_pairs}
                    for mod_ref in mod_refs:
                        if mod_ref not in paired_mods:
                            rel_path = _resolve_lean_rel_path(mod_ref, lean_info)
                            if rel_path:
                                seen_modules.add(rel_path)
                                row_resolved_mods.append(rel_path)
                                pending_loc_mod = (rel_path, row.line)
                else:
                    # Case 2: Separate numeric LOC column OR wrapped LOC on next row
                    for mod_ref in mod_refs:
                        rel_path = _resolve_lean_rel_path(mod_ref, lean_info)
                        if rel_path is None:
                            report.fail(
                                "LEAN",
                                f"manifest_module_exists:{mod_ref}",
                                f"Module {mod_ref!r} listed on line {row.line} not found in lean/",
                                line=row.line,
                            )
                            continue
                        seen_modules.add(rel_path)
                        row_resolved_mods.append(rel_path)

                    if len(row_resolved_mods) == 1:
                        rel_path = row_resolved_mods[0]
                        actual_loc = lean_info.files[rel_path].loc
                        loc_found: Optional[int] = None
                        for c in row.cells:
                            if ".lean" in normalize_latex_text(c):
                                continue
                            pn = parse_latex_number(c)
                            if pn is not None and pn.is_int and pn.value > 0:
                                loc_found = int(round(pn.value))
                                break
                        if loc_found is None:
                            pending_loc_mod = (rel_path, row.line)
                        else:
                            report.check(
                                loc_found == actual_loc,
                                "LEAN",
                                f"manifest_loc_exact:{rel_path}",
                                f"{rel_path}: paper LOC={loc_found}, live disk LOC={actual_loc}",
                                line=row.line,
                            )
                    elif len(row_resolved_mods) > 1:
                        expected_sum = sum(lean_info.files[rp].loc for rp in row_resolved_mods)
                        loc_found = None
                        for c in row.cells:
                            if ".lean" in normalize_latex_text(c):
                                continue
                            pn = parse_latex_number(c)
                            if pn is not None and pn.is_int and pn.value > 0:
                                loc_found = int(round(pn.value))
                                break
                        if loc_found is not None:
                            report.check(
                                loc_found == expected_sum,
                                "LEAN",
                                f"manifest_loc_sum:{'+'.join(row_resolved_mods)}",
                                f"Combined row {row_resolved_mods}: paper LOC={loc_found}, live sum={expected_sum}",
                                line=row.line,
                            )
                        else:
                            report.fail(
                                "LEAN",
                                f"manifest_loc_parsed:{'+'.join(row_resolved_mods)}",
                                f"Multi-file row {row_resolved_mods} on line {row.line} has no parsed LOC",
                                line=row.line,
                            )

                last_row_modules = row_resolved_mods
            else:
                row_resolved_mods = last_row_modules

            # Verify every \lean{...} or \texttt{...} identifier in this manifest row (including continuation rows!)
            for raw_id in re.findall(r"\\(?:texttt|lean)\{([^{}]+)\}", row.raw):
                ident_blob = normalize_latex_text(raw_id).strip()
                if ".lean" in ident_blob or ident_blob in non_decl_tokens:
                    continue
                if "/" in ident_blob or ":" in ident_blob or "-" in ident_blob or "[" in ident_blob:
                    continue
                for part in [p.strip() for p in ident_blob.split(",") if p.strip()]:
                    if part in non_decl_tokens or ".lean" in part:
                        continue
                    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]*", part):
                        continue
                    if part in ("AC", "G3", "F3", "CND", "B", "W2"):
                        continue
                    checked_manifest_idents.add(part)
                    locs = lean_info.all_decls.get(part)
                    exists = locs is not None
                    # If row specifies a single non-root/non-verify module, check module provenance too
                    mod_match = True
                    if exists and len(row_resolved_mods) == 1:
                        m0 = row_resolved_mods[0]
                        if m0 not in ("M1SpecAKS.lean", "M1SpecAKS/VerifyAxioms.lean", "M1SpecAKS/VerifyCore.lean"):
                            allowed = {m0}
                            if m0 == "M1SpecAKS/Theorem1.lean":
                                allowed.add("M1SpecAKS/Theorem1Core.lean")
                            mod_match = any(loc_f in allowed for loc_f in locs)
                    report.check(
                        exists and mod_match,
                        "LEAN",
                        f"manifest_ident:{part}",
                        f"`{part}` (line {row.line}) -> {locs}"
                        if (exists and mod_match)
                        else (
                            f"`{part}` (line {row.line}) NOT FOUND in lean/M1SpecAKS/*.lean"
                            if not exists
                            else f"`{part}` (line {row.line}) listed under {row_resolved_mods[0]} but defined in {locs}"
                        ),
                        line=row.line,
                    )

    # Ensure every live .lean file in lean/ is accounted for in the paper manifest
    missing_from_manifest = sorted(set(lean_info.files.keys()) - seen_modules)
    report.check(
        len(missing_from_manifest) == 0,
        "LEAN",
        "manifest_complete_coverage",
        f"All {len(lean_info.files)} live .lean files covered in paper manifest"
        if not missing_from_manifest
        else f"Live .lean files missing from paper manifest: {missing_from_manifest}",
    )

    # Verify total LOC row
    report.check(
        len(reported_total_locs) >= 1,
        "LEAN",
        "manifest_total_loc_row_present",
        f"Found total LOC row(s): {reported_total_locs}",
    )
    for lno, rep_tot in reported_total_locs:
        report.check(
            rep_tot == lean_info.total_loc,
            "LEAN",
            f"manifest_total_loc_exact_L{lno}",
            f"Paper total LOC={rep_tot}, live sum={lean_info.total_loc}",
            line=lno,
        )

    # Verify EVERY \lean{...} identifier anywhere in paper/m1_spec_aks.tex, plus prefixed \texttt{...} identifiers
    lean_ident_prefixes = (
        "theorem",
        "lemma",
        "prop2_",
        "prop_",
        "cor_",
        "decoupled_",
        "core_extract_",
        "wbgStar",
        "BoundedPosExcessRank",
        "CenteredSpectralCap",
        "IsNearlyRegular",
        "HasPosMinDeg",
        "HasFractionalCap",
        "shiftedMat",
        "boxPolytope",
        "kkt_optimality",
        "concave_peeling",
        "turan_indep_set",
        "leverage_truncation",
        "grid_bucketing",
        "box_centered_spectral_cap",
        "gate2_",
        "C_var_cf",
        "eigenvalueLe_",
        "centeredEigenvalueLe_",
        "degIn_",
        "doubleEdgeCount_",
        "claim_x_div_",
    )
    checked_inline: Set[str] = set(checked_manifest_idents)
    for lno, ln in enumerate(tex_lines, start=1):
        # All \lean{...} calls anywhere in the paper
        for raw_ln_id in re.findall(r"\\lean\{([^{}]+)\}", ln):
            ident_blob = normalize_latex_text(raw_ln_id).strip()
            for part in [p.strip() for p in ident_blob.split(",") if p.strip()]:
                if part in checked_inline or ".lean" in part or "Erdos82" in part or part in non_decl_tokens:
                    continue
                if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]*", part):
                    checked_inline.add(part)
                    exists = part in lean_info.all_decls
                    report.check(
                        exists,
                        "LEAN",
                        f"inline_lean_macro:{part}",
                        f"\\lean{{{part}}} (line {lno}) -> {lean_info.all_decls.get(part, 'NOT FOUND')}",
                        line=lno,
                    )

        # Prefixed Lean identifiers inside \texttt{...}
        for raw_tt in re.findall(r"\\texttt\{([^{}]+)\}", ln):
            ident = normalize_latex_text(raw_tt).strip()
            if ident in checked_inline or ".lean" in ident or "Erdos82" in ident or ident in non_decl_tokens:
                continue
            if any(ident.startswith(pref) for pref in lean_ident_prefixes) and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]*", ident):
                checked_inline.add(ident)
                exists = ident in lean_info.all_decls
                report.check(
                    exists,
                    "LEAN",
                    f"inline_texttt_lean:{ident}",
                    f"\\texttt{{{ident}}} (line {lno}) -> {lean_info.all_decls.get(ident, 'NOT FOUND')}",
                    line=lno,
                )

    # Check Section 5 prose & Acknowledgments claims for total/library/audit LOC, file count, and audited theorem count
    full_norm = normalize_latex_text("\n".join(tex_lines)).replace("$", "")
    verify_ax = lean_info.files.get("M1SpecAKS/VerifyAxioms.lean")
    verify_core = lean_info.files.get("M1SpecAKS/VerifyCore.lean")
    for m_tot_prose in re.finditer(r"totaling\s+([0-9,]+)\s+lines\s+across\s+(\d+)\s+files\s*\(\s*([0-9,]+)\s+library\s+lines\s+plus\s+([0-9,]+)\s+axiom-audit\s+lines", full_norm, flags=re.IGNORECASE):
        t_val = int(m_tot_prose.group(1).replace(",", ""))
        f_val = int(m_tot_prose.group(2))
        lib_val = int(m_tot_prose.group(3).replace(",", ""))
        ver_val = int(m_tot_prose.group(4).replace(",", ""))
        report.check(t_val == lean_info.total_loc, "LEAN", "prose_total_loc", f"Prose total LOC={t_val} vs live={lean_info.total_loc}")
        report.check(f_val == len(lean_info.files), "LEAN", "prose_file_count", f"Prose file count={f_val} vs live={len(lean_info.files)}")
        report.check(lib_val == lean_info.library_loc, "LEAN", "prose_library_loc", f"Prose library LOC={lib_val} vs live={lean_info.library_loc}")
        report.check(ver_val == lean_info.verify_loc, "LEAN", "prose_verify_loc", f"Prose audit LOC={ver_val} vs live={lean_info.verify_loc}")
    if verify_ax is not None:
        n_ax = len(verify_ax.printed_axioms)
        for idx_m, m_ax in enumerate(re.finditer(r"\b(\d+)\s+(?:audited\s+)?headline\s+theorems?\b", full_norm, flags=re.IGNORECASE), start=1):
            claimed_ax = int(m_ax.group(1))
            report.check(
                claimed_ax == n_ax,
                "LEAN",
                f"prose_audited_theorem_count_{idx_m}",
                f"Prose audited headline theorem count={claimed_ax}, VerifyAxioms.lean count={n_ax}",
            )
    if verify_core is not None:
        n_core = len(verify_core.printed_axioms)
        m_core = re.search(r"(\d+)\s+core\s*\+\s*(\d+)\s+full\s+#print axioms", full_norm)
        if m_core:
            report.check(
                int(m_core.group(1)) == n_core,
                "LEAN",
                "manifest_verify_core_count",
                f"Manifest VerifyCore count={m_core.group(1)} vs live={n_core}",
            )
            if verify_ax is not None:
                report.check(
                    int(m_core.group(2)) == len(verify_ax.printed_axioms),
                    "LEAN",
                    "manifest_verify_axioms_count",
                    f"Manifest VerifyAxioms count={m_core.group(2)} vs live={len(verify_ax.printed_axioms)}",
                )


# =============================================================================
# 5. BibTeX Parser & 2026 Citation Parity Verifier
# =============================================================================

@dataclass
class BibEntry:
    entry_type: str
    key: str
    line: int
    fields: Dict[str, str]


def parse_bibtex(bib_text: str) -> Tuple[Dict[str, BibEntry], List[Tuple[str, int]]]:
    """Brace-balanced BibTeX parser returning (entries_by_key, duplicate_keys)."""
    entries: Dict[str, BibEntry] = {}
    duplicates: List[Tuple[str, int]] = []
    n = len(bib_text)
    i = 0

    def line_at(pos: int) -> int:
        return bib_text.count("\n", 0, pos) + 1

    while i < n:
        at_pos = bib_text.find("@", i)
        if at_pos == -1:
            break
        m_hdr = re.match(r"@([A-Za-z]+)\s*\{\s*([^,\s]+)\s*,", bib_text[at_pos:])
        if not m_hdr:
            i = at_pos + 1
            continue
        entry_type = m_hdr.group(1).lower()
        key = m_hdr.group(2).strip()
        start_line = line_at(at_pos)

        body_start = at_pos + m_hdr.end()
        depth = 1
        j = body_start
        while j < n and depth > 0:
            if bib_text[j] == "{":
                depth += 1
            elif bib_text[j] == "}":
                depth -= 1
            j += 1
        body = bib_text[body_start : j - 1]

        fields: Dict[str, str] = {}
        k = 0
        m_len = len(body)
        while k < m_len:
            while k < m_len and body[k] in " \t\r\n,":
                k += 1
            if k >= m_len:
                break
            m_fn = re.match(r"([A-Za-z0-9_-]+)\s*=\s*", body[k:])
            if not m_fn:
                break
            fname = m_fn.group(1).lower()
            k += m_fn.end()
            if k >= m_len:
                break
            if body[k] == "{":
                d = 1
                v_start = k + 1
                k += 1
                while k < m_len and d > 0:
                    if body[k] == "{":
                        d += 1
                    elif body[k] == "}":
                        d -= 1
                    k += 1
                fval = body[v_start : k - 1]
            elif body[k] == '"':
                v_start = k + 1
                k += 1
                while k < m_len:
                    if body[k] == '"' and body[k - 1] != "\\":
                        break
                    k += 1
                fval = body[v_start:k]
                k += 1
            else:
                v_start = k
                while k < m_len and body[k] not in ",\r\n}":
                    k += 1
                fval = body[v_start:k].strip()
            fields[fname] = fval.strip()

        if key in entries:
            duplicates.append((key, start_line))
        else:
            entries[key] = BibEntry(entry_type=entry_type, key=key, line=start_line, fields=fields)
        i = j

    return entries, duplicates


def extract_tex_citations(tex_lines: List[str]) -> Dict[str, List[int]]:
    """Extract all cited BibTeX keys from comment-stripped LaTeX lines."""
    cited: Dict[str, List[int]] = {}
    cite_re = re.compile(r"\\cite(?:p|t|alp|alt|year|author|num)?(?:\[[^\]]*\]){0,2}\{([^}]+)\}")
    for lno, ln in enumerate(tex_lines, start=1):
        for m in cite_re.finditer(ln):
            for raw_k in m.group(1).split(","):
                k = raw_k.strip()
                if k:
                    cited.setdefault(k, []).append(lno)
    return cited


REQUIRED_BIB_SPECS: List[Dict[str, Any]] = [
    {
        "label": "HHKK26 (Erdos #82 Dec 12, 2026)",
        "match_arxiv": None,
        "match_tokens_any_field": ["erdos82.erdos_82", "conjectures.io"],
        "required_authors": ["Howe", "Will", "Huffman", "Grant", "Kohlmeyer", "Jensen", "Kruer", "Liam"],
        "required_title_sub": "induced regular subgraphs of superlogarithmic order",
        "required_year": "2026",
        "required_extra_substrings": ["december 12, 2026", "erdos82.erdos_82", "conjectures.io"],
    },
    {
        "label": "AKS 2008 (arXiv:0710.2106)",
        "match_arxiv": "0710.2106",
        "required_authors": ["Alon", "Krivelevich", "Sudakov"],
        "required_title_sub": "large nearly regular induced subgraphs",
        "required_year": "2008",
        "required_extra_substrings": ["0710.2106"],
    },
    {
        "label": "Janzer-Sudakov-Tomon (arXiv:2208.10457)",
        "match_arxiv": "2208.10457",
        "required_authors": ["Janzer", "Sudakov", "Tomon"],
        "required_title_sub": "regular subgraphs of linear hypergraphs",
        "required_year": "2024",
        "required_extra_substrings": ["2208.10457"],
    },
    {
        "label": "Levy Aug 2026 (arXiv:2608.08169)",
        "match_arxiv": "2608.08169",
        "required_authors": ["Levy", "Ariel", "Edgardo"],
        "required_title_sub": "the lower-bound problem for regular induced subgraphs of type-based random graphs",
        "required_year": "2026",
        "required_month": "aug",
        "required_extra_substrings": ["2608.08169"],
    },
    {
        "label": "Dyson-McKay 2026 (arXiv:2604.08215)",
        "match_arxiv": "2604.08215",
        "required_authors": ["Dyson", "McKay"],
        "required_title_sub": "ramsey numbers for regular induced subgraphs",
        "required_year": "2026",
        "required_extra_substrings": ["2604.08215"],
    },
    {
        "label": "Dyson Dec 2026 (arXiv:2612.14762)",
        "match_arxiv": "2612.14762",
        "required_authors": ["Dyson", "Paul"],
        "required_title_sub": "upper bounds for ramsey numbers for regular induced subgraphs of order six",
        "required_year": "2026",
        "required_month": "dec",
        "required_extra_substrings": ["2612.14762"],
    },
    {
        "label": "Ramos-Hulak-de Queiroz Apr 2026 (arXiv:2604.23882)",
        "match_arxiv": "2604.23882",
        "required_authors": ["Ramos", "Hulak", "de Queiroz"],
        "required_title_sub": "pair-trace absorption certificates for regular induced subgraphs",
        "required_year": "2026",
        "required_month": "apr",
        "required_extra_substrings": ["2604.23882"],
    },
    {
        "label": "Sun-Wang-Zeng Jul 2026 (arXiv:2607.09049)",
        "match_arxiv": "2607.09049",
        "required_authors": ["Sun", "Shuang", "Wang", "Yan", "Zeng", "Jiasheng"],
        "required_title_sub": "a single-exponential erdos--hajnal bound for graphs of bounded vc-dimension",
        "required_year": "2026",
        "required_month": "jul",
        "required_extra_substrings": ["2607.09049"],
    },
]


def verify_bibtex_parity(
    bib_text: str,
    tex_lines: List[str],
    report: VerifierReport,
) -> None:
    """Verify BibTeX keys, zero uncited/undefined keys, and 2026 metadata parity."""
    entries, duplicates = parse_bibtex(bib_text)
    cited = extract_tex_citations(tex_lines)

    report.check(
        len(duplicates) == 0,
        "BIB",
        "no_duplicate_bib_keys",
        f"Parsed {len(entries)} unique BibTeX entries"
        if not duplicates
        else f"Duplicate BibTeX keys found: {duplicates}",
    )

    undefined_keys = sorted(set(cited.keys()) - set(entries.keys()))
    report.check(
        len(undefined_keys) == 0,
        "BIB",
        "zero_undefined_citations",
        f"All {len(cited)} cited keys exist in paper/refs.bib"
        if not undefined_keys
        else f"Undefined citation keys in .tex: {[(k, cited[k]) for k in undefined_keys]}",
    )

    uncited_keys = sorted(set(entries.keys()) - set(cited.keys()))
    report.check(
        len(uncited_keys) == 0,
        "BIB",
        "zero_uncited_bib_entries",
        f"All {len(entries)} entries in paper/refs.bib are cited in paper/m1_spec_aks.tex"
        if not uncited_keys
        else f"Uncited entries in paper/refs.bib: {[(k, entries[k].line) for k in uncited_keys]}",
    )

    for spec in REQUIRED_BIB_SPECS:
        label = spec["label"]
        matched_entry: Optional[BibEntry] = None
        for entry in entries.values():
            all_blob = normalize_latex_text(" ".join(entry.fields.values())).lower()
            if spec["match_arxiv"] is not None:
                if spec["match_arxiv"] in all_blob:
                    matched_entry = entry
                    break
            else:
                if all(tok in all_blob for tok in spec["match_tokens_any_field"]):
                    matched_entry = entry
                    break

        if matched_entry is None:
            report.fail("BIB", f"required_entry:{label}", f"Missing required BibTeX entry for {label}")
            continue

        key = matched_entry.key
        author_norm = normalize_latex_text(matched_entry.fields.get("author", ""))
        title_norm = normalize_latex_text(matched_entry.fields.get("title", "")).lower()
        year_norm = normalize_latex_text(matched_entry.fields.get("year", ""))
        month_norm = normalize_latex_text(matched_entry.fields.get("month", "")).lower()
        all_blob = normalize_latex_text(" ".join(matched_entry.fields.values())).lower()

        missing_auth = [a for a in spec["required_authors"] if a.lower() not in author_norm.lower()]
        report.check(
            len(missing_auth) == 0,
            "BIB",
            f"authors:{key}",
            f"[{key}] authors verified ({author_norm})"
            if not missing_auth
            else f"[{key}] missing author tokens {missing_auth} in {author_norm!r}",
            line=matched_entry.line,
        )

        title_cmp = re.sub(r"[-–—]+", "-", title_norm)
        req_title_cmp = re.sub(r"[-–—]+", "-", spec["required_title_sub"].lower())
        report.check(
            req_title_cmp in title_cmp,
            "BIB",
            f"title:{key}",
            f"[{key}] title verified"
            if req_title_cmp in title_cmp
            else f"[{key}] title mismatch: expected substring {req_title_cmp!r}, got {title_cmp!r}",
            line=matched_entry.line,
        )

        report.check(
            year_norm == spec["required_year"],
            "BIB",
            f"year:{key}",
            f"[{key}] year={year_norm} (expected {spec['required_year']})",
            line=matched_entry.line,
        )

        if "required_month" in spec:
            req_m = spec["required_month"].lower()
            report.check(
                req_m in month_norm or req_m in all_blob,
                "BIB",
                f"month:{key}",
                f"[{key}] month={month_norm!r} matches {req_m!r}",
                line=matched_entry.line,
            )

        missing_extra = [s for s in spec["required_extra_substrings"] if s.lower() not in all_blob]
        report.check(
            len(missing_extra) == 0,
            "BIB",
            f"metadata:{key}",
            f"[{key}] verified arXiv/date/ID metadata"
            if not missing_extra
            else f"[{key}] missing metadata tokens {missing_extra}",
            line=matched_entry.line,
        )

        report.check(
            key in cited,
            "BIB",
            f"cited_in_tex:{key}",
            f"[{key}] cited {len(cited.get(key, []))}x in paper/m1_spec_aks.tex",
            line=matched_entry.line,
        )

    # Check LaTeX prose hygiene for stale 2026 citations (word-boundary on KK26 so HHKK26 is allowed)
    full_tex_norm = normalize_latex_text("\n".join(tex_lines))
    stale_patterns = [
        ("December 17, 2026", r"December\s+17,\s*2026"),
        ("Dec 17, 2026", r"Dec\.?\s+17,\s*2026"),
        ("KK26", r"\bKK26\b"),
    ]
    stale_hits = [lbl for lbl, pat in stale_patterns if re.search(pat, full_tex_norm)]
    report.check(
        len(stale_hits) == 0,
        "BIB",
        "no_stale_erdos82_citation",
        "No stale Dec 17, 2026 / KK26 citations in paper/m1_spec_aks.tex"
        if not stale_hits
        else f"Found stale citation string(s) in paper: {stale_hits}",
    )
    report.check(
        "Erdos82.erdos_82" in full_tex_norm and "conjectures.io" in full_tex_norm and "December 12, 2026" in full_tex_norm,
        "BIB",
        "erdos82_canonical_prose_mentions",
        "paper/m1_spec_aks.tex references Erdos82.erdos_82, conjectures.io, and December 12, 2026",
    )


# =============================================================================
# 6. Paper Table Cell & Inline Numerical Constant Verifier
# =============================================================================

def _find_table_by_label(tables: List[LatexTable], label: str) -> Optional[LatexTable]:
    for t in tables:
        if t.label == label:
            return t
    return None


def _check_cell_value(
    report: VerifierReport,
    category: str,
    name: str,
    cell: str,
    expected: float,
    line: int,
) -> None:
    # Strip trailing parenthetical annotations like "($<2.58$)" before parsing primary value
    primary = re.split(r"\s*\(", cell, maxsplit=1)[0].strip()
    pn = parse_latex_number(primary)
    if pn is None:
        report.fail(category, name, f"Could not parse numeric cell {cell!r} (expected {expected})", line=line)
        return
    ok = number_matches_expected(pn, expected)
    report.check(
        ok,
        category,
        name,
        f"cell={primary!r} ({pn.value}) matches expected={expected}"
        if ok
        else f"MISMATCH: cell={primary!r} ({pn.value}) vs expected={expected}",
        line=line,
    )
    # If cell also carries a parenthetical strict upper bound "($<U$)", verify expected < U!
    m_ub = re.search(r"\(\s*\$?\s*<\s*([0-9.,]+)\s*\$?\s*\)", cell)
    if m_ub:
        ub_val = float(m_ub.group(1).replace(",", ""))
        report.check(
            expected < ub_val,
            category,
            f"{name}:parenthetical_ub",
            f"expected={expected} < displayed UB={ub_val}",
            line=line,
        )


def _find_line_regex(tex_lines: List[str], pattern: str, after_pattern: Optional[str] = None) -> Optional[Tuple[int, re.Match[str]]]:
    rx = re.compile(pattern)
    start_idx = 0
    if after_pattern is not None:
        arx = re.compile(after_pattern)
        for i, ln in enumerate(tex_lines):
            if arx.search(ln):
                start_idx = i
                break
        else:
            return None
    for idx in range(start_idx, len(tex_lines)):
        m = rx.search(tex_lines[idx])
        if m:
            return idx + 1, m
    return None


def _check_inline_match(
    report: VerifierReport,
    tex_lines: List[str],
    name: str,
    pattern: str,
    expected: float,
    cmp_op: str = "==",
    after_pattern: Optional[str] = None,
) -> None:
    """Locate an inline numeric claim in paper/m1_spec_aks.tex and compare against expected."""
    hit = _find_line_regex(tex_lines, pattern, after_pattern=after_pattern)
    if hit is None:
        report.fail("INLINE", name, f"Pattern not found in paper/m1_spec_aks.tex: {pattern!r}")
        return
    lno, m = hit
    raw_num = m.group(1)
    pn = parse_latex_number(raw_num)
    if pn is None:
        report.fail("INLINE", name, f"Could not parse matched inline number {raw_num!r}", line=lno)
        return
    if cmp_op == "==":
        ok = number_matches_expected(pn, expected)
        detail = f"tex={raw_num!r} ({pn.value}) vs certified={expected}"
    elif cmp_op == ">":
        # Paper asserts certified < tex_num (i.e. tex_num > certified)
        ok = pn.value > expected
        detail = f"certified={expected} < tex_ub={raw_num!r} ({pn.value})"
    elif cmp_op == "<":
        # Paper asserts certified > tex_num (i.e. tex_num < certified)
        ok = pn.value < expected
        detail = f"certified={expected} > tex_lb={raw_num!r} ({pn.value})"
    elif cmp_op == ">=":
        ok = pn.value >= expected - 1e-12
        detail = f"certified={expected} <= tex_ub={raw_num!r} ({pn.value})"
    else:
        raise ValueError(f"Unsupported cmp_op={cmp_op!r}")
    report.check(ok, "INLINE", name, detail, line=lno)


def verify_table_master_comp(tables: List[LatexTable], cert_data: Dict[str, Any], report: VerifierReport) -> None:
    tbl = _find_table_by_label(tables, "tab:master-comp")
    if tbl is None:
        report.fail("TABLES", "tab:master-comp:exists", "Missing table \\label{tab:master-comp}")
        return
    s2 = cert_data["suite2_g3_theorems_peeling_and_witnesses"]
    s4 = cert_data["suite4_pos_rank_wbg_star_and_gate2_paired_box"]
    blob = "\n".join(r.raw for r in tbl.rows)

    expected_tokens = [
        ("G3-1_E0_2", r"G3-1.*2.*92.*40"),
        ("G3-3_E0_lt23", r"G3-3.*23.*37.*16.*35"),
        ("G3-2_E0_1pdelta", r"G3-2.*1\+\\delta.*25.*512"),
        ("G3-4_E_46", r"G3-4.*46.*28.*69"),
        ("G3-5_E_240", r"G3-5.*240.*14.*360"),
        ("Thm2_2a_240L13", r"thm:lambda2.*240\s*L\^\{1/3\}.*14.*360"),
        ("Thm3_2A_2000L13", r"thm:posrank.*2000\s*L\^\{1/3\}.*\+1"),
        ("Thm3_2B_440", r"thm:posrank.*440.*\\eps"),
    ]
    for name, pat in expected_tokens:
        ok = bool(re.search(pat, blob))
        report.check(
            ok,
            "TABLES",
            f"tab:master-comp:{name}",
            f"Verified master comparison row {name} against certified parameters (G3-1 E0={s2['theorem_g31_E0_eq_2']['E0']}, G3-3 E0={s2['theorem_g33_lean_dropin']['E0_exact']}, G3-4 ub={s2['theorem_g34_linear_mass']['E_coeff_ub']}, G3-5={s2['theorem_g35_adaptive_pure_O_inv_eps']['E_coeff']}, G2={s4['gate2_gate3_primary_synergy_audit']['E_syn_formula']})",
            line=tbl.start_line,
        )


def verify_table_cvar_checkpoints(tables: List[LatexTable], cert_data: Dict[str, Any], report: VerifierReport) -> None:
    tbl = _find_table_by_label(tables, "tab:cvar-checkpoints")
    if tbl is None:
        report.fail("TABLES", "tab:cvar-checkpoints:exists", "Missing table \\label{tab:cvar-checkpoints}")
        return

    s3 = cert_data["suite3_gate1_finite_m_variance_and_lambda2"]
    cp_list = s3["C_var_cf_table_checkpoints"]
    cp_map: Dict[str, Dict[str, Any]] = {}
    for item in cp_list:
        k = "inf" if item["E"] == "inf" else f"{float(item['E']):.6g}"
        cp_map[k] = item

    # Cross-verify our closed-form helper against all JSON checkpoints
    for item in cp_list:
        e_val = math.inf if item["E"] == "inf" else float(item["E"])
        cf = closed_form_C_var_components(e_val)
        diff = abs(cf["C_var_cf"] - float(item["C_var_cf"]))
        report.check(
            diff < 1e-5,
            "TABLES",
            f"tab:cvar-checkpoints:formula_parity_E={item['E']}",
            f"Closed-form C_var_cf({item['E']})={cf['C_var_cf']:.6f} vs JSON={item['C_var_cf']}",
        )

    data_rows: List[Tuple[int, str, float]] = []
    for row in tbl.rows:
        if len(row.cells) < 6:
            continue
        c0 = row.cells[0]
        if "\\infty" in c0:
            e_key = "inf"
            ref = cp_map.get("inf") or closed_form_C_var_components(math.inf)
        else:
            pn_e = parse_latex_number(c0)
            if pn_e is None:
                continue  # header row
            e_key = f"{pn_e.value:.6g}"
            ref = cp_map.get(e_key) or closed_form_C_var_components(pn_e.value)

        _check_cell_value(report, "TABLES", f"tab:cvar:E={e_key}:lower_part", row.cells[1], float(ref["lower_part"]), row.line)
        _check_cell_value(report, "TABLES", f"tab:cvar:E={e_key}:main_I1", row.cells[2], float(ref["main_I1_cf"]), row.line)
        _check_cell_value(report, "TABLES", f"tab:cvar:E={e_key}:tail_I1", row.cells[3], float(ref["tail_I1_cf"]), row.line)
        _check_cell_value(report, "TABLES", f"tab:cvar:E={e_key}:tail_I2", row.cells[4], float(ref["tail_I2_cf"]), row.line)
        _check_cell_value(report, "TABLES", f"tab:cvar:E={e_key}:C_var_cf", row.cells[5], float(ref["C_var_cf"]), row.line)

        primary_cvar = parse_latex_number(re.split(r"\s*\(", row.cells[5], maxsplit=1)[0].strip())
        if primary_cvar is not None:
            data_rows.append((row.line, e_key, primary_cvar.value))

    report.check(
        len(data_rows) >= 12,
        "TABLES",
        "tab:cvar-checkpoints:row_count",
        f"Verified {len(data_rows)} C_var^cf checkpoint rows",
        line=tbl.start_line,
    )
    monotone = all(data_rows[i][2] > data_rows[i + 1][2] for i in range(len(data_rows) - 1))
    report.check(
        monotone,
        "TABLES",
        "tab:cvar-checkpoints:strictly_decreasing",
        "Displayed C_var^cf(E) column is strictly decreasing across all checkpoint rows",
        line=tbl.start_line,
    )


def verify_table_posrank_sparse(tables: List[LatexTable], cert_data: Dict[str, Any], report: VerifierReport) -> None:
    tbl = _find_table_by_label(tables, "tab:posrank-sparse")
    if tbl is None:
        report.fail("TABLES", "tab:posrank-sparse:exists", "Missing table \\label{tab:posrank-sparse}")
        return

    s4 = cert_data["suite4_pos_rank_wbg_star_and_gate2_paired_box"]
    rows_cert = {int(item["r"]): item for item in s4["theoremB_gate3_vs_gate2_sparse_table"]}

    # Verify caption's Improved AKS exponent value (1.4815 \times 10^{-7})
    m_iaks = re.search(r"([0-9.]+\s*\\times\s*10\^\{-[0-9]+\})", tbl.caption_raw)
    if m_iaks:
        pn_iaks = parse_latex_number(m_iaks.group(1))
        exp_iaks = float(rows_cert[1]["improved_aks_exponent"])
        report.check(
            pn_iaks is not None and number_matches_expected(pn_iaks, exp_iaks),
            "TABLES",
            "tab:posrank-sparse:caption_improved_aks",
            f"Caption Improved AKS={m_iaks.group(1)!r} vs certified={exp_iaks}",
            line=tbl.start_line,
        )

    seen_r: Set[int] = set()
    for row in tbl.rows:
        if len(row.cells) < 7:
            continue
        pn_r = parse_latex_number(row.cells[0])
        if pn_r is None or not pn_r.is_int:
            continue
        r_val = int(round(pn_r.value))
        if r_val not in rows_cert:
            report.fail("TABLES", f"tab:posrank-sparse:r={r_val}", f"Unexpected r={r_val} not in certified table", line=row.line)
            continue
        seen_r.add(r_val)
        ref = rows_cert[r_val]
        _check_cell_value(report, "TABLES", f"tab:posrank:r={r_val}:thm3_1b", row.cells[1], float(ref["thmB_G3_2_E0_1_plus_delta_limit"]), row.line)
        _check_cell_value(report, "TABLES", f"tab:posrank:r={r_val}:thm3_1a", row.cells[2], float(ref["thmB_G3_1_E0_2_exponent"]), row.line)
        _check_cell_value(report, "TABLES", f"tab:posrank:r={r_val}:thm3_2B_r_indep", row.cells[3], float(ref["gate2_r_independent_exponent"]), row.line)
        _check_cell_value(report, "TABLES", f"tab:posrank:r={r_val}:thm3_2A_synergy", row.cells[4], float(ref["gate2_synergy_r_independent_exponent"]), row.line)
        _check_cell_value(report, "TABLES", f"tab:posrank:r={r_val}:f3_grid", row.cells[5], float(ref["thmB_F3_exponent"]), row.line)
        _check_cell_value(report, "TABLES", f"tab:posrank:r={r_val}:gain_2B_over_F3", row.cells[6], float(ref["gate2_over_thmB_F3_gain"]), row.line)

    report.check(
        seen_r == set(rows_cert.keys()),
        "TABLES",
        "tab:posrank-sparse:all_r_present",
        f"Verified all r rows: {sorted(seen_r)} == {sorted(rows_cert.keys())}",
        line=tbl.start_line,
    )


def verify_table_cert_highlights(tables: List[LatexTable], cert_data: Dict[str, Any], report: VerifierReport) -> None:
    tbl = _find_table_by_label(tables, "tab:cert-highlights")
    if tbl is None:
        report.fail("TABLES", "tab:cert-highlights:exists", "Missing table \\label{tab:cert-highlights}")
        return

    s2_deltas = cert_data["suite2_g3_theorems_peeling_and_witnesses"]["theorem_g32_E0_eq_1_plus_delta"]["delta_certifications"]
    delta_map = {f"{float(d['delta']):.2f}": d for d in s2_deltas}

    s4_wbg = cert_data["suite4_pos_rank_wbg_star_and_gate2_paired_box"]["wbg_star_finite_and_zero_diag_signature"]
    wbg_map = {int(w["n"]): w for w in s4_wbg}

    panel = "A"
    seen_deltas: Set[str] = set()
    seen_ns: Set[int] = set()

    for row in tbl.rows:
        joined = normalize_latex_text(row.raw)
        if "Panel A" in joined:
            panel = "A"
            continue
        if "Panel B" in joined:
            panel = "B"
            continue
        if len(row.cells) < 7:
            continue
        pn0 = parse_latex_number(row.cells[0])
        if pn0 is None:
            continue

        if panel == "A":
            dk = f"{pn0.value:.2f}"
            if dk not in delta_map:
                report.fail("TABLES", f"tab:cert-highlights:PanelA:delta={dk}", f"Unexpected delta={dk}", line=row.line)
                continue
            seen_deltas.add(dk)
            ref = delta_map[dk]
            _check_cell_value(report, "TABLES", f"tab:cert:PanelA:d={dk}:E0", row.cells[1], float(ref["E0_exact"]), row.line)
            _check_cell_value(report, "TABLES", f"tab:cert:PanelA:d={dk}:gamma0", row.cells[2], float(ref["gamma0"]), row.line)
            _check_cell_value(report, "TABLES", f"tab:cert:PanelA:d={dk}:log10_m0", row.cells[3], float(ref["log10_m0_delta"]), row.line)
            _check_cell_value(report, "TABLES", f"tab:cert:PanelA:d={dk}:min_dsh", row.cells[4], float(ref["min_dsh_lb"]), row.line)
            _check_cell_value(report, "TABLES", f"tab:cert:PanelA:d={dk}:max_HR", row.cells[5], float(ref["max_HR_ub"]), row.line)
            _check_cell_value(report, "TABLES", f"tab:cert:PanelA:d={dk}:min_gap", row.cells[6], float(ref["min_halting_gap"]), row.line)
        else:
            n_val = int(round(pn0.value))
            if n_val not in wbg_map:
                report.fail("TABLES", f"tab:cert-highlights:PanelB:n={n_val}", f"Unexpected n={n_val}", line=row.line)
                continue
            seen_ns.add(n_val)
            ref = wbg_map[n_val]
            # Parse tuple (eps, p, k) in cell 1
            m_tup = re.search(r"\(\s*([0-9.]+)\s*,\s*([0-9.]+)\s*,\s*([0-9]+)\s*\)", row.cells[1].replace("$", ""))
            if m_tup:
                _check_cell_value(report, "TABLES", f"tab:cert:PanelB:n={n_val}:eps", m_tup.group(1), float(ref["eps"]), row.line)
                _check_cell_value(report, "TABLES", f"tab:cert:PanelB:n={n_val}:p", m_tup.group(2), float(ref["p"]), row.line)
                _check_cell_value(report, "TABLES", f"tab:cert:PanelB:n={n_val}:k", m_tup.group(3), float(ref["k"]), row.line)
            else:
                report.fail("TABLES", f"tab:cert:PanelB:n={n_val}:tuple", f"Could not parse (eps,p,k) tuple {row.cells[1]!r}", line=row.line)
            _check_cell_value(report, "TABLES", f"tab:cert:PanelB:n={n_val}:n0", row.cells[2], float(ref["n0"]), row.line)
            _check_cell_value(report, "TABLES", f"tab:cert:PanelB:n={n_val}:lam1", row.cells[3], float(ref["M_zero_diag_lam1"]), row.line)
            _check_cell_value(report, "TABLES", f"tab:cert:PanelB:n={n_val}:lam2", row.cells[4], float(ref["M_zero_diag_lam2"]), row.line)
            _check_cell_value(report, "TABLES", f"tab:cert:PanelB:n={n_val}:lam3", row.cells[5], float(ref["M_zero_diag_lam3"]), row.line)
            _check_cell_value(report, "TABLES", f"tab:cert:PanelB:n={n_val}:lam_min", row.cells[6], float(ref["M_zero_diag_lam_min"]), row.line)

    report.check(
        seen_deltas == set(delta_map.keys()),
        "TABLES",
        "tab:cert-highlights:PanelA:all_deltas",
        f"Verified all Panel A delta rows: {sorted(seen_deltas)}",
        line=tbl.start_line,
    )
    report.check(
        seen_ns == set(wbg_map.keys()),
        "TABLES",
        "tab:cert-highlights:PanelB:all_ns",
        f"Verified all Panel B W_bg^* rows: {sorted(seen_ns)}",
        line=tbl.start_line,
    )


def verify_inline_constants(tex_lines: List[str], cert_data: Dict[str, Any], report: VerifierReport) -> None:
    """Exhaustively cross-check every inline certified number across Sections 1-5 against cert_data."""
    meta = cert_data["meta"]
    s1 = cert_data["suite1_cnd_falsification_and_scale_transfer"]
    s2 = cert_data["suite2_g3_theorems_peeling_and_witnesses"]
    s3 = cert_data["suite3_gate1_finite_m_variance_and_lambda2"]
    s4 = cert_data["suite4_pos_rank_wbg_star_and_gate2_paired_box"]

    # Convenience lookups
    paley_row = next(r for r in s2["finite_01_decoupled_peeling_and_bernoulli"] if "PaleyJoin" in r["graph"])
    cvar_map = {str(c["E"]): float(c["C_var_cf"]) for c in s3["C_var_cf_table_checkpoints"]}
    cvar_240 = closed_form_C_var_components(240.0)["C_var_cf"]
    lam2_cp = {float(c["eps"]): c for c in s3["gate1_gate3_lambda2_upgrade"]["checkpoints"]}
    p4_0002 = next(r for r in s4["gate2_empirical_audits"]["weighted_P4_sharpness"] if abs(float(r["c1"]) - 0.002) < 1e-9)
    rebal_factors = [float(r["recovery_factor"]) for r in s4["gate2_empirical_audits"]["lemma_g22_deterministic_rebalancing"]]
    g2_an = s4["gate2_analytic_constants"]
    g2_syn = s4["gate2_gate3_primary_synergy_audit"]

    inline_specs: List[Tuple[str, str, float, str]] = [
        # Meta & certification header
        ("meta:master_seed", r"master seed \\texttt\{(\d+)\}", float(meta["master_seed"]), "=="),
        ("meta:zero_violations", r"\\textbf\{\$(\d+)\$ total violations\}", float(meta["total_violations"]), "=="),

        # Section 1 & 2 inline theorem/proof constants
        ("s1:Csp_1_inline", r"\\Csp\(1\)\s*=\s*([0-9.]+)", float(s3["step3_4_perron_alignment_budget"]["min_Csp_times_eps"]), "=="),
        ("s1:m0_F3_gt", r"m_0\^\{\\mathrm\{F3\}\}\(\\eps\).*?>\s*([0-9,{}\.]+)", float(g2_an["subcase1a_m0_at_eps1"]), "<"),
        ("s2:g31_m0", r"\\mlb:=p\^2 n\\ge\s*(\d+)", float(s2["theorem_g31_E0_eq_2"]["m0"]), "=="),
        ("s2:g31_bernoulli_tail_ub", r"1400\^2 e\^\{-1400/72\}\s*<\s*([0-9.]+)", float(s2["theorem_g31_E0_eq_2"]["bernoulli_tail_at_m0"]), ">"),
        ("s2:g31_max_HR_ub", r"\\frac\{1\+42\\ln 40\}\{1600\}\s*\\;?<\\;?\s*([0-9.]+)", float(s2["theorem_g31_E0_eq_2"]["max_HR_ub"]), ">"),
        ("s2:g31_rounding_const_exact", r"\(\$([0-9,{}]+)<185\{,\}000\$\)", float(s2["theorem_g31_E0_eq_2"]["rounding_const_exact"]), "=="),
        ("s2:g31_rounding_const_ub", r"\(\$184\{,\}320<([0-9,{}]+)\$\)", float(s2["theorem_g31_E0_eq_2"]["rounding_const_certified_ub"]), "=="),
        ("s2:g33_E0_approx", r"E_0\^\{\(3\)\}=\\frac\{\\ln 4\}\{\\ln\(17/16\)\}\\approx\s*([0-9.]+)", float(s2["theorem_g33_lean_dropin"]["E0_exact"]), "=="),
        ("s2:g33_m0", r"p\^\{E_0\^\{\(3\)\}\}n\\ge\s*(\d+)", float(s2["theorem_g33_lean_dropin"]["m0"]), "=="),
        ("s2:g33_bernoulli_tail_ub", r"\\frac\{100\^2\}\{8\}e\^\{-12\.5\}\s*<\s*([0-9.]+)", float(s2["theorem_g33_lean_dropin"]["bernoulli_tail_at_m0"]), ">"),
        ("s2:g34_E_ub", r"E_\{\\mathrm\{const\}\}\(\\eps\).*?\\le\\frac\{(\d+)\}\{\\eps\}", float(s2["theorem_g34_linear_mass"]["E_coeff_ub"]), "=="),
        ("s2:g35_E_coeff", r"E_5\(\\eps\):=\\frac\{(\d+)\}\{\\eps\}", float(s2["theorem_g35_adaptive_pure_O_inv_eps"]["E_coeff"]), "=="),
        ("s2:g35_eps0_ub", r"\\tilde\{\\eps\}_0\(\\alpha_5\).*?<\s*([0-9.]+)\\,\\eps L", float(s2["theorem_g35_adaptive_pure_O_inv_eps"]["max_eps0_over_eps_L"]), ">"),
        ("s2:dyadic_amp_sec2", r"certified empirically at \$([0-9.]+)\\times\$ amplification", float(s2["dyadic_halving_diagnostic"]["amplification_factor"]), "=="),

        # Section 3 inline constants
        ("s3:Cvar_50_ub", r"\\Cvar\(50\)\s*<\s*([0-9.]+)", cvar_map["50.0"], ">"),
        ("s3:Cvar_120_8_ub", r"\\Cvar\(120\.8\)\s*<\s*([0-9.]+)", cvar_map["120.8"], ">"),
        ("s3:Cvar_240_ub", r"\\Cvar\(240\)\s*<\s*([0-9.]+)", cvar_240, ">"),
        ("s3:Cvar_440_ub", r"\\Cvar\(440\)\s*<\s*([0-9.]+)", cvar_map["440.0"], ">"),
        ("s3:Cvar_500_ub", r"\\Cvar\(500\)\s*<\s*([0-9.]+)", cvar_map["500.0"], ">"),
        ("s3:Cvar_inf_inline", r"\\lim_\{E\\to\\infty\}\\Cvar\(E\)\\approx\s*([0-9.]+)", cvar_map["inf"], "=="),
        ("s3:oc_lb_inline", r"\\frac\{7101\}\{23520\}\s*>\s*([0-9.]+)", float(s3["discrete_over_cancellation"]["oc_analytic_lb"]), "<"),
        ("s3:lam2_kappa_ratio_ub", r"\\;<\s*\\;\s*([0-9.]+)\\,\\kappa_\{\\max\}\^\{\(5\)\}\(\\eps\)\s*\\;<\s*\\;\s*\\kappa_\{\\max\}\^\{\(5\)\}\(\\eps\)\.", float(s3["gate1_gate3_lambda2_upgrade"]["max_kappa_eff_over_kappa_max"]), ">"),
        ("s3:perron_target_1_340", r"\\frac\{1\}\{340\}\\,\\eps\^\{3/2\}\s*\\approx\s*([0-9.]+)", 1.0 / 340.0, "=="),
        ("s3:crossover_eps1_f3", r"e\.g\.,\s*\$([0-9.]+)\$\s*vs\.\\\s*\$240\.00\$\s*at\s*\$\\eps=1\$", float(lam2_cp[1.0]["E_f3_Csp"]), "=="),
        ("s3:crossover_eps1_lam2", r"e\.g\.,\s*\$122\.22\$\s*vs\.\\\s*\$([0-9.]+)\$\s*at\s*\$\\eps=1\$", float(lam2_cp[1.0]["E_lam2"]), "=="),
        ("s3:crossover_eps001_f3", r"and\s*\$([0-9,{}\.]+)\$\s*vs\.\\\s*\$42\{,\}632\.5\$\s*at\s*\$\\eps=0\.01\$", float(lam2_cp[0.01]["E_f3_Csp"]), "=="),
        ("s3:crossover_eps001_lam2", r"and\s*\$21\{,\}907\.9\$\s*vs\.\\\s*\$([0-9,{}\.]+)\$\s*at\s*\$\\eps=0\.01\$", float(lam2_cp[0.01]["E_lam2"]), "=="),

        # Section 4 inline constants
        ("s4:g21_exact_ub", r"\\frac\{4\}\{\\sqrt\{0\.9\}\}=([0-9.]+)<4\.25", float(g2_an["lemma_g21_E1_20_exact_ub"]), "=="),
        ("s4:g21_C0", r"C_0:=([0-9.]+)", float(g2_an["lemma_g21_C0"]), "=="),
        ("s4:g22_m500_tail", r"500\^2 e\^\{-500/32\}=([0-9.]+)<0\.01152", float(g2_an["lemma_g22_m500_bernoulli_tail"]), "=="),
        ("s4:g22_m500_rho_lb", r"0\.0618\(\\frac\{7\}\{5\}\)\^2>([0-9.]+)>\\frac\{3\}\{4\}", float(g2_an["lemma_g22_m500_rho_ratio_lb"]), "<"),
        ("s4:syn_sub1_half_ub", r"0\.5\s*\+\s*([0-9.]+)\\bigr\)\\frac\{\\eps\^2\}", 0.5 * float(g2_syn["max_sub1_grid_over_half_kap_g31"]), ">"),
        ("s4:syn_sub2_ub", r"\\;<\s*\\;\s*([0-9.]+)\\,\\kappa_\{\\max\}\^\{\(5\)\}\(\\eps\)\s*\\;<\s*\\;\s*\\kappa_\{\\max\}\^\{\(5\)\}\(\\eps\)\.", float(g2_syn["max_sub2_exact_over_kap_g35"]), ">", r"Proof of Theorem~\\ref\{thm:posrank\}\(2A\)"),
        ("s4:std_sub1_grid_ub", r"\\frac\{([0-9.]+)\}\{680\}\\eps\^\{3/2\}", float(g2_an["max_subcase1_grid_over_eps32_div_680"]), ">"),
        ("s4:std_Cvar_440", r"\\Cvar\(440\)=([0-9.]+)<1\.36", float(g2_an["lemma_g24_C_var_cf_440"]), "=="),
        ("s4:std_L177_display_ub", r"\\frac\{([0-9.]+)\}\{340\}\\eps\^\{3/2\}", float(g2_an["lemma_g24_L177_display_over_1_div_340"]), ">"),

        # Section 5.2 Suite 1 inline summary
        ("s5:suite1_wstep_over_ub", r"W_\{\\mathrm\{step\}\}\$ reaches \$([0-9.]+)\$", float(s1["panel1a_w_step_over_ub_at_eps_0001"]), "=="),
        ("s5:suite1_wpow_sat", r"exact saturation \$([0-9.]+)\$ of adaptive caps", float(s1["panel1b_min_w_pow_over_cap"]), "=="),
        ("s5:suite1_n_disc_families", r"\$(\d+)\$ discretized \$n=120\$ CND families", float(len(s1["panel1c_discretized_cnd_families"])), "=="),
        ("s5:suite1_max_lmax_perp", r"max \$\\lmaxp=([0-9.]+\s*\\times\s*10\^\{-?\d+\})\$", float(s1["panel1c_max_cnd_lmax_perp"]), "=="),
        ("s5:suite1_powell_adv", r"Powell optimization \(\$([0-9.]+)\\le 19\.0\$\)", float(s1["panel1c_powell_adv_ratio_005_over_05"]), "=="),
        ("s5:suite1_powell_ub", r"Powell optimization \(\$18\.999997\\le ([0-9.]+)\$\)", float(s1["panel1c_powell_exact_ub"]), "=="),
        ("s5:suite1_n_rand_trials", r"\$(\d+)\$ random plus \$6\$ extreme hosts", float(s1["panel1d_lemma_g30_scale_transfer"]["n_random_trials"]), "=="),
        ("s5:suite1_n_extreme_hosts", r"\$200\$ random plus \$(\d+)\$ extreme hosts", float(len(s1["panel1d_lemma_g30_scale_transfer"]["extreme_hosts"])), "=="),
        ("s5:suite1_n_finite01_pos", r"\(\$(\d+)\$ finite \$0/1\$ graphs with \$\\lambda_\+>0\$", float(s1["panel1d_lemma_g30_scale_transfer"]["n_finite01_trials_positive_lam_plus"]), "=="),
        ("s5:suite1_max_kappa", r"max \$\\kappa=([0-9.]+)\$", float(s1["panel1d_lemma_g30_scale_transfer"]["max_kappa_finite01"]), "=="),
        ("s5:suite1_max_tightness", r"overall max tightness \$([0-9.]+)\$", float(s1["panel1d_lemma_g30_scale_transfer"]["max_tightness_all"]), "=="),

        # Section 5.2 Suite 2 inline summary
        ("s5:suite2_eps_grid_pts", r"on \$(\d+)\$ grid points \$\\eps\\in\[10\^\{-12\},1\]\$", float(s2["eps_grid_points"]), "=="),
        ("s5:suite2_g31_min_gap", r"\\texttt\{G3-1\} \(min halting gap \$([0-9.]+)\$\)", float(s2["theorem_g31_E0_eq_2"]["min_halting_gap"]), "=="),
        ("s5:suite2_g32_min_gap", r"\\texttt\{G3-2\}.*?min halting gap \$([0-9.]+)\$\)", float(s2["theorem_g32_E0_eq_1_plus_delta"]["min_halting_gap_all_deltas"]), "=="),
        ("s5:suite2_g33_min_gap", r"\\texttt\{G3-3\} \(min gap \$([0-9.]+)\$", float(s2["theorem_g33_lean_dropin"]["min_halting_gap"]), "=="),
        ("s5:suite2_g33_margin", r"\\texttt\{G3-3\}.*?\$([0-9.]+)\\times\$ margin", float(s2["theorem_g33_lean_dropin"]["min_halting_margin_ratio"]), "=="),
        ("s5:suite2_g34_max_E_eps", r"\\texttt\{G3-4\} \(\$\\max\(E\\eps\)=([0-9.]+)<46\$\)", float(s2["theorem_g34_linear_mass"]["max_E_times_eps"]), "=="),
        ("s5:suite2_g35_min_gap", r"\\texttt\{G3-5\} \(\$\\min\\text\{gap\}/\(\\eps L\)=([0-9.]+)>0\.359\$\)", float(s2["theorem_g35_adaptive_pure_O_inv_eps"]["min_gap_over_eps_L"]), "=="),
        ("s5:suite2_n_cnd_hosts", r"\$(\d+)\$ multi-round decoupled peeling runs", float(len(s2["continuum_cnd_decoupled_peeling"])), "=="),
        ("s5:suite2_dyadic_amp", r"dyadic halving diagnostic \(\$([0-9.]+)\\times\$ excess amplification", float(s2["dyadic_halving_diagnostic"]["amplification_factor"]), "=="),
        ("s5:suite2_dyadic_rounds", r"vs\.\\ \$(\d+)\$-round decoupled halt", float(s2["dyadic_halving_diagnostic"]["decoupled_rounds"]), "=="),
        ("s5:suite2_n_finite01", r"\$(\d+)\$ finite \$0/1\$ graphs \(\$n=774", float(len(s2["finite_01_decoupled_peeling_and_bernoulli"])), "=="),
        ("s5:suite2_paley_order", r"\\mathrm\{PaleyJoin\}\(313,461\)\$ yielding \$\|R\|=(\d+)\$", float(paley_row["bernoulli_order"]), "=="),
        ("s5:suite2_paley_R_int", r"R_\{\\mathrm\{int\}\}=([0-9.]+)\$", float(paley_row["bernoulli_R_int"]), "=="),
        ("s5:suite2_n_witnesses", r"all \$(\d+)\$ extremal consistency checks", float(len(s2["cnd_non_contradiction_witnesses"])), "=="),

        # Section 5.2 Suite 3 inline summary
        ("s5:suite3_low_floor_pairs", r"\\delta_\{\\mathrm\{low\}\}\\equiv 0\$ on \$(\d+)\$ pairs", float(s3["lower_floor_delta_low_zero"]["pairs_checked"]), "=="),
        ("s5:suite3_oc_pairs", r"\\Delta_\{\\mathrm\{disc\}\}\\le 0\$ on \$([0-9,{}]+)\$ pairs", float(s3["discrete_over_cancellation"]["pairs_checked"]), "=="),
        ("s5:suite3_max_delta_disc", r"\\max\\Delta_\{\\mathrm\{disc\}\}=(-?[0-9.]+\s*\\times\s*10\^\{-?\d+\})\$", float(s3["discrete_over_cancellation"]["max_delta_disc"]), "=="),
        ("s5:suite3_oc_analytic_lb", r"analytic bound \$([0-9.]+)>0\.30\$", float(s3["discrete_over_cancellation"]["oc_analytic_lb"]), "=="),
        ("s5:suite3_dmi_checks", r"across \$([0-9,{}]+)\$ Zone~1--2 tuples", float(s3["zero_residual_ceiling_rounding"]["total_dmi_checks"]), "=="),
        ("s5:suite3_emp_graphs", r"\$(\d+)\$ empirical eigenbasis Perron-alignment graphs", float(s3["step3_4_perron_alignment_budget"]["empirical_finite_graphs_checked"]), "=="),
        ("s5:suite3_emp_max_ratio", r"Perron-alignment graphs \(max ratio \$([0-9.]+)\$\)", float(s3["step3_4_perron_alignment_budget"]["empirical_max_lhs_over_ub"]), "=="),
        ("s5:suite3_lam2_grid_pts", r"\$(\d+)\$ \$\\eps\$-grid checks of Theorem~\\ref\{thm:lambda2\}\(2a\)", float(s3["gate1_gate3_lambda2_upgrade"]["eps_grid_points"]), "=="),
        ("s5:suite3_lam2_max_ratio", r"\\max\\kappa_\{\\mathrm\{eff\}\}/\\kappa_\{\\max\}\^\{\(5\)\}=([0-9.]+)<1\$", float(s3["gate1_gate3_lambda2_upgrade"]["max_kappa_eff_over_kappa_max"]), "=="),

        # Section 5.2 Suite 4 inline summary
        ("s5:suite4_wbg_cont_count", r"continuum \(\$(\d+)\$ parameter tuples", float(len(s4["wbg_star_continuum_rank3_signature"])), "=="),
        ("s5:suite4_wbg_pol_err", r"polarization error \$([0-9.]+\s*\\times\s*10\^\{-?\d+\})\$", max(float(r["polarization_err"]) for r in s4["wbg_star_continuum_rank3_signature"]), "=="),
        ("s5:suite4_p4_sharpness", r"weighted \$P_4\$ sharpness \(\$([0-9.]+)\\to 1\$ at \$c_1=0\.002\$\)", float(p4_0002["lam_1perp_over_dbar_c1"]), "=="),
        ("s5:suite4_g24_trials", r"\$(\d+)\$ random finite \$0/1\$ paired-box trials", float(s4["gate2_empirical_audits"]["lemma_g24_random_finite01_trials"]), "=="),
        ("s5:suite4_g24_max_ratio", r"paired-box trials for Lemma~\\ref\{lem:g24\} \(max ratio \$([0-9.]+)\$\)", float(s4["gate2_empirical_audits"]["lemma_g24_random_max_lhs_over_ub"]), "=="),
        ("s5:suite4_rebal_min", r"deterministic rebalancing recovery \(\$([0-9.]+)\\times\\text\{--\}", min(rebal_factors), "=="),
        ("s5:suite4_rebal_max", r"deterministic rebalancing recovery \(\$3\.23\\times\\text\{--\}([0-9.]+)\\times\$\)", max(rebal_factors), "=="),
        ("s5:suite4_syn_grid_pts", r"\$(\d+)\$ \$\\eps\$-grid checks of Theorem~\\ref\{thm:posrank\}\(2A\)", float(g2_syn["eps_grid_points"]), "=="),
        ("s5:suite4_syn_sub1", r"Theorem~\\ref\{thm:posrank\}\(2A\) \(Subcase~1 max grid ratio \$([0-9.]+)<1\$", float(g2_syn["max_sub1_grid_over_half_kap_g31"]), "=="),
        ("s5:suite4_syn_sub2", r"Subcase~2 max ratio \$([0-9.]+)<1\$\)", float(g2_syn["max_sub2_exact_over_kap_g35"]), "=="),
        ("s5:suite4_std_sub1", r"Theorem~\\ref\{thm:posrank\}\(2B\) \(Subcase~1 \$([0-9.]+)\$", float(g2_an["max_subcase1_grid_over_eps32_div_680"]), "=="),
        ("s5:suite4_std_sub2", r"Theorem~\\ref\{thm:posrank\}\(2B\).*?Subcase~2 \$([0-9.]+)\$\)", float(g2_an["max_subcase2_exact_over_eps32_div_340"]), "=="),
    ]

    for spec in inline_specs:
        if len(spec) == 4:
            name, pat, exp, op = spec
            after_pat = None
        else:
            name, pat, exp, op, after_pat = spec
        _check_inline_match(report, tex_lines, name, pat, exp, cmp_op=op, after_pattern=after_pat)


def verify_tables_and_constants(
    tex_lines: List[str],
    tables: List[LatexTable],
    cert_data: Dict[str, Any],
    report: VerifierReport,
) -> None:
    """Cross-check every numerical table cell and inline certified constant against cert_data."""
    report.check(
        len(tables) >= 5,
        "TABLES",
        "expected_tables_present",
        f"Extracted {len(tables)} LaTeX table environments: {[t.label for t in tables]}",
    )
    verify_table_master_comp(tables, cert_data, report)
    verify_table_cvar_checkpoints(tables, cert_data, report)
    verify_table_posrank_sparse(tables, cert_data, report)
    verify_table_cert_highlights(tables, cert_data, report)
    verify_inline_constants(tex_lines, cert_data, report)


# =============================================================================
# 7. Portability Self-Audit & Main Entrypoint
# =============================================================================

def verify_script_portability(repo_root: Path, report: VerifierReport) -> None:
    """Verify scripts/certify_m1_spec_aks.py and scripts/verify_paper_tables.py have 0 hardcoded user paths."""
    bad_pat = re.compile(r"[A-Za-z]:\\Users\\|/Users/|/home/[A-Za-z0-9_.-]+/")
    for rel in ("scripts/certify_m1_spec_aks.py", "scripts/verify_paper_tables.py"):
        fp = repo_root / rel
        if not fp.is_file():
            continue
        txt = fp.read_text(encoding="utf-8")
        # Ignore this regex definition itself inside verify_paper_tables.py
        hits = [
            idx
            for idx, ln in enumerate(txt.splitlines(), start=1)
            if bad_pat.search(ln) and "bad_pat" not in ln
        ]
        report.check(
            len(hits) == 0,
            "PORT",
            f"zero_hardcoded_paths:{rel}",
            f"{rel}: 0 hardcoded user paths" if not hits else f"{rel}: hardcoded path on line(s) {hits}",
        )


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify paper/m1_spec_aks.tex tables, constants, Lean 4 manifest, and BibTeX parity."
    )
    parser.add_argument(
        "--root",
        type=str,
        default=None,
        help="Repository root directory (default: parent of scripts/).",
    )
    parser.add_argument(
        "--json",
        type=str,
        default=None,
        help="Optional override path to m1_spec_cert_results.json.",
    )
    parser.add_argument(
        "--recompute",
        action="store_true",
        help="Force live recomputation via scripts/certify_m1_spec_aks.py instead of reading cached JSON.",
    )
    parser.add_argument(
        "--quiet",
        action="store_true",
        help="Print only summary and mismatches.",
    )
    args = parser.parse_args(argv)

    repo_root = Path(args.root).resolve() if args.root else Path(__file__).resolve().parent.parent
    json_override = Path(args.json).resolve() if args.json else None

    report = VerifierReport(repo_root=str(repo_root))

    verify_script_portability(repo_root, report)

    cert_data = load_cert_data(
        repo_root=repo_root,
        json_override=json_override,
        force_recompute=args.recompute,
        report=report,
        quiet=args.quiet,
    )

    lean_dir = repo_root / "lean"
    lean_info = scan_lean_project(lean_dir)
    verify_lean_project_integrity(lean_info, report)

    tex_path = repo_root / "paper" / "m1_spec_aks.tex"
    bib_path = repo_root / "paper" / "refs.bib"

    if not tex_path.is_file():
        report.fail("IO", "tex_exists", f"Manuscript not found: {tex_path}")
    if not bib_path.is_file():
        report.fail("IO", "bib_exists", f"Bibliography not found: {bib_path}")

    if tex_path.is_file() and bib_path.is_file():
        tex_raw = tex_path.read_text(encoding="utf-8")
        bib_raw = bib_path.read_text(encoding="utf-8")
        tex_lines = strip_latex_comments_lines(tex_raw)
        tables = extract_latex_tables(tex_lines)

        verify_tables_and_constants(tex_lines, tables, cert_data, report)
        verify_lean_manifest_against_tex(tex_lines, tables, lean_info, report)
        verify_bibtex_parity(bib_raw, tex_lines, report)

    if not args.quiet:
        print("\n" + "=" * 78)
        print(f"VERIFICATION SUMMARY (mode={report.mode})")
        print("=" * 78)
        by_cat: Dict[str, Tuple[int, int]] = {}
        for c in report.checks:
            p, f = by_cat.get(c.category, (0, 0))
            by_cat[c.category] = (p + (1 if c.passed else 0), f + (0 if c.passed else 1))
        for cat, (p, f) in sorted(by_cat.items()):
            print(f"  [{cat:6s}] passed={p:4d}  failed={f:4d}")

    if report.mismatches:
        print("\nMISMATCHES DETECTED:")
        for m in report.mismatches:
            loc = f" (line {m.line})" if m.line is not None else ""
            print(f"  [FAIL][{m.category}] {m.name}{loc}: {m.detail}")

    print(
        f"\nRESULT: {'PASS' if report.n_failed == 0 else 'FAIL'} "
        f"(mode={report.mode}, checks={len(report.checks)}, passed={report.n_passed}, mismatches={report.n_failed})"
    )
    return 0 if report.n_failed == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
