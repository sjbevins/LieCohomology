#!/usr/bin/env python3
"""Export pure-Markdown monograph + YAML theorems into portable .md and .tex editions.

Outputs (deterministic, LF, UTF-8 no-BOM):
  - wiki/public/exports/pages/<slug>.md
  - wiki/public/exports/LieCohomology-Monograph.md
  - wiki/public/exports/LieCohomology-Monograph.tex

Note: Reuses parsing helpers from scripts/compile_monograph.py so page slugs and
directive handling stay 100% consistent with the compiled Astro Starlight wiki.
"""

from __future__ import annotations

import json
import pathlib
import re
import sys
from typing import Any

# Import sibling module reliably regardless of cwd.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import compile_monograph as cm  # noqa: E402

ROOT = cm.ROOT
MONOGRAPH_DIR = cm.MONOGRAPH_DIR
EXPORTS_DIR = ROOT / "wiki" / "public" / "exports"
PAGES_DIR = EXPORTS_DIR / "pages"
CERTS_PATH = ROOT / "wiki" / "public" / "data" / "lean-certs.json"
LIVE_SITE = "https://sjbevins.github.io/LieCohomology"

# Reading order for the standalone book (matches Starlight sidebar).
BOOK_PARTS: list[tuple[str, list[str]]] = [
    (
        "Part I — Guide & Architecture",
        [
            "guide/getting-started.md",
            "guide/codebase-map.md",
            "guide/conventions.md",
            "guide/architecture.md",
            "guide/roadmap.md",
            "guide/contributing-lean.md",
        ],
    ),
    (
        "Part II — Literature & Formalized Theorems",
        [
            "literature/index.md",
            "literature/theorem-index.md",
            "literature/foundational.md",
            "literature/dani-mainkar-and-essential.md",
            "literature/hypergraphs-aldi-bevins.md",
            "literature/path-graphs-2611-17014.md",
            "literature/recent-2026.md",
        ],
    ),
    (
        "Part III — Examples, Atlas & GraphLieDB Gateway",
        [
            "examples/index.md",
            "examples/cohomology-rings-gateway.md",
            "examples/graph-atlas.md",
            "examples/worked-heisenberg-p2.md",
            "examples/worked-dixmier-p3.md",
            "examples/comparing-families.md",
            "examples/rank-certificates.md",
        ],
    ),
    (
        "Part IV — Interactive Lab",
        [
            "examples/explorer.md",
        ],
    ),
]


def page_live_url(rel: pathlib.PurePosixPath, fm: dict[str, Any]) -> str:
    if fm.get("slug"):
        s = str(fm["slug"]).strip("/")
    else:
        s = rel.with_suffix("").as_posix()
        if s == "index":
            return f"{LIVE_SITE}/"
        if s.endswith("/index"):
            s = s[:-6]
        elif s.endswith("/README"):
            s = s[:-7]
    return f"{LIVE_SITE}/{s}/"


def resolve_md_body(
    rel: pathlib.PurePosixPath,
    fm: dict[str, Any],
    body: str,
    theorems_by_id: dict[str, dict[str, Any]],
    stats: dict[str, Any],
) -> tuple[str, list[dict[str, Any]]]:
    """Flatten directives to pure portable CommonMark; also return structured theorem metadata."""
    lines = body.split("\n")
    out: list[str] = []
    found_theorems: list[dict[str, Any]] = []
    live_url = page_live_url(rel, fm)
    branch = str(stats.get("branch", cm.GH_BRANCH))
    fence: str | None = None
    i = 0

    while i < len(lines):
        ln = lines[i]
        st = ln.strip()
        fm_match = re.match(r"^(\s*)(```+|~~~+)", ln)
        if fm_match:
            tok = fm_match.group(2)
            if fence is None:
                fence = tok
            elif st.startswith(fence):
                fence = None
            out.append(ln)
            i += 1
            continue
        if fence is not None:
            out.append(ln)
            i += 1
            continue

        if st.startswith(":::theorem{") and st.endswith("}"):
            attrs = cm.parse_attrs(st[len(":::theorem{") : -1])
            inner, i = cm.parse_block_close(lines, i + 1, ":::")
            tid = attrs.get("id")
            t = theorems_by_id.get(tid, {}) if tid else {}
            kind = attrs.get("kind", "Theorem")
            title = attrs.get("title", t.get("title", ""))
            citation = attrs.get("citation") or (
                f"{t['paper']}, {t['number']}" if t.get("paper") else ""
            )
            status = attrs.get("status", t.get("status", "verified"))
            hyp = attrs.get("hypothesis", t.get("fieldHypothesis", ""))
            decls = attrs.get("leanDecl") or ", ".join(t.get("leanDecl") or [])
            lfile = attrs.get("leanFile") or t.get("leanFile", "")
            found_theorems.append(
                {
                    "id": tid or "",
                    "kind": kind,
                    "title": title,
                    "citation": citation,
                    "status": status,
                    "hyp": hyp,
                    "decls": decls,
                    "file": lfile,
                }
            )
            header = f"**{kind}"
            if title:
                header += f" — {title}"
            header += "**"
            if citation:
                header += f" ({citation})"
            meta = [f"Status: {status}"]
            if hyp:
                meta.append(f"Hypothesis: {hyp}")
            out.append(f"> {header}  ")
            out.append(f"> *{' · '.join(meta)}*")
            out.append(">")
            for bl in inner:
                bl_s, _ = cm.subst_stats(bl, stats, jsx=False)
                out.append(f"> {bl_s}" if bl_s.strip() else ">")
            if decls or lfile:
                out.append(">")
                src_note = []
                if decls:
                    src_note.append(f"Lean: `{decls}`")
                if lfile:
                    url = f"{cm.GH_REPO}/blob/{branch}/LieCohomology/{lfile}"
                    src_note.append(f"[`LieCohomology/{lfile}`]({url})")
                out.append("> *" + " — ".join(src_note) + "*")
            out.append("")
            continue

        if st == "::::tabs":
            inner, i = cm.parse_block_close(lines, i + 1, "::::")
            j = 0
            while j < len(inner):
                tst = inner[j].strip()
                tm = re.match(r"^:::tab\{([^}]*)\}$", tst)
                if tm:
                    label = cm.parse_attrs(tm.group(1)).get("label", "Tab")
                    tinner, j = cm.parse_block_close(inner, j + 1, ":::")
                    out.append(f"**{label}**")
                    out.append("")
                    out.extend(tinner)
                    out.append("")
                else:
                    if tst:
                        out.append(inner[j])
                    j += 1
            continue

        if st.startswith(":::hero{") and st.endswith("}"):
            attrs = cm.parse_attrs(st[len(":::hero{") : -1])
            inner, i = cm.parse_block_close(lines, i + 1, ":::")
            eb, _ = cm.subst_stats(attrs.get("eyebrow", ""), stats, jsx=False)
            out.append(f"*{eb}*")
            out.append("")
            for ln2 in inner:
                st2 = ln2.strip()
                if not st2:
                    continue
                st2, _ = cm.subst_stats(st2, stats, jsx=False)
                st2 = re.sub(r"\s*\{\.primary\}", "", st2)
                out.append(st2)
            out.append("")
            continue

        if st.startswith(":::exports{") and st.endswith("}"):
            attrs = cm.parse_attrs(st[len(":::exports{") : -1])
            inner, i = cm.parse_block_close(lines, i + 1, ":::")
            out.append(f"## {attrs.get('title', 'Portable Monograph Exports')}")
            out.append("")
            for ln2 in inner:
                out.append(ln2.replace("/LieCohomology/", f"{LIVE_SITE}/"))
            out.append("")
            continue

        if st == ":::cards":
            inner, i = cm.parse_block_close(lines, i + 1, ":::")
            j = 0
            while j < len(inner):
                cs = inner[j].strip()
                m = re.match(r"^::::card\{([^}]*)\}$", cs)
                if not m:
                    j += 1
                    continue
                cattrs = cm.parse_attrs(m.group(1))
                clines, j = cm.parse_block_close(inner, j + 1, "::::")
                href = cattrs.get("href", "").replace("/LieCohomology/", f"{LIVE_SITE}/")
                title = cattrs.get("title", "")
                kicker = cattrs.get("kicker", "")
                out.append(f"- **[{title}]({href})** *({kicker})*")
                for cl in clines:
                    cst = cl.strip()
                    if not cst:
                        continue
                    cst = cst.replace("/LieCohomology/", f"{LIVE_SITE}/")
                    out.append(f"  {cst}" if cst.startswith("- ") else f"  {cst}")
            out.append("")
            continue

        if st.startswith(":::section{") and st.endswith("}"):
            attrs = cm.parse_attrs(st[len(":::section{") : -1])
            inner, i = cm.parse_block_close(lines, i + 1, ":::")
            out.append(f"## {attrs.get('title', '')}")
            out.append("")
            if attrs.get("lead"):
                out.append(attrs["lead"])
                out.append("")
            for ln2 in inner:
                s2 = ln2.strip()
                if s2 in ("::::pillars", "::::"):
                    continue
                out.append(ln2)
            out.append("")
            continue

        if st.startswith(":::banner{") and st.endswith("}"):
            attrs = cm.parse_attrs(st[len(":::banner{") : -1])
            inner, i = cm.parse_block_close(lines, i + 1, ":::")
            out.append(f"## {attrs.get('title', '')} ({attrs.get('badge', '')})")
            out.append("")
            for ln2 in inner:
                l2, _ = cm.subst_stats(ln2, stats, jsx=False)
                out.append(l2)
            out.append("")
            continue

        wm = re.match(r"^<!--\s*widget:\s*([A-Za-z][A-Za-z0-9]*)(.*?)\s*-->$", st)
        if wm:
            wname = wm.group(1)
            out.append(f"> *Interactive component `{wname}` — explore live at [{live_url}]({live_url}).*")
            out.append("")
            i += 1
            continue

        # Rewrite internal site links to absolute URLs for standalone exports.
        ln, _ = cm.subst_stats(ln, stats, jsx=False)
        ln = ln.replace("(/LieCohomology/", f"({LIVE_SITE}/")
        out.append(ln)
        i += 1

    # Collapse 3+ consecutive blank lines.
    collapsed = re.sub(r"\n{3,}", "\n\n", "\n".join(out)).strip("\n") + "\n"
    return collapsed, found_theorems


def slug_anchor(text: str) -> str:
    s = re.sub(r"[^a-z0-9\s-]", "", text.lower())
    return re.sub(r"\s+", "-", s.strip())


# ---------------------- LaTeX conversion ----------------------

UNICODE_LATEX_DECLS: list[tuple[str, str]] = [
    ("00B7", r"\ensuremath{\cdot}"),
    ("00D7", r"\ensuremath{\times}"),
    ("00B1", r"\ensuremath{\pm}"),
    ("00F7", r"\ensuremath{\div}"),
    ("00A0", r"~"),
    ("00AC", r"\ensuremath{\lnot}"),
    ("02B3", r"\ensuremath{^r}"),
    ("207D", r"\ensuremath{^{(}}"),
    ("207E", r"\ensuremath{^{)}}"),
    ("22A4", r"\ensuremath{\top}"),
    ("22A5", r"\ensuremath{\bot}"),
    ("27E6", r"\ensuremath{[\![}"),
    ("27E7", r"\ensuremath{]\!]}"),
    ("29F8", r"/"),
    ("00B9", r"$^1$"),
    ("00B2", r"$^2$"),
    ("00B3", r"$^3$"),
    ("2070", r"$^0$"),
    ("2074", r"$^4$"),
    ("2075", r"$^5$"),
    ("2076", r"$^6$"),
    ("2077", r"$^7$"),
    ("2078", r"$^8$"),
    ("2079", r"$^9$"),
    ("207A", r"$^+$"),
    ("207B", r"$^-$"),
    ("207F", r"$^n$"),
    ("2080", r"$_0$"),
    ("2081", r"$_1$"),
    ("2082", r"$_2$"),
    ("2083", r"$_3$"),
    ("2084", r"$_4$"),
    ("2085", r"$_5$"),
    ("2086", r"$_6$"),
    ("2087", r"$_7$"),
    ("2088", r"$_8$"),
    ("2089", r"$_9$"),
    ("208A", r"$_+$"),
    ("208B", r"$_-$"),
    ("208D", r"$_($"),
    ("208E", r"$_)$"),
    ("2090", r"$_a$"),
    ("2091", r"$_e$"),
    ("2095", r"$_h$"),
    ("2096", r"$_k$"),
    ("2097", r"$_l$"),
    ("2098", r"$_m$"),
    ("2099", r"$_n$"),
    ("209A", r"$_p$"),
    ("209B", r"$_s$"),
    ("209C", r"$_t$"),
    ("1D62", r"$_i$"),
    ("2C7C", r"$_j$"),
    ("1D63", r"$_r$"),
    ("1D65", r"$_v$"),
    ("1D66", r"$_x$"),
    ("2013", r"--"),
    ("2014", r"---"),
    ("2018", r"`"),
    ("2019", r"'"),
    ("201C", r"``"),
    ("201D", r"''"),
    ("2022", r"\textbullet{}"),
    ("2026", r"\ldots{}"),
    ("2190", r"$\leftarrow$"),
    ("2192", r"$\rightarrow$"),
    ("2194", r"$\leftrightarrow$"),
    ("2197", r"$\nearrow$"),
    ("21A6", r"$\mapsto$"),
    ("21D2", r"$\Rightarrow$"),
    ("21D4", r"$\Leftrightarrow$"),
    ("2200", r"$\forall$"),
    ("2202", r"$\partial$"),
    ("2203", r"$\exists$"),
    ("2205", r"$\emptyset$"),
    ("2208", r"$\in$"),
    ("2209", r"$\notin$"),
    ("2211", r"$\sum$"),
    ("2212", r"$-$"),
    ("2216", r"$\setminus$"),
    ("2218", r"$\circ$"),
    ("221A", r"$\sqrt{}$"),
    ("221E", r"$\infty$"),
    ("2223", r"$\mid$"),
    ("2227", r"$\wedge$"),
    ("2228", r"$\vee$"),
    ("2229", r"$\cap$"),
    ("222A", r"$\cup$"),
    ("223C", r"$\sim$"),
    ("2243", r"$\simeq$"),
    ("2245", r"$\cong$"),
    ("2260", r"$\neq$"),
    ("2261", r"$\equiv$"),
    ("2264", r"$\le$"),
    ("2265", r"$\ge$"),
    ("2282", r"$\subset$"),
    ("2286", r"$\subseteq$"),
    ("2294", r"$\sqcup$"),
    ("2295", r"$\oplus$"),
    ("2297", r"$\otimes$"),
    ("22C0", r"$\bigwedge$"),
    ("2308", r"$\lceil$"),
    ("2309", r"$\rceil$"),
    ("230A", r"$\lfloor$"),
    ("230B", r"$\rfloor$"),
    ("2323", r"$\smile$"),
    ("27E8", r"$\langle$"),
    ("27E9", r"$\rangle$"),
    ("2045", r"$[$"),
    ("2046", r"$]$"),
    ("2713", r"$\checkmark$"),
    ("2705", r"[verified]"),
    ("25B8", r"$\triangleright$"),
    ("2113", r"$\ell$"),
    ("2115", r"$\mathbb{N}$"),
    ("211A", r"$\mathbb{Q}$"),
    ("211D", r"$\mathbb{R}$"),
    ("2124", r"$\mathbb{Z}$"),
    ("2102", r"$\mathbb{C}$"),
    ("1D53D", r"$\mathbb{F}$"),
    ("1D55C", r"$\mathbb{k}$"),
    ("210B", r"$\mathcal{H}$"),
    ("2112", r"$\mathcal{L}$"),
    ("03B1", r"$\alpha$"),
    ("03B2", r"$\beta$"),
    ("03B3", r"$\gamma$"),
    ("03B4", r"$\delta$"),
    ("03B5", r"$\varepsilon$"),
    ("03B7", r"$\eta$"),
    ("03B8", r"$\theta$"),
    ("03B9", r"$\iota$"),
    ("03BA", r"$\kappa$"),
    ("03BB", r"$\lambda$"),
    ("03BC", r"$\mu$"),
    ("03BD", r"$\nu$"),
    ("03C0", r"$\pi$"),
    ("03C3", r"$\sigma$"),
    ("03C4", r"$\tau$"),
    ("03C6", r"$\phi$"),
    ("03C7", r"$\chi$"),
    ("03C8", r"$\psi$"),
    ("03C9", r"$\omega$"),
    ("0393", r"$\Gamma$"),
    ("0394", r"$\Delta$"),
    ("0398", r"$\Theta$"),
    ("039B", r"$\Lambda$"),
    ("03A0", r"$\Pi$"),
    ("03A3", r"$\Sigma$"),
    ("03A6", r"$\Phi$"),
    ("03A8", r"$\Psi$"),
    ("03A9", r"$\Omega$"),
]

# Characters that pdflatex verbatim/text mode may reject unless mapped to safe ASCII.
SAFE_VERB_MAP = str.maketrans(
    {
        "₁": "1", "₂": "2", "₃": "3", "₄": "4", "₅": "5", "₆": "6", "₇": "7", "₈": "8", "₉": "9", "₀": "0",
        "ₙ": "n", "ₖ": "k", "ₚ": "p", "ᵣ": "r", "ₓ": "x", "ᵢ": "i", "ⱼ": "j", "ₘ": "m",
        "²": "^2", "³": "^3", "ⁿ": "^n", "⁻": "-", "⁺": "+", "¹": "^1", "⁰": "^0",
        "–": "-", "—": "--", "…": "...", "•": "*", "·": "*", "×": "x", "−": "-",
        "≤": "<=", "≥": ">=", "≠": "!=", "→": "->", "←": "<-", "↔": "<->", "↦": "|->", "⇒": "=>", "⇔": "<=>",
        "∈": " in ", "∉": " notin ", "⊆": " subseteq ", "∞": "inf", "∑": "sum", "∏": "prod",
        "∂": "d", "ι": "iota", "δ": "delta", "β": "beta", "α": "alpha", "ω": "omega", "θ": "theta",
        "λ": "lambda", "μ": "mu", "ν": "nu", "π": "pi", "σ": "sigma", "γ": "gamma", "χ": "chi", "ℓ": "l",
        "⋀": "/\\", "∧": "/\\", "∨": "\\/", "¬": "not ", "∀": "forall ", "∃": "exists ", "⊔": " u ",
        "⁅": "[", "⁆": "]", "⟨": "<", "⟩": ">", "⌈": "ceil(", "⌉": ")", "⌊": "floor(", "⌋": ")",
        "≃": "~=", "≅": "~=", "∼": "~", "∖": "\\", "⊕": "(+)", "⊗": "(x)", "∘": "o", "⌣": " cup ",
        "ℚ": "Q", "ℝ": "R", "ℤ": "Z", "ℕ": "N", "ℂ": "C", "𝔽": "F", "𝕜": "k",
        "✓": "OK", "✅": "OK", "↗": "", "∅": "{}", "▸": ">", "⎧": "{", "⎨": "{", "⎩": "{",
        "└": "`-", "├": "|-", "│": "|", "─": "-", "┌": ",-", "┐": "-.", "┘": "-'",
    }
)


def tex_esc(s: str) -> str:
    """Escape plain text for LaTeX (outside math mode)."""
    # Replace known non-BMP / rare chars safely via ASCII map if outside standard Latin+Unicode table.
    known_cp = {int(h, 16) for h, _ in UNICODE_LATEX_DECLS}
    chars: list[str] = []
    for ch in s:
        cp = ord(ch)
        if ch == "\\":
            chars.append(r"\textbackslash{}")
        elif ch == "{":
            chars.append(r"\{")
        elif ch == "}":
            chars.append(r"\}")
        elif ch == "$":
            chars.append(r"\$")
        elif ch == "&":
            chars.append(r"\&")
        elif ch == "#":
            chars.append(r"\#")
        elif ch == "%":
            chars.append(r"\%")
        elif ch == "_":
            chars.append(r"\_")
        elif ch == "~":
            chars.append(r"\textasciitilde{}")
        elif ch == "^":
            chars.append(r"\textasciicircum{}")
        elif cp < 128 or cp in known_cp:
            chars.append(ch)
        else:
            chars.append(ch.translate(SAFE_VERB_MAP))
    return "".join(chars)


def tex_inline(s: str) -> str:
    """Convert inline Markdown with $...$ math to LaTeX."""
    tokens: list[str] = []

    def stash(val: str) -> str:
        tokens.append(val)
        return f"\x00L{len(tokens) - 1}\x00"

    # Protect inline math first (keep LaTeX math verbatim, sanitize non-ASCII inside math).
    def repl_math(m: re.Match[str]) -> str:
        inner = m.group(1)
        # Convert common Unicode characters inside math to TeX macros
        inner = (
            inner.replace("≤", r"\le ").replace("≥", r"\ge ").replace("≠", r"\neq ")
            .replace("→", r"\to ").replace("−", "-").replace("–", "-").replace("·", r"\cdot ")
            .replace("∈", r"\in ").replace("×", r"\times ").replace("∞", r"\infty ")
        )
        return stash(f"${inner}$")

    s = re.sub(r"(?<!\$)\$(?!\$)([^$\n]+?)(?<!\$)\$(?!\$)", repl_math, s)

    # Protect inline code.
    def repl_code(m: re.Match[str]) -> str:
        code = m.group(1).translate(SAFE_VERB_MAP)
        return stash(r"\texttt{" + tex_esc(code) + "}")

    s = re.sub(r"`([^`]+)`", repl_code, s)

    # Protect Markdown links.
    def repl_link(m: re.Match[str]) -> str:
        label, url = m.group(1), m.group(2)
        safe_url = url.replace("%", r"\%").replace("#", r"\#")
        return stash(r"\href{" + safe_url + "}{" + tex_inline(label) + "}")

    s = re.sub(r"\[([^\]]+)\]\(([^)]+)\)", repl_link, s)

    # Escape plain text, then convert **bold** and *italic*.
    s = s.replace("\\*", "\x00AST\x00")
    s = tex_esc(s)
    s = re.sub(r"\*\*([^*]+)\*\*", r"\\textbf{\1}", s)
    s = re.sub(r"(?<!\*)\*([^*]+)\*(?!\*)", r"\\emph{\1}", s)
    s = s.replace("\x00AST\x00", "*")
    # Expand in reverse insertion order so outer stashes (e.g. links containing code/math)
    # reveal inner tokens before those inner tokens are expanded.
    for idx in range(len(tokens) - 1, -1, -1):
        s = s.replace(f"\x00L{idx}\x00", tokens[idx])
    return s


def md_to_tex(md: str, chapter_title: str) -> str:
    """Convert resolved portable Markdown page to LaTeX chapter body."""
    lines = md.split("\n")
    out: list[str] = [
        f"\\chapter{{{tex_inline(chapter_title)}}}",
        f"\\label{{ch:{slug_anchor(chapter_title)}}}",
        "",
    ]
    i = 0
    in_list: str | None = None

    def close_list() -> None:
        nonlocal in_list
        if in_list == "ul":
            out.append(r"\end{itemize}")
            out.append("")
        elif in_list == "ol":
            out.append(r"\end{enumerate}")
            out.append("")
        in_list = None

    while i < len(lines):
        ln = lines[i]
        st = ln.strip()

        # Fenced code block
        if st.startswith("```"):
            close_list()
            i += 1
            out.append(r"\begin{verbatim}")
            while i < len(lines) and not lines[i].strip().startswith("```"):
                safe_ln = lines[i].translate(SAFE_VERB_MAP)
                safe_ln = "".join(c if ord(c) < 128 else "?" for c in safe_ln)
                out.append(safe_ln)
                i += 1
            out.append(r"\end{verbatim}")
            out.append("")
            i += 1
            continue

        # Display math block $$ ... $$
        if st == "$$":
            close_list()
            i += 1
            math_lines: list[str] = []
            while i < len(lines) and lines[i].strip() != "$$":
                math_lines.append(lines[i])
                i += 1
            out.append(r"\[")
            out.extend(math_lines)
            out.append(r"\]")
            out.append("")
            i += 1
            continue
        if st.startswith("$$") and st.endswith("$$") and len(st) > 4:
            close_list()
            out.append(r"\[" + st[2:-2].strip() + r"\]")
            out.append("")
            i += 1
            continue

        # Blockquote (including resolved :::theorem blocks!)
        if st.startswith(">"):
            close_list()
            bq_lines: list[str] = []
            while i < len(lines) and lines[i].strip().startswith(">"):
                bq_lines.append(re.sub(r"^>\s?", "", lines[i]).rstrip())
                i += 1
            first = bq_lines[0] if bq_lines else ""
            m_thm = re.match(
                r"^\*\*(Theorem|Lemma|Proposition|Corollary|Definition|Remark|Conjecture)(?:\s+—\s+([^*]+))?\*\*(?:\s+\(([^)]+)\))?",
                first,
            )
            if m_thm:
                env = m_thm.group(1).lower()
                title = (m_thm.group(2) or "").strip()
                cite = (m_thm.group(3) or "").strip()
                opt = f"{title} — {cite}" if (title and cite) else (title or cite)
                opt_tex = f"[{tex_inline(opt)}]" if opt else ""
                out.append(f"\\begin{{{env}}}{opt_tex}")
                body_lines = bq_lines[2:] if len(bq_lines) > 2 else bq_lines[1:]
                # Render theorem body recursively (supporting display math & paragraphs).
                j = 0
                while j < len(body_lines):
                    bl = body_lines[j].strip()
                    if bl == "$$":
                        j += 1
                        ml: list[str] = []
                        while j < len(body_lines) and body_lines[j].strip() != "$$":
                            ml.append(body_lines[j])
                            j += 1
                        out.append(r"\[")
                        out.extend(ml)
                        out.append(r"\]")
                    elif bl:
                        out.append(tex_inline(bl))
                    else:
                        out.append("")
                    j += 1
                out.append(f"\\end{{{env}}}")
                out.append("")
            else:
                out.append(r"\begin{quote}")
                for bl in bq_lines:
                    out.append(tex_inline(bl) if bl.strip() else "")
                out.append(r"\end{quote}")
                out.append("")
            continue

        # Markdown table
        if st.startswith("|") and i + 1 < len(lines) and re.match(r"^\|[\s:|-]+\|?\s*$", lines[i + 1].strip()):
            close_list()
            rows: list[list[str]] = []
            while i < len(lines) and lines[i].strip().startswith("|"):
                if re.match(r"^\|[\s:|-]+\|?\s*$", lines[i].strip()):
                    i += 1
                    continue
                cells = [c.strip() for c in lines[i].strip().strip("|").split("|")]
                rows.append(cells)
                i += 1
            if rows:
                ncols = max(len(r) for r in rows)
                spec = "l" * ncols
                out.append(r"{\small")
                out.append(f"\\begin{{longtable}}{{{spec}}}")
                out.append(r"\toprule")
                hdr = rows[0] + [""] * (ncols - len(rows[0]))
                out.append(" & ".join(r"\textbf{" + tex_inline(c) + "}" for c in hdr) + r" \\")
                out.append(r"\midrule")
                out.append(r"\endhead")
                for row in rows[1:]:
                    padded = row + [""] * (ncols - len(row))
                    out.append(" & ".join(tex_inline(c) for c in padded) + r" \\")
                out.append(r"\bottomrule")
                out.append(r"\end{longtable}")
                out.append(r"}")
                out.append("")
            continue

        # Headings
        hm = re.match(r"^(#{2,5})\s+(.*)$", st)
        if hm:
            close_list()
            lvl = len(hm.group(1))
            cmd = {2: "section", 3: "subsection", 4: "subsubsection", 5: "paragraph"}[lvl]
            out.append(f"\\{cmd}{{{tex_inline(hm.group(2).strip())}}}")
            out.append("")
            i += 1
            continue

        # Lists
        m_ul = re.match(r"^-\s+(.*)$", st)
        if m_ul:
            if in_list != "ul":
                close_list()
                out.append(r"\begin{itemize}")
                in_list = "ul"
            out.append(r"  \item " + tex_inline(m_ul.group(1)))
            i += 1
            continue
        m_ol = re.match(r"^\d+\.\s+(.*)$", st)
        if m_ol:
            if in_list != "ol":
                close_list()
                out.append(r"\begin{enumerate}")
                in_list = "ol"
            out.append(r"  \item " + tex_inline(m_ol.group(1)))
            i += 1
            continue

        if not st:
            close_list()
            out.append("")
            i += 1
            continue

        close_list()
        out.append(tex_inline(st))
        i += 1

    close_list()
    return "\n".join(out) + "\n"


def build_latex_book(
    parts_rendered: list[tuple[str, list[tuple[str, str]]]],
    theorems: list[dict[str, Any]],
    stats: dict[str, Any],
    certs: dict[str, Any] | None,
) -> str:
    unicode_lines = []
    for cp, macro in UNICODE_LATEX_DECLS:
        if macro.startswith("$") and macro.endswith("$") and len(macro) > 2:
            macro = r"\ensuremath{" + macro[1:-1] + "}"
        unicode_lines.append(f"\\DeclareUnicodeCharacter{{{cp}}}{{{macro}}}")
    pre = [
        r"% GENERATED by scripts/export_monograph.py — DO NOT EDIT.",
        r"\documentclass[11pt,oneside]{book}",
        r"\usepackage[utf8]{inputenc}",
        r"\usepackage[T1]{fontenc}",
        r"\usepackage[margin=1in]{geometry}",
        r"\usepackage{amsmath,amssymb,amsthm,mathtools}",
        r"\usepackage{booktabs,longtable,xcolor,hyperref}",
        r"\usepackage{lmodern}",
        r"\hypersetup{colorlinks=true,linkcolor=blue!60!black,urlcolor=blue!60!black,pdftitle={LieCohomology Monograph}}",
        r"\setlength{\emergencystretch}{3em}",
        r"\theoremstyle{plain}",
        r"\newtheorem{theorem}{Theorem}[chapter]",
        r"\newtheorem{lemma}[theorem]{Lemma}",
        r"\newtheorem{proposition}[theorem]{Proposition}",
        r"\newtheorem{corollary}[theorem]{Corollary}",
        r"\newtheorem{conjecture}[theorem]{Conjecture}",
        r"\theoremstyle{definition}",
        r"\newtheorem{definition}[theorem]{Definition}",
        r"\theoremstyle{remark}",
        r"\newtheorem{remark}[theorem]{Remark}",
        r"\providecommand{\Bbbk}{\mathbb{k}}",
        *unicode_lines,
        r"\title{\textbf{LieCohomology}\\[0.5em]\large A Machine-Checked Lean 4 Monograph on Chevalley--Eilenberg Cohomology,\\Dixmier \& Gysin Exact Sequences, and Dani--Mainkar Nilmanifolds}",
        f"\\author{{sjbevins and contributors (branch \\texttt{{{tex_esc(str(stats['branch']))}}})}}",
        f"\\date{{Lean {tex_esc(str(stats['leanVersion']))} $\\cdot$ Mathlib \\texttt{{{tex_esc(str(stats['mathlibRev']))}}} $\\cdot$ {stats['totalModules']} modules $\\cdot$ {stats['verifiedDeclarations']:,} declarations $\\cdot$ 0 \\texttt{{sorry}}}}",
        r"\begin{document}",
        r"\frontmatter",
        r"\maketitle",
        r"\tableofcontents",
        r"\mainmatter",
        "",
    ]
    body: list[str] = []
    for part_title, chapters in parts_rendered:
        body.append(f"\\part{{{tex_inline(part_title)}}}")
        body.append("")
        for ctitle, cmd in chapters:
            body.append(md_to_tex(cmd, ctitle))

    body += [
        r"\appendix",
        r"\chapter{Complete Theorem-to-Lean Index}",
        r"{\footnotesize",
        r"\begin{longtable}{p{2.4cm}p{2.2cm}p{4.6cm}p{2.2cm}p{3.0cm}}",
        r"\toprule",
        r"\textbf{ID} & \textbf{Citation} & \textbf{Title} & \textbf{Hypothesis} & \textbf{Status / File} \\",
        r"\midrule",
        r"\endhead",
    ]
    for t in theorems:
        lf = t.get("leanFile", t.get("phase", ""))
        cite = f"{t['paper']}, {t['number']}"
        body.append(
            " & ".join(
                [
                    r"\texttt{" + tex_esc(t["id"]) + "}",
                    tex_inline(cite),
                    tex_inline(t["title"]),
                    tex_inline(t["fieldHypothesis"]),
                    tex_inline(f"{t['status']}" + (f": `{lf}`" if lf else "")),
                ]
            )
            + r" \\"
        )
    body += [r"\bottomrule", r"\end{longtable}", r"}", ""]

    if certs and certs.get("graphs"):
        body += [
            r"\chapter{Tier-4 Lean-Certified 23-Graph Atlas}",
            r"{\small",
            r"\begin{longtable}{llllr}",
            r"\toprule",
            r"\textbf{ID} & \textbf{g6} & \textbf{Name} & \textbf{Theorem} & \textbf{Total $b$} \\",
            r"\midrule",
            r"\endhead",
        ]
        for g in certs["graphs"]:
            thm = g.get("theorem", "")
            if isinstance(thm, list):
                thm = thm[0] if thm else ""
            body.append(
                " & ".join(
                    [
                        r"\texttt{" + tex_esc(str(g.get("id", ""))) + "}",
                        r"\texttt{" + tex_esc(str(g.get("g6", ""))) + "}",
                        tex_inline(str(g.get("name", ""))),
                        r"\texttt{" + tex_esc(str(thm)) + "}",
                        str(g.get("total", "")),
                    ]
                )
                + r" \\"
            )
        body += [r"\bottomrule", r"\end{longtable}", r"}", ""]

    body.append(r"\end{document}")
    return "\n".join(pre + body) + "\n"


def main() -> int:
    stats = cm.load_stats()
    theorems, theorems_by_id = cm.load_and_validate_theorems()
    certs = json.loads(CERTS_PATH.read_text(encoding="utf-8")) if CERTS_PATH.exists() else None

    PAGES_DIR.mkdir(parents=True, exist_ok=True)
    # Remove stale exported pages.
    for old in PAGES_DIR.glob("*.md"):
        old.unlink()

    page_cache: dict[str, tuple[str, str, str, dict[str, Any]]] = {}
    for path in sorted(MONOGRAPH_DIR.rglob("*.md")):
        rel = pathlib.PurePosixPath(path.relative_to(MONOGRAPH_DIR).as_posix())
        fm, body = cm.split_frontmatter(path.read_text(encoding="utf-8"), rel)
        slug = cm.page_export_slug(rel, fm)
        title = str(fm.get("title", slug))
        resolved, _ = resolve_md_body(rel, fm, body, theorems_by_id, stats)
        page_md_lines = [
            f"# {title}",
            "",
            f"> Exported from [`monograph/{rel.as_posix()}`]({cm.GH_REPO}/blob/{stats['branch']}/monograph/{rel.as_posix()})  ",
            f"> Online: [{page_live_url(rel, fm)}]({page_live_url(rel, fm)})  ",
            f"> Lean `{stats['leanVersion']}` · Mathlib `{stats['mathlibRev']}` · {stats['totalModules']} modules · {stats['verifiedDeclarations']:,} declarations · {stats['sorryCount']} `sorry`",
            "",
            resolved.rstrip("\n"),
            "",
        ]
        (PAGES_DIR / f"{slug}.md").write_bytes("\n".join(page_md_lines).encode("utf-8"))
        page_cache[rel.as_posix()] = (slug, title, resolved, fm)

    # Assemble parts, automatically appending any community contribution notes.
    parts: list[tuple[str, list[str]]] = list(BOOK_PARTS)
    contrib_files = sorted(
        rel_s for rel_s in page_cache if rel_s.startswith("contributions/")
    )
    if contrib_files:
        parts.append(("Part V — Community Contributions", contrib_files))

    # Full Markdown book
    toc: list[str] = ["## Table of Contents", ""]
    book_sections: list[str] = []
    parts_rendered: list[tuple[str, list[tuple[str, str]]]] = []
    for part_title, rel_list in parts:
        toc.append(f"- **{part_title}**")
        book_sections.append(f"# {part_title}\n")
        chap_rendered: list[tuple[str, str]] = []
        for rel_s in rel_list:
            if rel_s not in page_cache:
                continue
            _, title, resolved, _ = page_cache[rel_s]
            toc.append(f"  - [{title}](#{slug_anchor(title)})")
            # Demote internal ## headings to ### so chapters stay cleanly nested.
            demoted = re.sub(r"^(#{2,5})\s+", lambda m: "#" + m.group(0), resolved, flags=re.M)
            book_sections.append(f"## {title}\n\n{demoted.rstrip()}\n")
            chap_rendered.append((title, resolved))
        parts_rendered.append((part_title, chap_rendered))

    # Appendices for Markdown book
    app_lines = [
        "# Appendix A — Complete Theorem-to-Lean Index",
        "",
        "| ID | Citation | Title | Hypothesis | Status | Lean File |",
        "|---|---|---|---|---|---|",
    ]
    for t in theorems:
        lf = t.get("leanFile", t.get("phase", ""))
        app_lines.append(
            f"| `{t['id']}` | {t['paper']}, {t['number']} | {t['title']} | {t['fieldHypothesis']} | {t['status']} | `{lf}` |"
        )
    if certs and certs.get("graphs"):
        app_lines += [
            "",
            "# Appendix B — Tier-4 Lean-Certified 23-Graph Atlas",
            "",
            "| ID | g6 | Name | Theorem | Total b |",
            "|---|---|---|---|---:|",
        ]
        for g in certs["graphs"]:
            thm = g.get("theorem", "")
            if isinstance(thm, list):
                thm = thm[0] if thm else ""
            app_lines.append(
                f"| `{g.get('id', '')}` | `{g.get('g6', '')}` | {g.get('name', '')} | `{thm}` | {g.get('total', '')} |"
            )

    book_md = "\n".join(
        [
            "# LieCohomology — Complete Monograph",
            "",
            f"> Machine-checked Lean 4 formalization of Chevalley–Eilenberg Lie algebra cohomology, Dixmier & Gysin exact sequences, and Dani–Mainkar nilmanifolds.  ",
            f"> Branch `{stats['branch']}` · Lean `{stats['leanVersion']}` · Mathlib `{stats['mathlibRev']}` · {stats['totalModules']} modules · {stats['verifiedDeclarations']:,} audited declarations · {stats['sorryCount']} `sorry` · standard axioms only.  ",
            f"> Online monograph: [{LIVE_SITE}/]({LIVE_SITE}/) · Canonical database: [GraphLieDB](https://sjbevins.github.io/GraphLieDB/)",
            "",
            *toc,
            "",
            "---",
            "",
            "\n---\n\n".join(book_sections),
            "---",
            "",
            *app_lines,
            "",
        ]
    )
    (EXPORTS_DIR / "LieCohomology-Monograph.md").write_bytes(book_md.encode("utf-8"))

    tex = build_latex_book(parts_rendered, theorems, stats, certs)
    (EXPORTS_DIR / "LieCohomology-Monograph.tex").write_bytes(tex.encode("utf-8"))

    print(
        f"Exported {len(page_cache)} page .md files, "
        f"LieCohomology-Monograph.md ({len(book_md):,} bytes), "
        f"LieCohomology-Monograph.tex ({len(tex):,} bytes)."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
