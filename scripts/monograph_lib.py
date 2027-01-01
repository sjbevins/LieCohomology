"""Shared parser for the portable LieCohomology monograph (monograph/**/*.md + theorems/*.yml).

Source format (pure CommonMark + YAML frontmatter, no JSX/MDX):

* ``$...$`` / ``$$...$$`` math (remark-math / KaTeX compatible).
* ``{{repoStats.key}}`` and ``{{repoStats.key | number}}`` placeholders (values from
  ``wiki/src/data/repoStats.json``).
* Container directives (colon fences, nestable by using more colons on the outer fence)::

      :::theorem{id="pg-thm310" kind="Theorem" title="..." citation="Thm. 3.10"}
      Markdown body (optional; defaults to the registry's latexStatement).
      :::

      ::::tabs
      :::tab{label="P₄"}
      ...
      :::
      ::::

      :::cards{variant="nav|pillars"}      (markdown list: - **Kicker** · [Title](href) — Description)
      :::section{variant="verify" badge="..."}  (homepage-style section)

* Widgets: ``<!-- widget: GraphAtlas -->`` or ``<!-- widget: ExactSequenceDiagram mode="p3" -->``.
  Plain Markdown renderers ignore them (HTML comments); the web compiler hydrates React/Astro
  components; the exporters print a link to the live page.

Used by ``scripts/compile_monograph.py`` (web) and ``scripts/export_monograph.py`` (.md/.tex).
"""

from __future__ import annotations

import html
import json
import pathlib
import re
from dataclasses import dataclass, field

import yaml

ROOT = pathlib.Path(__file__).resolve().parent.parent
MONO = ROOT / "monograph"
THEOREMS_DIR = ROOT / "theorems"
SCHEMA = ROOT / "schema" / "theorem.schema.json"
REPO_STATS = ROOT / "wiki" / "src" / "data" / "repoStats.json"
BOOK = MONO / "book.yml"

BASE = "/LieCohomology"
SITE = "https://sjbevins.github.io/LieCohomology"
GH_BLOB = "https://github.com/sjbevins/LieCohomology/blob/ai-formalization/"
GH_EDIT = "https://github.com/sjbevins/LieCohomology/edit/ai-formalization/"
GRAPHLIEDB = "https://sjbevins.github.io/GraphLieDB/"


class MonographError(Exception):
    """Raised for malformed monograph sources (reported with file and line)."""


# --------------------------------------------------------------------------------------------
# Data sources
# --------------------------------------------------------------------------------------------


def load_repo_stats() -> dict:
    return json.loads(REPO_STATS.read_text(encoding="utf-8"))


def load_theorems() -> tuple[list[dict], dict[str, dict]]:
    """All registry entries (alphabetical file order, entry order preserved) and an id index."""
    validator = None
    try:
        import jsonschema  # type: ignore

        schema = json.loads(SCHEMA.read_text(encoding="utf-8"))
        validator = jsonschema.Draft202012Validator(schema)
    except ImportError:  # pragma: no cover - CI installs jsonschema
        pass
    entries: list[dict] = []
    index: dict[str, dict] = {}
    for f in sorted(THEOREMS_DIR.glob("*.yml")):
        data = yaml.safe_load(f.read_text(encoding="utf-8")) or {}
        if validator is not None:
            errors = sorted(validator.iter_errors(data), key=lambda e: list(e.path))
            if errors:
                msg = "; ".join(f"{list(e.path)}: {e.message}" for e in errors[:5])
                raise MonographError(f"{f.relative_to(ROOT).as_posix()}: schema: {msg}")
        for t in data.get("theorems") or []:
            if t["id"] in index:
                raise MonographError(f"{f.name}: duplicate theorem id {t['id']!r}")
            t = dict(t)
            t["_file"] = f.relative_to(ROOT).as_posix()
            index[t["id"]] = t
            entries.append(t)
    return entries, index


def load_book() -> dict:
    return yaml.safe_load(BOOK.read_text(encoding="utf-8"))


# --------------------------------------------------------------------------------------------
# Pages
# --------------------------------------------------------------------------------------------


@dataclass
class Page:
    src: pathlib.Path
    rel: str  # e.g. "guide/getting-started.md"
    slug: str  # e.g. "guide/getting-started" (Starlight slug; "index" for the home page)
    fm_raw: str  # frontmatter text without the --- fences
    fm: dict
    body: str

    @property
    def title(self) -> str:
        return str(self.fm.get("title", self.slug))

    @property
    def description(self) -> str:
        return str(self.fm.get("description", "") or "")

    @property
    def url(self) -> str:
        return f"{SITE}/" if self.slug == "index" else f"{SITE}/{self.slug}/"

    @property
    def export_path(self) -> str:
        return f"exports/pages/{self.slug}.md"


def _derive_slug(rel: str) -> str:
    stem = rel[: -len(".md")]
    if stem.endswith("/README") or stem == "README":
        stem = stem[: -len("README")].rstrip("/")
    if stem.endswith("/index"):
        stem = stem[: -len("/index")]
    return stem or "index"


def load_pages() -> list[Page]:
    pages = []
    for f in sorted(MONO.rglob("*.md")):
        rel = f.relative_to(MONO).as_posix()
        text = f.read_bytes().decode("utf-8")
        if text.startswith("\ufeff"):
            raise MonographError(f"monograph/{rel}: UTF-8 BOM is not allowed")
        text = text.replace("\r\n", "\n")
        if not text.startswith("---\n"):
            raise MonographError(f"monograph/{rel}: missing YAML frontmatter")
        end = text.find("\n---\n", 4)
        if end < 0:
            raise MonographError(f"monograph/{rel}: unterminated YAML frontmatter")
        fm_raw = text[4:end]
        fm = yaml.safe_load(fm_raw) or {}
        if "title" not in fm:
            raise MonographError(f"monograph/{rel}: frontmatter needs a title")
        slug = str(fm.get("slug") or _derive_slug(rel))
        pages.append(Page(f, rel, slug, fm_raw, fm, text[end + 5 :]))
    seen: dict[str, str] = {}
    for p in pages:
        if p.slug in seen:
            raise MonographError(f"slug {p.slug!r} used by {seen[p.slug]} and {p.rel}")
        seen[p.slug] = p.rel
    return pages


# --------------------------------------------------------------------------------------------
# Body parser
# --------------------------------------------------------------------------------------------


@dataclass
class Text:
    text: str


@dataclass
class Directive:
    name: str
    attrs: dict
    children: list = field(default_factory=list)
    line: int = 0


@dataclass
class Widget:
    name: str
    attrs: dict
    line: int = 0


OPEN_RE = re.compile(r"^(:{3,})([a-z][\w-]*)(?:\{(.*)\})?\s*$")
CLOSE_RE = re.compile(r"^(:{3,})\s*$")
WIDGET_RE = re.compile(r"^<!--\s*widget:\s*([A-Za-z]\w*)(.*?)-->\s*$")
FENCE_RE = re.compile(r"^\s*(`{3,}|~{3,})")
ATTR_RE = re.compile(r'([A-Za-z][\w:-]*)="([^"]*)"')


def parse_attrs(s: str | None) -> dict:
    if not s:
        return {}
    attrs = dict(ATTR_RE.findall(s))
    leftover = ATTR_RE.sub("", s).strip()
    if leftover:
        raise MonographError(f"cannot parse directive attributes: {leftover!r}")
    return attrs


def parse_body(body: str, where: str = "") -> list:
    """Parse a page body into Text / Directive / Widget nodes (fenced code is never parsed)."""
    root: list = []
    stack: list[tuple[str, Directive]] = []
    buf: list[str] = []
    fence: str | None = None

    def cur() -> list:
        return stack[-1][1].children if stack else root

    def flush() -> None:
        if buf:
            cur().append(Text("\n".join(buf)))
            buf.clear()

    for lineno, ln in enumerate(body.split("\n"), 1):
        m = FENCE_RE.match(ln)
        if fence is not None:
            if m and m.group(1)[0] == fence[0] and len(m.group(1)) >= len(fence):
                fence = None
            buf.append(ln)
            continue
        if m:
            fence = m.group(1)
            buf.append(ln)
            continue
        m = OPEN_RE.match(ln)
        if m:
            flush()
            try:
                d = Directive(m.group(2), parse_attrs(m.group(3)), line=lineno)
            except MonographError as e:
                raise MonographError(f"{where}:{lineno}: {e}") from None
            cur().append(d)
            stack.append((m.group(1), d))
            continue
        m = CLOSE_RE.match(ln)
        if m:
            if not stack or stack[-1][0] != m.group(1):
                raise MonographError(f"{where}:{lineno}: unmatched directive close {ln!r}")
            flush()
            stack.pop()
            continue
        m = WIDGET_RE.match(ln.strip())
        if m:
            flush()
            try:
                cur().append(Widget(m.group(1), parse_attrs(m.group(2)), line=lineno))
            except MonographError as e:
                raise MonographError(f"{where}:{lineno}: {e}") from None
            continue
        buf.append(ln)
    if fence is not None:
        raise MonographError(f"{where}: unterminated code fence")
    if stack:
        raise MonographError(f"{where}:{stack[-1][1].line}: unclosed :::{stack[-1][1].name}")
    flush()
    return root


def iter_directives(nodes):
    for n in nodes:
        if isinstance(n, Directive):
            yield n
            yield from iter_directives(n.children)


def iter_widgets(nodes):
    for n in nodes:
        if isinstance(n, Widget):
            yield n
        elif isinstance(n, Directive):
            yield from iter_widgets(n.children)


def dedent_block(text: str) -> str:
    return text.strip("\n")


# --------------------------------------------------------------------------------------------
# Theorems
# --------------------------------------------------------------------------------------------

KINDS = ("Theorem", "Lemma", "Proposition", "Corollary", "Definition", "Remark", "Conjecture")


def resolve_theorem(attrs: dict, index: dict[str, dict], where: str) -> dict:
    """Merge a :::theorem directive's attributes with its registry entry (attributes win)."""
    t = {}
    if "id" in attrs:
        if attrs["id"] not in index:
            raise MonographError(f"{where}: unknown theorem id {attrs['id']!r}")
        e = index[attrs["id"]]
        t = {
            "title": e.get("title"),
            "citation": e.get("number"),
            "status": e.get("status"),
            "hypothesis": e.get("fieldHypothesis"),
            "leanDecl": ", ".join(e.get("leanDecl") or []),
            "leanFile": e.get("leanFile"),
            "paper": e.get("paper"),
            "latexStatement": e.get("latexStatement"),
        }
    for k, v in attrs.items():
        t[k] = v
    t.setdefault("kind", "Theorem")
    t.setdefault("status", "verified")
    if t["kind"] not in KINDS:
        raise MonographError(f"{where}: unknown theorem kind {t['kind']!r}")
    return {k: v for k, v in t.items() if v not in (None, "")}


def lean_decls(s: str | None) -> list[str]:
    return [x.strip() for x in (s or "").split(",") if x.strip()]


# --------------------------------------------------------------------------------------------
# Inline helpers
# --------------------------------------------------------------------------------------------

STAT_RE = re.compile(r"\{\{\s*repoStats\.(\w+)\s*(\|\s*number\s*)?\}\}")


def stat_value(stats: dict, key: str, number: bool) -> str:
    if key not in stats:
        raise MonographError(f"unknown repoStats key {key!r}")
    v = stats[key]
    if number and isinstance(v, (int, float)):
        return f"{v:,}"
    return str(v)


def resolve_stats(text: str, stats: dict) -> str:
    return STAT_RE.sub(lambda m: stat_value(stats, m.group(1), bool(m.group(2))), text)


def split_fenced(text: str):
    """Yield (is_code, chunk) pieces, where code chunks are whole fenced blocks."""
    out: list[tuple[bool, list[str]]] = []
    fence = None
    for ln in text.split("\n"):
        m = FENCE_RE.match(ln)
        if fence is None and m:
            fence = m.group(1)
            out.append((True, [ln]))
            continue
        if fence is not None:
            out[-1][1].append(ln)
            if m and m.group(1)[0] == fence[0] and len(m.group(1)) >= len(fence):
                fence = None
            continue
        if out and not out[-1][0]:
            out[-1][1].append(ln)
        else:
            out.append((False, [ln]))
    return [(c, "\n".join(lines)) for c, lines in out]


# Inline tokenizer shared by the HTML and TeX renderers.
INLINE_RE = re.compile(
    r"(?P<code>(`+)(?P<codebody>.+?)\2)"
    r"|(?P<stat>\{\{\s*repoStats\.\w+\s*(?:\|\s*number\s*)?\}\})"
    r"|(?P<dmath>\$\$(?P<dmathbody>.+?)\$\$)"
    r"|(?P<math>(?<![\\$])\$(?P<mathbody>[^$\n]+?)(?<!\\)\$)"
    r"|(?P<link>\[(?P<linktext>(?:[^\[\]]|\[[^\]]*\])+)\]\((?P<href>[^)\s]+)\))"
    r"|(?P<auto><(?P<autourl>https?://[^>\s]+)>)"
    r"|(?P<bold>\*\*(?P<boldbody>.+?)\*\*)"
    r"|(?P<em>(?<![\w*])\*(?P<embody>[^*\s](?:[^*]*[^*\s])?)\*(?![\w*]))"
    r"|(?P<uem>(?<![\w\\])_(?P<uembody>[^_\s](?:[^_]*[^_\s])?)_(?!\w))"
    r"|(?P<tag></?[A-Za-z][^>]*>)"
    r"|(?P<esc>\\[\\`*_{}\[\]()#+\-.!|$<>~])",
    re.S,
)


def inline_tokens(s: str):
    """Yield (kind, payload) tokens; kind in text/code/stat/math/dmath/link/bold/em/tag."""
    pos = 0
    for m in INLINE_RE.finditer(s):
        if m.start() > pos:
            yield "text", s[pos : m.start()]
        k = m.lastgroup
        if m.group("code") is not None:
            yield "code", m.group("codebody").strip() if m.group("codebody").strip() else m.group("codebody")
        elif m.group("stat") is not None:
            yield "stat", m.group("stat")
        elif m.group("dmath") is not None:
            yield "dmath", m.group("dmathbody")
        elif m.group("math") is not None:
            yield "math", m.group("mathbody")
        elif m.group("link") is not None:
            yield "link", (m.group("linktext"), m.group("href"))
        elif m.group("auto") is not None:
            yield "link", (m.group("autourl"), m.group("autourl"))
        elif m.group("bold") is not None:
            yield "bold", m.group("boldbody")
        elif m.group("em") is not None:
            yield "em", m.group("embody")
        elif m.group("uem") is not None:
            yield "em", m.group("uembody")
        elif m.group("tag") is not None:
            yield "tag", m.group("tag")
        elif m.group("esc") is not None:
            yield "text", m.group("esc")[1:]
        else:  # pragma: no cover
            raise AssertionError(k)
        pos = m.end()
    if pos < len(s):
        yield "text", s[pos:]


def absolute_href(href: str) -> str:
    if href.startswith(BASE + "/"):
        return SITE + href[len(BASE) :]
    if href == BASE:
        return SITE + "/"
    return href


def split_table_row(line: str) -> list[str]:
    """Split a GFM table row on unescaped pipes outside code spans and math."""
    s = line.strip()
    if s.startswith("|"):
        s = s[1:]
    if s.endswith("|") and not s.endswith("\\|"):
        s = s[:-1]
    cells, cur, i, in_code, in_math = [], [], 0, 0, False
    while i < len(s):
        c = s[i]
        if c == "\\" and i + 1 < len(s) and s[i + 1] == "|":
            cur.append("|")
            i += 2
            continue
        if c == "`" and not in_math:
            n = len(s[i:]) - len(s[i:].lstrip("`"))
            in_code = 0 if in_code == n else (n if not in_code else in_code)
            cur.append(s[i : i + n])
            i += n
            continue
        if c == "$" and not in_code:
            in_math = not in_math
        if c == "|" and not in_code and not in_math:
            cells.append("".join(cur).strip())
            cur = []
            i += 1
            continue
        cur.append(c)
        i += 1
    cells.append("".join(cur).strip())
    return cells


TABLE_SEP_RE = re.compile(r"^\s*\|?\s*:?-{2,}:?\s*(\|\s*:?-{2,}:?\s*)*\|?\s*$")


def table_aligns(sep: str) -> list[str]:
    out = []
    for c in split_table_row(sep):
        c = c.strip()
        if c.startswith(":") and c.endswith(":"):
            out.append("c")
        elif c.endswith(":"):
            out.append("r")
        else:
            out.append("l")
    return out


# name -> (component file under wiki/src/components, default client hydration or None for
#          Astro components, human-readable label used by the exporters or None to omit)
WIDGETS: dict[str, tuple[str, str | None, str | None]] = {
    "DaniMainkarExplorer": ("DaniMainkarExplorer.tsx", "load",
                            "Interactive Dani–Mainkar graph & hypergraph cohomology explorer"),
    "ExactSequenceDiagram": ("ExactSequenceDiagram.tsx", "load",
                             "Interactive long exact sequence diagram"),
    "GraphAtlas": ("GraphAtlas.tsx", "load", "Searchable, filterable 23-graph cohomology atlas"),
    "LiteratureCoverageMatrix": ("LiteratureCoverageMatrix.tsx", "load",
                                 "Searchable 1954–2026 literature coverage matrix"),
    "LiteratureTimeline": ("LiteratureTimeline.tsx", "load", "Interactive literature timeline"),
    "ModuleGraph": ("ModuleGraph.tsx", "visible", "Interactive Lean module dependency graph"),
    "PathAsymptoticsChart": ("PathAsymptoticsChart.tsx", "load",
                             "Interactive path-graph Betti asymptotics charts"),
    "TheoremIndex": ("TheoremIndex.tsx", "load", "Searchable theorem-to-Lean index"),
    "HomeHero": ("HomeHero.astro", None, None),
}


def html_escape_jsx(s: str) -> str:
    """Escape text for an HTML block inside MDX (braces would start JSX expressions)."""
    s = html.escape(html.unescape(s), quote=False)
    return s.replace("{", "&#123;").replace("}", "&#125;")
