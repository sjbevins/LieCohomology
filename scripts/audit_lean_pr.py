#!/usr/bin/env python3
"""Lean PR Audit Bot for LieCohomology.

Builds a manifest of every declaration under ``LieCohomology`` (by running ``AuditDecls.lean``),
then audits a pull request and prints a Markdown **PR Audit Report**:

* **Axioms**  - every declaration must depend only on ``propext``, ``Classical.choice``,
  ``Quot.sound``.
* **Lean refs** - every ``leanDecl``/``leanFile`` cited by ``theorems/*.yml`` and by
  ``:::theorem{...}`` directives in ``monograph/**/*.md`` must name a real declaration/file.
* **Style**   - ``LieCohomology/**/*.lean``: fewer than 1000 lines, at most 100 characters per
  line, LF line endings, no BOM. Violations in files changed against ``--base`` are errors;
  violations in unchanged files are grandfathered warnings.
* **Certs**   - Tier-4 certificates for the 23 Atlas graphs and the verified infinite families,
  written to ``wiki/public/data/lean-certs.json`` (``--write-certs``) and checked for staleness
  (``--check-certs``).

The script never builds the library: it assumes the oleans exist (``lake build`` or the cache) and
runs only ``lake env lean AuditDecls.lean``. It exits with status 1 if any error was found.

Examples::

    python scripts/audit_lean_pr.py --all                      # full audit, cached manifest
    python scripts/audit_lean_pr.py --all --refresh --write-certs
    python scripts/audit_lean_pr.py --all --base origin/ai-formalization --check-certs
"""

from __future__ import annotations

import argparse
import difflib
import json
import os
import re
import shutil
import subprocess
import sys
import time
from dataclasses import dataclass, field
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIB = "LieCohomology"
LIB_DIR = ROOT / LIB
STANDARD_AXIOMS = ["Classical.choice", "Quot.sound", "propext"]
LEAN_OPTS = ["-DmaxSynthPendingDepth=3", "-DautoImplicit=false",
             "-Dweak.linter.mathlibStandardSet=true"]
DEFAULT_MANIFEST = ROOT / ".lake" / "audit-manifest.json"
CERTS_PATH = ROOT / "wiki" / "public" / "data" / "lean-certs.json"
GRAPHS_TS = ROOT / "wiki" / "src" / "data" / "graphs.ts"
THEOREMS_TS = ROOT / "wiki" / "src" / "data" / "theorems.ts"
CATALOG_CANDIDATES = [
    ROOT / "wiki" / "src" / "data" / "canonicalCatalog.json",
    Path.home() / ".gemini" / "antigravity" / "brain" / "d1346060-b354-4106-8b26-37954c00f631"
    / "scratch" / "canonicalCatalog.json",
]
GLDB_CANON = Path(r"c:\Projects\GraphLieDB\gldb\canon.py")
REPO_SLUG = "sjbevins/LieCohomology"
BRANCH = "ai-formalization"
MAX_LOC = 1000      # a file must have fewer lines than this
MAX_LINE = 100      # characters per line
CERTS_SCHEMA_VERSION = 1

# --------------------------------------------------------------------------------------------
# Findings


@dataclass
class Finding:
    level: str                 # "error" | "warning"
    where: str                 # file[:line]
    what: str
    detail: str = ""
    ident: str = ""
    suggestion: str = ""


@dataclass
class Section:
    name: str
    findings: list[Finding] = field(default_factory=list)
    notes: list[str] = field(default_factory=list)

    def error(self, where, what, detail="", ident="", suggestion=""):
        self.findings.append(Finding("error", where, what, detail, ident, suggestion))

    def warn(self, where, what, detail="", ident="", suggestion=""):
        self.findings.append(Finding("warning", where, what, detail, ident, suggestion))

    @property
    def errors(self):
        return [f for f in self.findings if f.level == "error"]

    @property
    def warnings(self):
        return [f for f in self.findings if f.level == "warning"]


def rel(p: Path) -> str:
    try:
        return p.resolve().relative_to(ROOT).as_posix()
    except ValueError:
        return p.as_posix()


def write_lf(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)


# --------------------------------------------------------------------------------------------
# Manifest


def split_name(name: str) -> list[str]:
    """Split a Lean name into components, respecting «guillemet» escapes."""
    parts, cur, depth = [], [], 0
    for ch in name:
        if ch == "«":
            depth += 1
        elif ch == "»":
            depth -= 1
        if ch == "." and depth == 0:
            parts.append("".join(cur))
            cur = []
        else:
            cur.append(ch)
    parts.append("".join(cur))
    return parts


def run_audit_decls() -> tuple[list[dict], float]:
    lake = shutil.which("lake") or "lake"
    cmd = [lake, "env", "lean", *LEAN_OPTS, "AuditDecls.lean"]
    print(f"[audit] running: {' '.join(cmd)}", file=sys.stderr)
    t0 = time.time()
    proc = subprocess.run(cmd, cwd=ROOT, capture_output=True)
    secs = time.time() - t0
    out = proc.stdout.decode("utf-8", errors="replace")
    err = proc.stderr.decode("utf-8", errors="replace")
    decls, other = [], []
    for line in out.splitlines():
        if line.startswith("{"):
            decls.append(json.loads(line))
        elif line.strip():
            other.append(line)
    if proc.returncode != 0 or any(": error" in ln for ln in other):
        sys.stderr.write("\n".join(other[-40:]) + "\n" + err[-4000:])
        raise SystemExit(f"[audit] AuditDecls.lean failed (exit {proc.returncode})")
    print(f"[audit] {len(decls)} declarations in {secs:.0f}s; lean said: "
          f"{' | '.join(other[-3:])}", file=sys.stderr)
    return decls, secs


def load_manifest(path: Path, refresh: bool) -> tuple[dict, list[str]]:
    notes = []
    if refresh or not path.exists():
        decls, secs = run_audit_decls()
        decls.sort(key=lambda d: d["name"])
        manifest = {"toolchain": read_toolchain(), "count": len(decls),
                    "seconds": round(secs), "decls": decls}
        write_lf(path, json.dumps(manifest, ensure_ascii=False, indent=1) + "\n")
        notes.append(f"Manifest regenerated by `lake env lean AuditDecls.lean` in {secs:.0f} s.")
    else:
        manifest = json.loads(path.read_text(encoding="utf-8"))
        mtime = path.stat().st_mtime
        newer = [rel(p) for p in [*LIB_DIR.rglob("*.lean"), ROOT / "AuditDecls.lean"]
                 if p.stat().st_mtime > mtime]
        notes.append(f"Manifest reused from `{rel(path)}` (pass `--refresh` to regenerate).")
        if newer:
            notes.append(f"**Stale manifest?** {len(newer)} Lean file(s) are newer than it, "
                         f"e.g. `{newer[0]}`.")
    return manifest, notes


class DeclIndex:
    def __init__(self, decls: list[dict]):
        self.by_name = {d["name"]: d for d in decls}
        self.by_suffix: dict[str, list[str]] = {}
        self.modules = {d["module"] for d in decls}
        for d in decls:
            comps = split_name(d["name"])
            for i in range(len(comps)):
                self.by_suffix.setdefault(".".join(comps[i:]), []).append(d["name"])
        self.short_names = sorted(self.by_suffix)

    def resolve(self, ref: str) -> list[dict]:
        if ref in self.by_name:
            return [self.by_name[ref]]
        return [self.by_name[n] for n in self.by_suffix.get(ref, [])]

    def suggest(self, ref: str, n: int = 3) -> list[str]:
        key = split_name(ref)[-1]
        cands = difflib.get_close_matches(key, self.short_names, n=n, cutoff=0.6)
        return [self.by_suffix[c][0] if len(self.by_suffix[c]) == 1 else c for c in cands]

    def in_module(self, module: str) -> list[dict]:
        return [d for d in self.by_name.values() if d["module"] == module]


def module_of_file(lean_file: str) -> str:
    p = lean_file.strip().removeprefix("./").removeprefix(f"{LIB}/").removesuffix(".lean")
    return f"{LIB}." + p.replace("/", ".")


def file_of_module(module: str) -> str:
    return module.replace(".", "/") + ".lean"


# --------------------------------------------------------------------------------------------
# Axioms


def audit_axioms(decls: list[dict]) -> Section:
    sec = Section("Axioms")
    mods = {d["module"] for d in decls}
    for d in decls:
        if d.get("axioms"):
            sec.error(file_of_module(d["module"]) + (f":{d['line']}" if d.get("line") else ""),
                      "non-standard axioms", ", ".join(d["axioms"]), ident=d["name"])
    if not sec.errors:
        sec.notes.append(f"{len(decls)} declarations in {len(mods)} modules under `{LIB}` depend "
                         f"only on `propext`, `Classical.choice`, `Quot.sound`.")
    return sec


# --------------------------------------------------------------------------------------------
# Lean references


@dataclass
class Ref:
    source: str     # file:line
    ident: str      # theorem id
    decls: list[str]
    lean_files: list[str]   # a YAML list or a comma-separated string; any may host a decl


def split_decls(value) -> list[str]:
    if value is None:
        return []
    if isinstance(value, str):
        value = value.split(",")
    return [str(v).strip() for v in value if str(v).strip()]


def refs_from_yaml() -> tuple[list[Ref], list[str]]:
    import yaml
    refs, files = [], sorted((ROOT / "theorems").glob("*.yml"))
    for path in files:
        text = path.read_text(encoding="utf-8")
        data = yaml.safe_load(text) or {}
        entries = data.get("theorems", []) if isinstance(data, dict) else []
        lines = text.splitlines()
        for e in entries:
            if not isinstance(e, dict):
                continue
            decls = split_decls(e.get("leanDecl"))
            lf = e.get("leanFile")
            if not decls and not lf:
                continue
            ident = str(e.get("id", "?"))
            line = next((i + 1 for i, ln in enumerate(lines)
                         if re.match(rf"\s*-?\s*id:\s*['\"]?{re.escape(ident)}['\"]?\s*$", ln)), 0)
            refs.append(Ref(f"{rel(path)}:{line}" if line else rel(path), ident, decls,
                            split_decls(lf)))
    return refs, [rel(p) for p in files]


DIRECTIVE = re.compile(r"^\s*:::\s*theorem\s*\{(.*)\}\s*$")
ATTR = re.compile(r"([\w-]+)\s*=\s*\"([^\"]*)\"")


def refs_from_monograph() -> tuple[list[Ref], list[str]]:
    refs, files = [], sorted((ROOT / "monograph").rglob("*.md"))
    for path in files:
        in_fence = False
        for i, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            if line.lstrip().startswith(("```", "~~~")):
                in_fence = not in_fence
                continue
            if in_fence:
                continue
            m = DIRECTIVE.match(line)
            if not m:
                continue
            attrs = dict(ATTR.findall(m.group(1)))
            decls = split_decls(attrs.get("leanDecl"))
            lf = attrs.get("leanFile")
            if not decls and not lf:
                continue
            hid = re.search(r"#([\w:.-]+)", ATTR.sub("", m.group(1)))
            ident = attrs.get("id") or (hid.group(1) if hid else None) or attrs.get("title") or "?"
            refs.append(Ref(f"{rel(path)}:{i}", ident, decls, split_decls(lf)))
    return refs, [rel(p) for p in files]


def ts_blocks(path: Path, start_marker: str) -> list[tuple[int, dict]]:
    """Top-level ``{ key: value, ... }`` blocks of an exported TS array, one key per line."""
    lines = path.read_text(encoding="utf-8").splitlines()
    i = next(k for k, ln in enumerate(lines) if ln.startswith(start_marker))
    out, cur, start = [], None, 0
    for k in range(i + 1, len(lines)):
        ln = lines[k]
        if ln.startswith("];"):
            break
        if re.match(r"^  \{\s*$", ln):
            cur, start = {}, k + 1
        elif re.match(r"^  \},?\s*$", ln) and cur is not None:
            out.append((start, cur))
            cur = None
        elif cur is not None:
            m = re.match(r"^    (\w+)\??:\s*(.*?),?\s*$", ln)
            if m:
                cur[m.group(1)] = ts_value(m.group(2))
    return out


def ts_value(s: str):
    if s.startswith("'") and s.endswith("'"):
        return re.sub(r"\\(.)", r"\1", s[1:-1])
    try:
        return json.loads(s)
    except json.JSONDecodeError:
        return s


def refs_from_theorems_ts() -> list[Ref]:
    refs = []
    for line, b in ts_blocks(THEOREMS_TS, "export const THEOREMS"):
        if b.get("leanDecl") or b.get("leanFile"):
            refs.append(Ref(f"{rel(THEOREMS_TS)}:{line}", str(b.get("id", "?")),
                            split_decls(b.get("leanDecl")), split_decls(b.get("leanFile"))))
    return refs


def audit_refs(idx: DeclIndex) -> tuple[Section, list[Ref]]:
    sec = Section("Lean references")
    yrefs, yfiles = refs_from_yaml()
    mrefs, mfiles = refs_from_monograph()
    refs = yrefs + mrefs
    sec.notes.append(f"Sources: {len(yfiles)} `theorems/*.yml` file(s) ({len(yrefs)} entries), "
                     f"{len(mfiles)} `monograph/**/*.md` file(s) ({len(mrefs)} directives).")
    if not yfiles and THEOREMS_TS.exists():
        trefs = refs_from_theorems_ts()
        refs += trefs
        sec.notes.append(f"No `theorems/*.yml` yet: audited the legacy `{rel(THEOREMS_TS)}` "
                         f"instead ({len(trefs)} entries).")
    ndecl = ok = 0
    for r in refs:
        modules = set()
        for lf in r.lean_files:
            if (LIB_DIR / lf.removeprefix(f"{LIB}/")).is_file():
                modules.add(module_of_file(lf))
            else:
                sec.error(r.source, "missing leanFile", f"`{lf}`", r.ident,
                          "paths relative to `LieCohomology/`; several files: a YAML list or "
                          "`leanFile=\"A/B.lean, C/D.lean\"`")
        module = modules or None
        for name in r.decls:
            ndecl += 1
            if ".." in name:
                a, b = name.split("..", 1)
                sec.error(r.source, "range ref (not a declaration)", f"`{name}`", r.ident,
                          f"list names explicitly (e.g. `{a}`, …, `{b}`)")
                continue
            hits = idx.resolve(name)
            if not hits:
                sug = idx.suggest(name)
                sec.error(r.source, "unknown declaration", f"`{name}`", r.ident,
                          ", ".join(f"`{s}`" for s in sug) or "—")
                continue
            ok += 1
            if module and not any(h["module"] in module for h in hits):
                sec.warn(r.source, "declared in another module", f"`{name}`", r.ident,
                         "leanFile `" + file_of_module(hits[0]["module"]).removeprefix(f"{LIB}/")
                         + "`")
            elif len(hits) > 1 and not module:
                sec.warn(r.source, "ambiguous short name", f"`{name}`", r.ident,
                         ", ".join(f"`{h['name']}`" for h in hits[:4]))
            for h in hits:
                if h.get("axioms"):
                    sec.error(r.source, "cites a declaration with non-standard axioms",
                              f"`{h['name']}`: {', '.join(h['axioms'])}", r.ident)
    sec.notes.append(f"{len(refs)} entries, {ndecl} declaration refs, {ok} resolved.")
    return sec, refs


# --------------------------------------------------------------------------------------------
# Style


def git(*args: str) -> str:
    proc = subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True,
                          encoding="utf-8")
    if proc.returncode != 0:
        raise SystemExit(f"[audit] git {' '.join(args)} failed: {proc.stderr.strip()}")
    return proc.stdout


def changed_files(base: str) -> set[str]:
    mb = git("merge-base", base, "HEAD").strip()
    files = set(git("diff", "--name-only", "--diff-filter=ACMR", mb).split())
    files |= set(git("ls-files", "--others", "--exclude-standard").split())
    return files


def audit_style(base: str | None) -> Section:
    sec = Section("Style")
    changed = changed_files(base) if base else set()
    files = sorted(LIB_DIR.rglob("*.lean"))
    # Line endings are judged on the index (what a commit contains): with `eol=lf` in
    # .gitattributes, a CRLF working copy of an LF blob is a local checkout artefact.
    index_eol = {}
    for ln in git("ls-files", "--eol", "--", LIB).splitlines():
        meta, _, path_ = ln.partition("\t")
        index_eol[path_.strip()] = meta.split()[0].removeprefix("i/")
    bad_files = wt_crlf = 0
    for path in files:
        r = rel(path)
        raw = path.read_bytes()
        issues = []
        if raw.startswith(b"\xef\xbb\xbf"):
            issues.append(("BOM", "UTF-8 byte-order mark"))
        ieol = index_eol.get(r)
        if ieol in ("crlf", "mixed"):
            issues.append(("CRLF", f"index blob has {ieol} line endings"))
        elif b"\r" in raw:
            if ieol is None:
                issues.append(("CRLF", f"{raw.count(b'\r')} CR byte(s) (untracked file)"))
            else:
                wt_crlf += 1
        text = raw.decode("utf-8", errors="replace").lstrip("\ufeff")
        lines = text.split("\n")
        if lines and lines[-1] == "":
            lines.pop()
        if len(lines) >= MAX_LOC:
            issues.append(("LOC", f"{len(lines)} lines (limit < {MAX_LOC})"))
        long = [i for i, ln in enumerate(lines, 1)
                if len(ln.rstrip("\r")) > MAX_LINE and "http://" not in ln
                and "https://" not in ln]
        if long:
            more = f" (+{len(long) - 3} more)" if len(long) > 3 else ""
            issues.append(("line length", f"{len(long)} line(s) > {MAX_LINE} chars: "
                           f"L{', L'.join(map(str, long[:3]))}{more}"))
        if not issues:
            continue
        bad_files += 1
        is_changed = r in changed
        for what, detail in issues:
            if is_changed:
                sec.error(r, what, detail)
            else:
                sec.warn(r, what, detail + (" (grandfathered)" if base else ""))
    scope = (f"{len(changed & {rel(p) for p in files})} changed vs `{base}`" if base
             else "no `--base`: style findings are warnings only")
    sec.notes.append(f"{len(files)} files under `{LIB}/` checked ({scope}); "
                     f"{bad_files} with findings. URL lines are exempt from the length limit.")
    if wt_crlf:
        sec.notes.append(f"{wt_crlf} file(s) have CRLF only in this working copy (LF in git; "
                         f"normalized by `.gitattributes`), not counted.")
    return sec


# --------------------------------------------------------------------------------------------
# Tier-4 certificates

FAMILIES = [
    # key, name, description, theorem short names (first = main statement)
    ("P_n", "Path graphs P_n",
     "Total Betti number of the 2-step nilpotent Lie algebra of P_n is 2^(n-1) * F_{n+2}",
     ["pathTotalBetti_eq_fib"]),
    ("S_n", "Star graphs S_n = K_{1,n}",
     "Closed formula for every Betti number b_p, total Betti number, and essential Betti "
     "number of the star graph S_n",
     ["bettiNumber_starGraph", "totalBetti_starGraph", "essentialBetti_starGraph"]),
    ("K_n", "Complete graphs K_n (free 2-step nilpotent)",
     "b_0, b_1, b_2 (any field) and b_3 (characteristic zero) of K_n",
     ["bettiNumber_completeGraph_two", "bettiNumber_completeGraph_zero",
      "bettiNumber_completeGraph_one", "bettiNumber_completeGraph_three"]),
    ("C_n", "Cycle graphs C_n",
     "Two-sided Fibonacci bounds on the total Betti number of C_{n+3} via P_n and the Gysin "
     "sequence, plus b_0, b_1, b_2",
     ["totalBetti_cycleGraph_bounds", "bettiNumber_cycleGraph_zero",
      "bettiNumber_cycleGraph_one", "bettiNumber_cycleGraph_two"]),
    ("nK_1", "Edgeless graphs nK_1 (abelian)",
     "b_p(nK_1) = C(n, p): the abelian Lie algebra k^n",
     ["bettiNumber_bot"]),
]

BINDER = re.compile(r"\[(?:[\w✝]+ : )?([^\[\]]+)\]")


def field_hypothesis(ty: str) -> dict:
    """Instance hypotheses on the coefficient field, read from a pretty-printed type."""
    insts = [b.strip() for b in BINDER.findall(ty)]
    fvar = next((b.split()[1] for b in insts if b.startswith("Field ") and len(b.split()) == 2),
                None)
    hyps = [b for b in insts if fvar and b.split()[-1] == fvar and len(b.split()) == 2]
    return {"field": fvar, "hypotheses": hyps,
            "charZero": any(h.startswith("CharZero ") for h in hyps),
            "text": " ".join(f"[{h}]" for h in hyps) if hyps else "none"}


def source_url(d: dict) -> str:
    url = f"https://github.com/{REPO_SLUG}/blob/{BRANCH}/{file_of_module(d['module'])}"
    return url + (f"#L{d['line']}" if d.get("line") else "")


def theorem_record(d: dict) -> dict:
    return {"name": d["name"], "module": d["module"], "statement": d.get("type", ""),
            "axioms": sorted(STANDARD_AXIOMS) if not d.get("axioms") else d["axioms"],
            "standardAxiomsOnly": not d.get("axioms"), "sourceUrl": source_url(d)}


def load_catalog(explicit: str | None) -> tuple[list[dict] | None, str | None]:
    cands = [Path(explicit)] if explicit else CATALOG_CANDIDATES
    for p in cands:
        if p.is_file():
            try:
                data = json.loads(p.read_text(encoding="utf-8"))
            except (json.JSONDecodeError, UnicodeDecodeError):
                continue
            gs = [g for g in data.get("graphs", []) if g.get("g6") and g.get("id")]
            if gs:
                return gs, str(p)
    return None, None


def nx_graph(n: int, edges):
    import networkx as nx
    g = nx.Graph()
    g.add_nodes_from(range(n))
    g.add_edges_from(tuple(e) for e in edges)
    return g


def build_certs(idx: DeclIndex, catalog_path: str | None, sec: Section) -> dict:
    import networkx as nx
    catalog, cat_src = load_catalog(catalog_path)
    previous = {}
    if CERTS_PATH.exists():
        try:
            previous = {g["atlasId"]: g for g in
                        json.loads(CERTS_PATH.read_text(encoding="utf-8")).get("graphs", [])}
        except (json.JSONDecodeError, KeyError):
            previous = {}
    if catalog:
        sec.notes.append(f"g6 / GraphLieDB ids matched by isomorphism against `{cat_src}` "
                         f"({len(catalog)} graphs).")
    else:
        sec.notes.append("No canonical catalog found: g6 / ids carried over from the committed "
                         "`lean-certs.json` and re-verified by isomorphism.")
    gldb_canon_fn = None
    if GLDB_CANON.is_file():
        gldb_root = str(GLDB_CANON.parent.parent)
        try:
            sys.path.insert(0, gldb_root)
            from gldb import canon as _gldb_canon
            gldb_canon_fn = _gldb_canon.canonicalize
        except Exception as exc:  # pragma: no cover - optional sibling repo
            sec.warn(str(GLDB_CANON), "could not import gldb.canon", str(exc))
        finally:
            if gldb_root in sys.path:
                sys.path.remove(gldb_root)
    gldb_checked = 0

    atlas_decls = [d for d in idx.by_name.values()
                   if d["module"].startswith(f"{LIB}.Compute.AtlasCerts.")]
    atlas = ts_blocks(GRAPHS_TS, "export const ATLAS_GRAPHS")
    graphs = []
    for line, a in atlas:
        where = f"{rel(GRAPHS_TS)}:{line}"
        aid, n, edges = a["id"], a["n"], sorted(sorted(e) for e in a["edges"])
        g = nx_graph(n, edges)
        rec = {"atlasId": aid, "name": a.get("name", aid), "n": n, "m": len(edges),
               "edges": edges, "betti": a["betti"], "ess": a.get("ess"),
               "total": sum(a["betti"]), "tier": 4}
        if a.get("m") is not None and a["m"] != len(edges):
            sec.error(where, "edge count mismatch", f"m={a['m']} but {len(edges)} edges", aid)
        if a.get("total") is not None and a["total"] != rec["total"]:
            sec.error(where, "total mismatch", f"total={a['total']} but sum(betti)="
                      f"{rec['total']}", aid)
        # canonical g6 + GraphLieDB id
        match = None
        if catalog:
            for c in catalog:
                if c.get("n") == n and len(c.get("edges", [])) == len(edges) and \
                        nx.is_isomorphic(g, nx_graph(n, c["edges"])):
                    match = c
                    break
            if match is None:
                sec.error(where, "no isomorphic graph in catalog", "", aid)
            else:
                if match.get("betti") != a["betti"]:
                    sec.error(where, "betti differs from catalog",
                              f"atlas {a['betti']} vs {match['id']} {match.get('betti')}", aid)
                if a.get("ess") and match.get("ess") and match["ess"] != a["ess"]:
                    sec.error(where, "ess differs from catalog",
                              f"atlas {a['ess']} vs {match['id']} {match['ess']}", aid)
        elif aid in previous:
            match = {"id": previous[aid]["gldbId"], "g6": previous[aid]["g6"]}
        if match:
            rec["gldbId"], rec["g6"] = match["id"], match["g6"]
            g6g = nx.from_graph6_bytes(match["g6"].encode())
            if not nx.is_isomorphic(g, g6g):
                sec.error(where, "g6 does not decode to this graph", match["g6"], aid)
            if not re.fullmatch(rf"DM-{n}-\d+", match["id"]):
                sec.error(where, "unexpected GraphLieDB id", match["id"], aid)
            if gldb_canon_fn is not None:
                _, cg6, _ = gldb_canon_fn(n, edges)
                gldb_checked += 1
                if cg6 != match["g6"]:
                    sec.error(where, "g6 differs from gldb.canon.canonicalize",
                              f"catalog `{match['g6']}` vs gldb.canon `{cg6}`", aid)
        # theorems
        module = module_of_file(a["leanFile"]) if a.get("leanFile") else None
        betti_hits = [h for h in idx.resolve(a.get("leanDecl", "")) if h["module"] == module]
        if not betti_hits:
            sec.error(where, "Betti theorem not found", f"`{a.get('leanDecl')}` in `{module}`",
                      aid)
            graphs.append(rec)
            continue
        bt = betti_hits[0]
        key = split_name(bt["name"])[-1].removeprefix("bettiNumber_")
        ess = sorted((d for d in atlas_decls if d["kind"] == "theorem" and
                      split_name(d["name"])[-1].startswith(f"essentialBetti_{key}_")),
                     key=lambda d: (d["module"], d.get("line") or 0))
        check_decls = sorted((d for d in atlas_decls if d["kind"] == "theorem" and
                              re.fullmatch(rf"{re.escape(key)}(Ess)?Cert\w*_ok",
                                           split_name(d["name"])[-1])),
                             key=lambda d: d["name"])
        fh = field_hypothesis(bt.get("type", ""))
        rec.update({
            "module": bt["module"],
            "theorem": bt["name"],
            "statement": bt.get("type", ""),
            "essentialTheorems": [d["name"] for d in ess],
            "kernelChecks": [d["name"] for d in check_decls],
            "fieldHypothesis": fh["text"],
            "charZero": fh["charZero"],
            "sourceUrl": source_url(bt),
        })
        axioms = sorted({ax for d in [bt, *ess, *check_decls] for ax in d.get("axioms", [])})
        rec["axioms"] = axioms or sorted(STANDARD_AXIOMS)
        rec["standardAxiomsOnly"] = not axioms
        if axioms:
            sec.error(where, "certificate uses non-standard axioms", ", ".join(axioms), aid)
        graphs.append(rec)

    families = []
    for key, name, desc, thms in FAMILIES:
        recs = []
        for t in thms:
            hits = [h for h in idx.resolve(t) if h["kind"] == "theorem"]
            if not hits:
                sec.error("certs/families", "family theorem not found", f"`{t}`", key,
                          ", ".join(f"`{s}`" for s in idx.suggest(t)))
                continue
            if len(hits) > 1:
                sec.warn("certs/families", "ambiguous family theorem", f"`{t}`", key)
            recs.append(hits[0])
            if hits[0].get("axioms"):
                sec.error("certs/families", "non-standard axioms",
                          ", ".join(hits[0]["axioms"]), key)
        if not recs:
            continue
        fh = field_hypothesis(recs[0].get("type", ""))
        families.append({
            "key": key, "name": name, "description": desc, "tier": 4,
            "theorem": recs[0]["name"], "module": recs[0]["module"],
            "statement": recs[0].get("type", ""), "fieldHypothesis": fh["text"],
            "charZero": fh["charZero"], "sourceUrl": source_url(recs[0]),
            "theorems": [theorem_record(d) | {"fieldHypothesis":
                                              field_hypothesis(d.get("type", ""))["text"]}
                         for d in recs],
            "standardAxiomsOnly": not any(d.get("axioms") for d in recs),
        })

    def gkey(g):
        m = re.fullmatch(r"DM-(\d+)-(\d+)", g.get("gldbId", ""))
        return (int(m.group(1)), int(m.group(2))) if m else (g["n"], 1 << 30), g["atlasId"]

    graphs.sort(key=gkey)
    families.sort(key=lambda f: f["key"])
    if gldb_canon_fn is not None:
        sec.notes.append(f"Cross-checked {gldb_checked}/{len(graphs)} g6 strings against "
                         f"`{GLDB_CANON}` (`canonicalize`).")
    return {
        "schemaVersion": CERTS_SCHEMA_VERSION,
        "repo": f"https://github.com/{REPO_SLUG}",
        "branch": BRANCH,
        "leanVersion": read_toolchain(),
        "mathlibRev": read_mathlib_rev(),
        "axiomsAllowed": sorted(STANDARD_AXIOMS),
        "tier": {"4": "kernel-checked Lean theorem, standard axioms only"},
        "counts": {"graphs": len(graphs), "families": len(families)},
        "graphs": graphs,
        "families": families,
    }


def dump_certs(certs: dict) -> str:
    return json.dumps(certs, ensure_ascii=False, indent=2, sort_keys=True) + "\n"


def read_toolchain() -> str:
    return (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()


def read_mathlib_rev() -> str:
    data = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    return next((p.get("rev", "") for p in data.get("packages", [])
                 if p.get("name") == "mathlib"), "")


def audit_certs(idx: DeclIndex, args) -> tuple[Section, dict]:
    sec = Section("Certificates")
    certs = build_certs(idx, args.catalog, sec)
    text = dump_certs(certs)
    ng, nf = len(certs["graphs"]), len(certs["families"])
    if ng != 23:
        sec.error(rel(GRAPHS_TS), "expected 23 Atlas graphs", f"found {ng}")
    if nf != len(FAMILIES):
        sec.error("certs/families", f"expected {len(FAMILIES)} families", f"found {nf}")
    if args.check_certs:
        committed = CERTS_PATH.read_text(encoding="utf-8") if CERTS_PATH.exists() else None
        if committed != text:
            sec.error(rel(CERTS_PATH), "stale certificate file",
                      "missing" if committed is None else "differs from a fresh build",
                      suggestion="run `python scripts/audit_lean_pr.py --all --write-certs`")
        else:
            sec.notes.append(f"`{rel(CERTS_PATH)}` is up to date.")
    if args.write_certs:
        write_lf(CERTS_PATH, text)
        sec.notes.append(f"Wrote `{rel(CERTS_PATH)}` ({ng} graphs, {nf} families).")
    return sec, certs


# --------------------------------------------------------------------------------------------
# Report


def md_escape(s: str) -> str:
    return str(s).replace("|", "\\|").replace("\n", " ")


def findings_table(sec: Section, limit: int = 200) -> list[str]:
    if not sec.findings:
        return []
    cols_id = any(f.ident for f in sec.findings)
    cols_sug = any(f.suggestion for f in sec.findings)
    head = ["", "Location"] + (["Id"] if cols_id else []) + ["Problem", "Detail"] + \
        (["Suggestion"] if cols_sug else [])
    out = ["| " + " | ".join(head) + " |", "|" + "---|" * len(head)]
    order = sorted(sec.findings, key=lambda f: (f.level != "error", f.where))
    for f in order[:limit]:
        row = ["❌" if f.level == "error" else "⚠️", f"`{f.where}`"] + \
            ([md_escape(f.ident)] if cols_id else []) + [md_escape(f.what), md_escape(f.detail)] \
            + ([md_escape(f.suggestion)] if cols_sug else [])
        out.append("| " + " | ".join(row) + " |")
    if len(order) > limit:
        out.append(f"\n… {len(order) - limit} more not shown.")
    return out


def render(sections: list[Section], certs: dict | None, manifest_notes: list[str],
           args) -> str:
    nerr = sum(len(s.errors) for s in sections)
    nwarn = sum(len(s.warnings) for s in sections)
    verdict = "❌ **FAIL**" if nerr else "✅ **PASS**"
    out = ["# PR Audit Report", "",
           f"{verdict} — {nerr} error(s), {nwarn} warning(s). "
           f"Base: `{args.base or '—'}` · Lean `{read_toolchain()}` · "
           f"Mathlib `{read_mathlib_rev()[:12]}`", "",
           "| Check | Status | Errors | Warnings |", "|---|---|---|---|"]
    for s in sections:
        st = "❌" if s.errors else ("⚠️" if s.warnings else "✅")
        out.append(f"| {s.name} | {st} | {len(s.errors)} | {len(s.warnings)} |")
    out += [""] + [f"> {n}" for n in manifest_notes]
    for s in sections:
        out += ["", f"## {s.name}", ""]
        out += [f"- {n}" for n in s.notes]
        tbl = findings_table(s)
        if tbl:
            out += [""] + tbl
        if s.name == "Certificates" and certs:
            out += ["", "| Atlas | GraphLieDB | g6 | n | m | total | Theorem | Field | Axioms |",
                    "|---|---|---|---|---|---|---|---|---|"]
            for g in certs["graphs"]:
                thm = split_name(g.get("theorem", "—"))[-1]
                extra = f" (+{len(g['essentialTheorems'])} ess)" if g.get(
                    "essentialTheorems") else ""
                out.append(f"| {md_escape(g['atlasId'])} | {g.get('gldbId', '—')} | "
                           f"`{md_escape(g.get('g6', '—'))}` | {g['n']} | {g['m']} | "
                           f"{g['total']} | `{thm}`{extra} | {md_escape(g.get('fieldHypothesis', '—'))} | "
                           f"{'standard' if g.get('standardAxiomsOnly') else '❌'} |")
            out += ["", "| Family | Theorem(s) | Field | Axioms |", "|---|---|---|---|"]
            for f in certs["families"]:
                names = ", ".join(f"`{split_name(t['name'])[-1]}`" for t in f["theorems"])
                fhs = list(dict.fromkeys(t["fieldHypothesis"] for t in f["theorems"]))
                out.append(f"| {md_escape(f['key'])} | {names} | {md_escape(' / '.join(fhs))}"
                           f" | {'standard' if f['standardAxiomsOnly'] else '❌'} |")
    return "\n".join(out) + "\n"


# --------------------------------------------------------------------------------------------


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0],
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--all", action="store_true",
                    help="run every check (axioms, refs, style, certs)")
    ap.add_argument("--axioms", action="store_true", help="axiom audit")
    ap.add_argument("--refs", action="store_true", help="leanDecl/leanFile reference audit")
    ap.add_argument("--style", action="store_true", help="style audit")
    ap.add_argument("--certs", action="store_true", help="build Tier-4 certificates")
    ap.add_argument("--base", help="git ref of the PR base; style errors for changed files")
    ap.add_argument("--manifest", default=str(DEFAULT_MANIFEST), help="cached manifest path")
    ap.add_argument("--refresh", action="store_true", help="re-run AuditDecls.lean")
    ap.add_argument("--report", help="also write the Markdown report to this path")
    ap.add_argument("--write-certs", action="store_true", help=f"write {rel(CERTS_PATH)}")
    ap.add_argument("--check-certs", action="store_true",
                    help=f"fail if {rel(CERTS_PATH)} is stale")
    ap.add_argument("--catalog", help="canonical graph catalog (graphs[] with id, g6, edges)")
    args = ap.parse_args(argv)
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    if args.all:
        args.axioms = args.refs = args.style = args.certs = True
    if args.write_certs or args.check_certs:
        args.certs = True
    if not (args.axioms or args.refs or args.style or args.certs):
        ap.error("choose --all or at least one of --axioms/--refs/--style/--certs")

    sections: list[Section] = []
    manifest_notes: list[str] = []
    certs = None
    idx = None
    if args.axioms or args.refs or args.certs:
        manifest, manifest_notes = load_manifest(Path(args.manifest), args.refresh)
        idx = DeclIndex(manifest["decls"])
    if args.axioms:
        sections.append(audit_axioms(manifest["decls"]))
    if args.refs:
        sections.append(audit_refs(idx)[0])
    if args.style:
        sections.append(audit_style(args.base))
    if args.certs:
        sec, certs = audit_certs(idx, args)
        sections.append(sec)

    report = render(sections, certs, manifest_notes, args)
    sys.stdout.write(report)
    if args.report:
        write_lf(Path(args.report), report)
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8", newline="\n") as fh:
            fh.write(report)
    return 1 if any(s.errors for s in sections) else 0


if __name__ == "__main__":
    sys.exit(main())
