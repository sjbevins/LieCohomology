# Contributing Lean Proofs & Notes

> Exported from [`monograph/guide/contributing-lean.md`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/monograph/guide/contributing-lean.md)  
> Online: [https://sjbevins.github.io/LieCohomology/guide/contributing-lean/](https://sjbevins.github.io/LieCohomology/guide/contributing-lean/)  
> Lean `v4.38.0-rc2` · Mathlib `7faef73f` · 109 modules · 2,908 declarations · 0 `sorry`

`LieCohomology` separates **authoritative Lean 4 proofs** (`LieCohomology/`), **structured theorem metadata** (`theorems/*.yml`), and **portable prose** (`monograph/**/*.md`). Contributors never have to edit React, JSX, Astro, or a single giant data file — pull requests stay small, reviewable, and conflict-free.

## Three Ways to Contribute

1. **Add a Lean 4 proof** in `LieCohomology/` (or prototype first in `Experimental/`).
2. **Register a theorem** by adding a small YAML entry to the matching file under `theorems/*.yml` (or `theorems/contributions.yml` for new papers).
3. **Write a companion note** in pure CommonMark under `monograph/contributions/<your-topic>.md` — see [`monograph/contributions/README.md`](https://sjbevins.github.io/LieCohomology/contributions/readme/).

## Step-by-Step Lean PR Workflow

### 1. Write the Proof Under Repository Rules

Every verified file under `LieCohomology/` must satisfy:

- Apache-2.0 header, `module`, and `@[expose] public section`
- LF line endings, no UTF-8 BOM
- Lines at most **100 characters**, files under **1,000 lines** (split helper modules when approaching the cap)
- Zero `sorry`, `admit`, declared `axiom`, `native_decide`, or `bv_decide`
- Only Lean's standard axioms: `propext`, `Classical.choice`, `Quot.sound`
- Docstrings on public declarations

Keep your root aggregator up to date:

```sh
lake exe mk_all --lib LieCohomology
```

### 2. Verify Locally

```sh
lake exe mk_all --check --lib LieCohomology
lake build --wfail
lake test    # Runs Audit.lean: transitive axiom check + no Experimental imports
lake lint    # Mathlib environment linters
```

If you only want to type-check a single edited file quickly without rebuilding downstream targets, run:

```sh
lake env lean '-DmaxSynthPendingDepth=3' '-DautoImplicit=false' \
  '-Dweak.linter.mathlibStandardSet=true' LieCohomology/Path/To/File.lean
```

### 3. Register Your Theorem in `theorems/*.yml`

Add an entry matching [`schema/theorem.schema.json`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/schema/theorem.schema.json) to the right YAML file (`for-mathlib.yml`, `classical.yml`, `dani-mainkar.yml`, `path-graphs-2611-17014.yml`, `hypergraphs-aldi-bevins.yml`, `recent-2026.yml`, or `contributions.yml`):

```yaml
- id: 'my-paper-thm-1'
  paper: 'Author (2027)'
  number: 'Thm. 1'
  title: 'Short descriptive title'
  latexStatement: 'b_p(G) = \dots'
  category: 'Classical & Dani–Mainkar'
  status: 'verified'
  fieldHypothesis: 'any Field k'
  leanDecl:
    - my_theorem_name
  leanFile: 'DaniMainkar/Literature/MyFile.lean'
```

Use a globally unique kebab-case `id`. Put **exact** Lean declaration names (full name or unique namespace suffix) in `leanDecl` — never wildcards or ranges like `a..b`.

### 4. Optionally Add a Portable Markdown Note

Write plain CommonMark with standard `$...$` / `$$...$$` math under `monograph/contributions/my-topic.md`. Embed any registered theorem box with a directive (zero JSX!):

```markdown
:::theorem{id="my-paper-thm-1"}
State the result in clean LaTeX math and explain its proof idea.
:::
```

**Heading rule:** use Unicode subscripts and superscripts in Markdown headings (`## Theorem 1 for Pₙ`), never raw `$...$` math inside headings — Starlight's table of contents strips MathML.

### 5. Run the Local PR Audit, Compiler & Exporters

```sh
python scripts/audit_lean_pr.py --all --write-certs   # Checks axioms, refs, style & lean-certs.json
python scripts/compile_monograph.py                   # Compiles monograph/ + theorems/ -> wiki/src/
python scripts/export_monograph.py                    # Builds .md and .tex exports in wiki/public/exports/
python scripts/sync_wiki_data.py                      # Refreshes repoStats.json
cd wiki && npm run build                              # Confirms clean Astro Starlight build
```

You do **not** need to hand-edit `wiki/src/data/theorems.ts` or any `.mdx` file under `wiki/src/content/docs/` — both are generated deterministically by `scripts/compile_monograph.py`.

## What the Automated PR Audit Bot Checks

Every pull request against `main` or `ai-formalization` runs `.github/workflows/pr-audit.yml`, which posts a **PR Audit Summary Comment** covering:

| Check | Fails PR when |
|---|---|
| `mk_all --check --lib LieCohomology` | A module file is missing or stale in `LieCohomology.lean` |
| `lake build --wfail` | Any compilation error or warning |
| `lake test` (`Audit.lean`) | Any non-standard axiom or `Experimental` import |
| `lake lint` | Mathlib environment linter failure |
| `AuditDecls.lean` + `audit_lean_pr.py` | Any broken `leanDecl` ref, missing `leanFile`, or non-standard axiom on a referenced theorem |
| Style check on changed `.lean` files | A changed file exceeds 1,000 lines, has a line over 100 chars, uses CRLF, or has a UTF-8 BOM (pre-existing violations in untouched files are grandfathered as warnings) |
| Monograph compile + export + Astro build | Invalid YAML schema, unknown `:::theorem{id="..."}` reference, broken directive, or build error |

Merges to `main` or `ai-formalization` automatically deploy the updated wiki, `.md` / `.tex` exports, and `wiki/public/data/lean-certs.json` (consumed by [`GraphLieDB`](https://sjbevins.github.io/GraphLieDB/) to promote graphs to Trust Tier 4).
