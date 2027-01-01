# Getting Started

> Exported from [`monograph/guide/getting-started.md`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/monograph/guide/getting-started.md)  
> Online: [https://sjbevins.github.io/LieCohomology/guide/getting-started/](https://sjbevins.github.io/LieCohomology/guide/getting-started/)  
> Lean `v4.38.0-rc2` · Mathlib `7faef73f` · 109 modules · 2,908 declarations · 0 `sorry`

This guide walks you through setting up `LieCohomology`, verifying the Lean 4 library, downloading offline copies of this monograph, promoting future modules from `Experimental/`, and previewing the Astro Starlight wiki locally.

## Portable Monograph Exports

Every page in this wiki is compiled deterministically from pure Markdown (`monograph/**/*.md`) and modular YAML (`theorems/*.yml`). You can download standalone offline editions anytime:

- **[Complete Monograph — Markdown (`.md`)](https://sjbevins.github.io/LieCohomology/exports/LieCohomology-Monograph.md)** — all chapters concatenated with resolved theorem blocks, portable across GitHub, Obsidian, and Pandoc.
- **[Complete Monograph — LaTeX (`.tex`)](https://sjbevins.github.io/LieCohomology/exports/LieCohomology-Monograph.tex)** — clean LaTeX book with `\begin{theorem}...\end{theorem}` environments and Lean source cross-references.
- **[Tier-4 Lean Certificates (`lean-certs.json`)](https://sjbevins.github.io/LieCohomology/data/lean-certs.json)** — machine-readable registry of all 23 kernel-certified graphs and 5 infinite families ingested by [GraphLieDB](https://sjbevins.github.io/GraphLieDB/).

Individual pages also carry a **Download Markdown** button at the top of the page.

## Prerequisites & Local Setup

1. Install [elan](https://github.com/leanprover/elan) (the Lean version manager).
2. Clone the repository and fetch prebuilt Mathlib `.olean` artifacts (**never** build Mathlib from source):

   ```sh
   git clone https://github.com/sjbevins/LieCohomology.git
   cd LieCohomology
   lake exe cache get
   ```

3. Verify the full library checks on branch `ai-formalization`:

   ```sh
   lake build --wfail                          # Verified library (0 warnings, 0 sorry)
   lake test                                   # Standard axioms only; no Experimental imports
   lake exe mk_all --check --lib LieCohomology # Confirm LieCohomology.lean lists every module
   lake lint                                   # Mathlib environment linters on LieCohomology
   ```

## Two-Layer Workspace Model

| Directory | Purpose | Rules |
|---|---|---|
| `Experimental/` | Optional workbench for future research | Currently empty of `.lean` files; `sorry` allowed |
| `LieCohomology/` | Verified library (16/16 top-level modules, 109 modules) | Zero `sorry`, zero extra axioms, Mathlib style linters on |
| `LieCohomology/ForMathlib/` | Upstreamable Mathlib modules | Mathlib imports only; exact target Mathlib path |

`Audit.lean` (run by `lake test`) enforces both that every declaration in `LieCohomology` depends only on `propext`, `Classical.choice`, and `Quot.sound`, and that nothing in `LieCohomology` imports from `Experimental`.

## Recommended Reading Order

To tour the verified library (on `ai-formalization`; switch to `main` for the tutor-mode scaffolds):

1. **Warm-up (self-contained):**
   - `LieCohomology/DaniMainkar/Basic.lean` (`LieRing`, `LieAlgebra`, nilpotency, basis, `isoEquiv`)
   - `LieCohomology/ForMathlib/LinearAlgebra/Matrix/RankCert.lean` (`Matrix.rank_eq_of_cert`)
2. **Core Chevalley–Eilenberg cohomology:**
   - `LieCohomology/ForMathlib/Algebra/Lie/Cohomology/Basic.lean`
   - `LieCohomology/ForMathlib/Algebra/Lie/Cohomology/LowDegree.lean`
   - `LieCohomology/ForMathlib/Algebra/Lie/Cohomology/CartanMagic.lean`
3. **Exact sequences & algebra structure:**
   - `LieCohomology/ForMathlib/Algebra/Lie/Cohomology/Dixmier.lean`
   - `LieCohomology/ForMathlib/Algebra/Lie/Cohomology/Gysin.lean`
   - `LieCohomology/ForMathlib/Algebra/Lie/Cohomology/CupProduct.lean`
4. **Dani–Mainkar theory & literature:**
   - `LieCohomology/DaniMainkar/Grading.lean` → `ExactSeqs.lean` → `Essential.lean`
   - `LieCohomology/DaniMainkar/Literature.lean` → `PathGraphs.lean` (15 submodules) → `Hypergraph.lean` (19 submodules)
5. **Computation:**
   - `LieCohomology/Compute/DiffMatrix.lean` and `LieCohomology/Compute/RREF.lean`

## Promoting a Future Module

When adding a new module in `Experimental/` and closing every `sorry`:

```sh
git mv Experimental/<path>.lean LieCohomology/<path>.lean
# Update any `public import Experimental.*` lines to `public import LieCohomology.*`
lake exe mk_all --lib LieCohomology
lake build --wfail
lake test
lake lint
```

See [Contributing Lean Proofs & Notes](https://sjbevins.github.io/LieCohomology/guide/contributing-lean/) for YAML theorem registration, community notes, and the automated PR Audit Bot.

## Building & Previewing This Wiki Locally

Edit pure Markdown under `monograph/` or theorem YAML under `theorems/`, then compile and preview:

```sh
python scripts/sync_wiki_data.py     # Refresh repoStats.json from Lean files
python scripts/compile_monograph.py  # Compile monograph/ + theorems/ -> wiki/src/
python scripts/export_monograph.py   # Generate .md / .tex exports in wiki/public/exports/
cd wiki
npm install
npm run dev
```
