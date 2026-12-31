# Getting Started

This guide walks you through setting up `LieCohomology`, navigating the verified library,
promoting future modules from `Experimental/`, and previewing this wiki locally.

## Prerequisites & Local Setup

1. Install [elan](https://github.com/leanprover/elan) (the Lean version manager).
2. Clone the repository and fetch prebuilt Mathlib `.olean` files (**never** build Mathlib from
   source):

   ```sh
   git clone https://github.com/sjbevins/LieCohomology.git
   cd LieCohomology
   lake exe cache get
   ```

3. Verify the baseline toolchain and checks:

   ```sh
   lake build --wfail                         # Verified library (0 warnings, 0 sorry)
   lake test                                  # Standard axioms only; no imports from Experimental
   lake exe mk_all --check --lib LieCohomology # Confirm LieCohomology.lean lists every module
   lake lint                                  # Mathlib environment linters on LieCohomology
   ```

## Two-Layer Workspace Model

| Directory | Purpose | Rules |
|---|---|---|
| `Experimental/` | Optional workbench for future research | Currently empty of `.lean` files; `sorry` allowed |
| `LieCohomology/` | Verified library (16/16 top-level modules, 40 modules) | Zero `sorry`, zero extra axioms, Mathlib style linters on |
| `LieCohomology/ForMathlib/` | Upstreamable Mathlib modules | Mathlib imports only; exact target Mathlib path |

`Audit.lean` (run by `lake test`) enforces both that every declaration in `LieCohomology` depends
only on `propext`, `Classical.choice`, and `Quot.sound`, and that nothing in `LieCohomology`
imports from `Experimental`.

## Recommended Reading & Exploration Order

To tour the verified library (on `ai-formalization`; switch to `main` for the tutor-mode
scaffolds), this order minimizes prerequisites and builds up logically:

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
   - `LieCohomology/DaniMainkar/Literature.lean` (11 submodules) → `PathGraphs.lean` (12 submodules)
5. **Computation:**
   - `LieCohomology/Compute/DiffMatrix.lean` and `LieCohomology/Compute/RREF.lean`

## Promoting a Future Module

When adding a new module in `Experimental/` and completing its proofs with zero `sorry`:

```sh
git mv Experimental/<path>.lean LieCohomology/<path>.lean
# Update any `public import Experimental.*` lines to `public import LieCohomology.*`
lake exe mk_all --lib LieCohomology
lake build --wfail
lake test
lake lint
```

## Previewing This Wiki Locally

To edit and preview the MkDocs Material wiki (including MathJax, Mermaid diagrams, and the
interactive graph explorer):

```sh
pip install mkdocs-material pymdown-extensions
mkdocs serve
```

Then open `http://127.0.0.1:8000/`. Pushing changes under `docs/**` or `mkdocs.yml` to `main`
automatically builds (`mkdocs build --strict`) and deploys to GitHub Pages via
`.github/workflows/pages.yml`.
