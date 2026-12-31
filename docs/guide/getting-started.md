# Getting Started

This guide walks you through setting up `LieCohomology`, working through the tutor-mode scaffolds,
promoting completed modules to the verified library, and previewing this wiki locally.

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
   lake build --wfail       # Verified library (0 warnings, 0 sorry)
   lake test                # Standard axioms only; no imports from Experimental
   lake lint                # Mathlib environment linters on LieCohomology
   lake build Experimental  # Type-check all 16 workbench scaffolds (sorry allowed)
   ```

## Two-Layer Workspace Model

| Directory | Purpose | Rules |
|---|---|---|
| `Experimental/` | Active workbench & tutor scaffolds | `sorry` allowed; mirrors target paths 1-to-1 |
| `LieCohomology/` | Verified library | Zero `sorry`, zero extra axioms, Mathlib style linters on |
| `LieCohomology/ForMathlib/` | Upstreamable Mathlib modules | Mathlib imports only; exact target Mathlib path |

`Audit.lean` (run by `lake test`) enforces both that every declaration in `LieCohomology` depends
only on `propext`, `Classical.choice`, and `Quot.sound`, and that nothing in `LieCohomology`
imports from `Experimental`.

## Recommended Learning & Formalization Order

If you are working through the formalization from scratch, this order minimizes prerequisites and
gets early wins:

1. **Warm-up (self-contained):**
   - `Experimental/DaniMainkar/Basic.lean` (`LieRing`, `LieAlgebra`, nilpotency, basis, `isoEquiv`)
   - `Experimental/ForMathlib/LinearAlgebra/Matrix/RankCert.lean` (`Matrix.rank_eq_of_cert`)
2. **Core Chevalley–Eilenberg cohomology:**
   - `Experimental/ForMathlib/Algebra/Lie/Cohomology/Basic.lean`
   - `Experimental/ForMathlib/Algebra/Lie/Cohomology/LowDegree.lean`
   - `Experimental/ForMathlib/Algebra/Lie/Cohomology/CartanMagic.lean`
3. **Exact sequences & algebra structure:**
   - `Experimental/ForMathlib/Algebra/Lie/Cohomology/Dixmier.lean`
   - `Experimental/ForMathlib/Algebra/Lie/Cohomology/Gysin.lean`
   - `Experimental/ForMathlib/Algebra/Lie/Cohomology/CupProduct.lean`
4. **Dani–Mainkar theory & literature:**
   - `Experimental/DaniMainkar/Grading.lean` → `ExactSeqs.lean` → `Essential.lean`
   - `Experimental/DaniMainkar/Literature.lean` → `PathGraphs.lean`
5. **Computation:**
   - `Experimental/Compute/DiffMatrix.lean` and `Experimental/Compute/RREF.lean`

## Promoting a Finished Module

Once a module under `Experimental/` compiles with zero `sorry`:

```sh
git mv Experimental/<path>.lean LieCohomology/<path>.lean
# Update any `public import Experimental.*` lines to `public import LieCohomology.*`
lake exe mk_all --lib LieCohomology
lake build --wfail
lake test
lake lint
lake env leanchecker LieCohomology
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
