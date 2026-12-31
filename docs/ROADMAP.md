# Roadmap & Mathlib Upstreaming Guide

This roadmap tracks all **16** Mathlib-mirrored modules. Every file starts in `Experimental/` as a
type-checked scaffold and promotes 1-to-1 into `LieCohomology/` once all `sorry`s are closed and
the full verification suite passes.

## Module Mapping

| Workbench (`Experimental/`) | Verified target (`LieCohomology/`) | Core milestones |
|---|---|---|
| `ForMathlib/Algebra/Lie/Cohomology/Basic.lean` | `ForMathlib/Algebra/Lie/Cohomology/Basic.lean` | `removeTwo`, `cochain`, `interiorProduct`, `lieDeriv`, `ceDifferential` |
| `ForMathlib/Algebra/Lie/Cohomology/LowDegree.lean` | `ForMathlib/Algebra/Lie/Cohomology/LowDegree.lean` | Equivalences with `oneCochain`, `twoCochain`, `d₁₂`, `d₂₃` |
| `ForMathlib/Algebra/Lie/Cohomology/CartanMagic.lean` | `ForMathlib/Algebra/Lie/Cohomology/CartanMagic.lean` | Cartan magic formula, `d² = 0`, `ceCochainComplex`, `ceCohomology`, trivial `L`-action, `pullbackHom` |
| `ForMathlib/Algebra/Lie/Cohomology/Dixmier.lean` | `ForMathlib/Algebra/Lie/Cohomology/Dixmier.lean` | Codim-1 splitting, short exact sequence of complexes, connecting map `L_X` |
| `ForMathlib/Algebra/Lie/Cohomology/Gysin.lean` | `ForMathlib/Algebra/Lie/Cohomology/Gysin.lean` | 1D central ideal splitting, short exact sequence of complexes, Gysin LES |
| `ForMathlib/Algebra/Lie/Cohomology/CupProduct.lean` | `ForMathlib/Algebra/Lie/Cohomology/CupProduct.lean` | `cupProduct` via `domCoprod`, graded Leibniz rule, graded-commutativity, associativity |
| `ForMathlib/LinearAlgebra/Matrix/RankCert.lean` | `ForMathlib/LinearAlgebra/Matrix/RankCert.lean` | `Matrix.rank_eq_of_cert` (zero-extra-axiom kernel rank certificate) |
| `DaniMainkar/Basic.lean` | `DaniMainkar/Basic.lean` | `OrderedEdge`, `DaniMainkar R G`, `LieRing`/`LieAlgebra`, 2-step nilpotency, basis, `isoEquiv`, `lift` |
| `DaniMainkar/Grading.lean` | `DaniMainkar/Grading.lean` | Weight grading `genWeight`, `subsetWeight`, `weightCochain`, preservation under `d` |
| `DaniMainkar/ExactSeqs.lean` | `DaniMainkar/ExactSeqs.lean` | Vertex-deletion (Dixmier) and edge-deletion (Gysin) specializations |
| `DaniMainkar/Examples.lean` | `DaniMainkar/Examples.lean` | `P_n`, `K_n`, `C_n`, `P_3`, `K_3`, `C_4` |
| `DaniMainkar/Essential.lean` | `DaniMainkar/Essential.lean` | Essential cohomology `ℋ•(G)`, induced-subgraph decomposition (ABGGLP 2025), Euler char |
| `DaniMainkar/Literature.lean` | `DaniMainkar/Literature.lean` | `b_0/b_1/b_2`, Poincaré duality, symplectic criterion, rigidity, stars `S_n`, Tirao bound |
| `DaniMainkar/PathGraphs.lean` | `DaniMainkar/PathGraphs.lean` | `arXiv:2611.17014v2`: computable `pathPQRT`/`θ`/`Ψ`, Thms. 3.10, 4.3, 5.4, 6.1, Prop. 5.6, Cor. 6.3 |
| `Compute/DiffMatrix.lean` | `Compute/DiffMatrix.lean` | `ceDiffMatrix`, weight-blocked `dmDiffMatrix`, `cochainBasis`, `ceDiffMatrix_toLin_eq`, `finrank_cohomology_eq` |
| `Compute/RREF.lean` | `Compute/RREF.lean` | Computable RREF (`ℚ` / `ZMod p`), certificates, Betti numbers, Poincaré poly, Dixmier `θ_X` |

## Suggested Proof Order (Literature First)

1. `DaniMainkar/Basic.lean` and `ForMathlib/LinearAlgebra/Matrix/RankCert.lean`.
2. `ForMathlib/Algebra/Lie/Cohomology/Basic.lean` → `LowDegree.lean` → `CartanMagic.lean`.
3. `ForMathlib/Algebra/Lie/Cohomology/Dixmier.lean`, `Gysin.lean`, and `CupProduct.lean`.
4. `DaniMainkar/Grading.lean` → `ExactSeqs.lean` → `Essential.lean`.
5. Classical literature: `DaniMainkar/Literature.lean` (`b_0, b_1, b_2`, duality, symplectic,
   stars, Tirao bound).
6. Path graphs: `DaniMainkar/PathGraphs.lean` (`arXiv:2611.17014v2`, including Theorem 6.4 saddle-point
   asymptotics as a future complex-analysis follow-up module).
7. New unpublished results (in new modules once the literature baseline is verified!).
8. `Compute/DiffMatrix.lean` and `Compute/RREF.lean` (can be built in parallel at any point).

## Promotion Workflow

1. Close every `sorry` in `Experimental/<path>.lean`.
2. Move the file 1-to-1: `git mv Experimental/<path>.lean LieCohomology/<path>.lean` and change its
   imports from `Experimental.*` to `LieCohomology.*`.
3. Run:
   - `lake exe mk_all --lib LieCohomology`
   - `lake build --wfail`
   - `lake test`
   - `lake lint`
4. Keep `Experimental/` completely isolated from `LieCohomology/` (`lake test` enforces this).

## Proposed Mathlib PR Slicing

1. **PR 1:** `Mathlib/Algebra/Lie/Cohomology/Basic.lean` + `LowDegree.lean`.
2. **PR 2:** `Mathlib/Algebra/Lie/Cohomology/CartanMagic.lean`.
3. **PR 3:** `Mathlib/Algebra/Lie/Cohomology/Dixmier.lean` + `Gysin.lean`.
4. **PR 4:** `Mathlib/Algebra/Lie/Cohomology/CupProduct.lean`.
5. **Standalone Utility PR:** `Mathlib/LinearAlgebra/Matrix/RankCert.lean`.
