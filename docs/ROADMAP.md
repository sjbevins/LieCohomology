# Roadmap & Mathlib Upstreaming Guide

This roadmap tracks all **16** Mathlib-mirrored top-level modules. On branch `ai-formalization`,
all **16/16 top-level modules** (**40 modules**, **1,187 declarations**) are verified with
zero `sorry` under `LieCohomology/` (`main` preserves the tutor-mode baseline). Future work starts
in `Experimental/` and promotes 1-to-1 into `LieCohomology/` once all `sorry`s are closed and the
full verification suite passes.

## Module Mapping

| Module (`LieCohomology/`) | Status | Core milestones |
|---|---|---|
| `ForMathlib/Algebra/Lie/Cohomology/Basic.lean` | Verified | `removeTwo`, `cochain`, `interiorProduct`, `lieDeriv`, `ceDifferential` |
| `ForMathlib/Algebra/Lie/Cohomology/LowDegree.lean` | Verified | Equivalences with `oneCochain`, `twoCochain`, `d₁₂`, `d₂₃` |
| `ForMathlib/Algebra/Lie/Cohomology/CartanMagic.lean` | Verified | Cartan magic formula, `d² = 0`, `ceCochainComplex`, `ceCohomology`, trivial `L`-action, `pullbackHom` |
| `ForMathlib/Algebra/Lie/Cohomology/Dixmier.lean` | Verified | Codim-1 splitting, short exact sequence of complexes, connecting map `L_X` |
| `ForMathlib/Algebra/Lie/Cohomology/Gysin.lean` | Verified | 1D central ideal splitting, short exact sequence of complexes, Gysin LES |
| `ForMathlib/Algebra/Lie/Cohomology/CupProduct.lean` | Verified | `cupProduct` via `domCoprod`, graded Leibniz rule, graded-commutativity, associativity |
| `ForMathlib/LinearAlgebra/Matrix/RankCert.lean` | Verified | `Matrix.rank_eq_of_cert` (zero-extra-axiom kernel rank certificate) |
| `DaniMainkar/Basic.lean` | Verified | `OrderedEdge`, `DaniMainkar R G`, `LieRing`/`LieAlgebra`, 2-step nilpotency, basis, `isoEquiv`, `lift` |
| `DaniMainkar/Grading.lean` | Verified | Weight grading `genWeight`, `subsetWeight`, `weightCochain`, preservation under `d` |
| `DaniMainkar/ExactSeqs.lean` | Verified | Vertex-deletion (Dixmier) and edge-deletion (Gysin) specializations |
| `DaniMainkar/Examples.lean` | Verified | `P_n`, `K_n`, `C_n`, `P_3`, `K_3`, `C_4` |
| `DaniMainkar/Essential.lean` | Verified | Essential cohomology `ℋ•(G)`, induced-subgraph decomposition (ABGGLP 2025), Euler char |
| `DaniMainkar/Literature.lean` (11 submodules) | Verified | `b_0/b_1/b_2`, Poincaré duality, symplectic criterion, rigidity, stars `S_n` (`[CharZero k₀]`), Tirao bound |
| `DaniMainkar/PathGraphs.lean` (12 submodules) | Verified | `arXiv:2611.17014v2`: computable `pathPQRT`/`θ`/`Ψ`, Thms. 3.10, 4.3, 5.4, 6.1, Prop. 5.6, Cor. 6.3 (any `[Field k]`) |
| `Compute/DiffMatrix.lean` | Verified | `ceDiffMatrix`, weight-blocked `dmDiffMatrix`, `cochainBasis`, `ceDiffMatrix_toLin_eq`, `finrank_cohomology_eq` |
| `Compute/RREF.lean` | Verified | Computable RREF (`ℚ` / `ZMod p`), certificates, Betti numbers, Poincaré poly, Dixmier `θ_X` |

## Completed Proof Order & Future Work

1. `DaniMainkar/Basic.lean` and `ForMathlib/LinearAlgebra/Matrix/RankCert.lean`. ✅
2. `ForMathlib/Algebra/Lie/Cohomology/Basic.lean` → `LowDegree.lean` → `CartanMagic.lean`. ✅
3. `ForMathlib/Algebra/Lie/Cohomology/Dixmier.lean`, `Gysin.lean`, and `CupProduct.lean`. ✅
4. `DaniMainkar/Grading.lean` → `ExactSeqs.lean` → `Essential.lean`. ✅
5. Classical literature: `DaniMainkar/Literature.lean` (11 submodules under `Literature/`). ✅
6. Path graphs: `DaniMainkar/PathGraphs.lean` (`arXiv:2611.17014v2`, 12 submodules under
   `PathGraphs/`). ✅
7. `Compute/DiffMatrix.lean` and `Compute/RREF.lean`. ✅
8. **Future:** `arXiv:2611.17014v2` Theorem 6.4 (saddle-point asymptotics via complex analysis)
   and new unpublished research results.

## Promotion Workflow (For Future Modules)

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
