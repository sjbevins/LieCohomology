# Codebase Map & Module DAG

> Exported from [`monograph/guide/codebase-map.md`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/monograph/guide/codebase-map.md)  
> Online: [https://sjbevins.github.io/LieCohomology/guide/codebase-map/](https://sjbevins.github.io/LieCohomology/guide/codebase-map/)  
> Lean `v4.38.0-rc2` · Mathlib `7faef73f` · 109 modules · 2,908 declarations · 0 `sorry`

`LieCohomology` contains **16 top-level Lean 4 modules** (**109 modules** total, **65,669 LOC**) organized into three areas: `ForMathlib/`, `DaniMainkar/`, and `Compute/`. On branch `ai-formalization`, all **16/16 top-level modules** are verified with zero `sorry`.

## Interactive Dependency Explorer

> *Interactive component `ModuleGraph` — explore live at [https://sjbevins.github.io/LieCohomology/guide/codebase-map/](https://sjbevins.github.io/LieCohomology/guide/codebase-map/).*

## Directory-by-Directory Symbol Guide

### `ForMathlib/Algebra/Lie/Cohomology/`

| Module | Key Declarations | Mathematical Role |
|---|---|---|
| `Basic.lean` | `removeTwo`, `cochain`, `interiorProduct`, `lieDeriv`, `ceDifferential` | Arbitrary-degree alternating cochains `L [⋀^Fin n]→ₗ[R] M`, contraction $\iota_x$, Lie derivative $\mathcal{L}_x$, coboundary $d_n$ |
| `LowDegree.lean` | `cochainZeroEquiv`, `cochainOneEquiv`, `cochainTwoEquiv`, `cochainTwoEquiv_ceDifferential_one`, `ceDifferential_two_eq_d₂₃` | Exact term-for-term compatibility with `Mathlib.Algebra.Lie.Cochain` (`d₁₂`, `d₂₃`) |
| `CartanMagic.lean` | `interiorProduct_ceDifferential_{zero,succ}`, `lieDeriv_comm_interiorProduct`, `lieDeriv_lie`, `lieDeriv_ceDifferential`, `ceDifferential_comp_ceDifferential`, `ceCochainComplex`, `ceCohomology`, `pullbackHom` | Cartan magic formula, $d^2 = 0$ by induction (no quadruple sums), `ModuleCat` complex, trivial action on $H^\bullet$, functoriality |
| `Dixmier.lean` | `CodimOneSplitting`, `shiftedIdealComplex`, `dixmierIncl`, `dixmierRes`, `dixmierShortExact`, `dixmier_connecting_eq_lieDeriv` | Codimension-1 ideal short/long exact sequence with connecting map $\delta = \mathcal{L}_X$ |
| `Gysin.lean` | `CentralLineSplitting`, `interiorProduct_ceDifferential_of_central`, `gysinShortComplex`, `gysinShortExact` | 1-dimensional central ideal short exact sequence linking to `LieAlgebra.Extension.twoCocycleOf` |
| `CupProduct.lean` | `cupProduct`, `scalarCup`, `interiorProduct_cupProduct`, `lieDeriv_cupProduct`, `ceDifferential_cupProduct`, `scalarCup_comm`, `scalarCup_assoc` | Factorial-free cup product over any `CommRing R` via `AlternatingMap.domCoprod` |

### `ForMathlib/LinearAlgebra/Matrix/`

| Module | Key Declarations | Mathematical Role |
|---|---|---|
| `RankCert.lean` | `Matrix.rank_eq_of_cert` | Zero-extra-axiom rank proof from `D = L * R` and `U * D * V = 1` |

### `DaniMainkar/`

| Module | Key Declarations | Mathematical Role |
|---|---|---|
| `Basic.lean` | `OrderedEdge`, `DaniMainkar`, `lowerCentralSeries_two_eq_bot`, `basis`, `isoEquiv`, `lift` | 2-step nilpotent Lie algebra $\mathcal{L}(G)$, basis, functoriality, universal property |
| `Grading.lean` | `genWeight`, `subsetWeight`, `weightCochain`, `ceDifferential_mem_weightCochain` | Weight grading (vertices wt 1, edges wt 2) preserved by $d$ |
| `ExactSeqs.lean` | `vertexDeletedIdeal`, `vertexDeletedSplitting`, `edgeCentralIdeal`, `edgeCentralSplitting`, `quotEdgeEquiv` | Dixmier vertex deletion and Gysin edge deletion |
| `Examples.lean` | `pathGraphAlg`, `completeGraphAlg`, `cycleGraphAlg`, `pathThree`, `completeThree`, `cycleFour` | Standard graph-family aliases and small concrete examples |
| `Essential.lean` | `supportCochain`, `essentialCohomology`, `bettiNumber_eq_sum_essential`, `poincarePoly_eq_sum_essential`, `essentialPoincarePoly_sum`, `bettiNumber_mono_of_induce` | Essential cohomology $\mathcal{H}^\bullet(G)$, ABGGLP (2025) decomposition, Euler characteristic |
| `Literature.lean` | Hub re-exporting 33 submodules (`Common`, `LowDegree`, `PoincareDuality`, `Symplectic`, `SymplecticHall`, `Rigidity`, `StarGraphs`, `TiraoBound`, `AGGHK`, `AGGHKBounds`, `DegreeThree`, `GraphSolvable`, `Contact`, `ABGGLPExtras`, `MultidegreeGranular`, `MultidegreeStar`, `VicinalAdjoint`, `QSATDictionary`, …) | Low degrees, duality, symplectic/contact, rigidity, stars `S_n`, Tirao bound, AGGHK bounds, HMP granularity, Menet forms/cocycles, QSAT dictionary |
| `Hypergraph.lean` | Hub re-exporting 19 submodules (incl. `DisjointUnionSign`, `DisjointUnion`) | Aldi–Bevins (2024) 2-step nilpotent $L_\infty$-algebras, rigidity, SDR symplectic, vertex-deletion LES, low degrees, Erratum #3, and disjoint-union Künneth |
| `PathGraphs.lean` | Hub re-exporting 15 submodules (`Defs`, `Exterior`, `Diff`, `TopSplit`, `Bridge`, `Operators`, `EssDixmier`, `OperatorRelations`, `OpDInjective`, `EssRecursion`, `EssPoly`, `TotalPoly`, `Arocha`, `Asymptotics`, `SaddlePoint`) | Complete `arXiv:2611.17014v2` Sections 3–6, Arocha independent sets, asymptotics, and Theorem 6.4 saddle-point limit over any `[Field k]` |

### `Compute/`

| Module | Key Declarations | Mathematical Role |
|---|---|---|
| `DiffMatrix.lean` | `ceDiffMatrix`, `dmDiffMatrix`, `cochainBasis`, `ceDiffMatrix_toLin_eq`, `finrank_cohomology_eq` | Sparse differential matrices (`{-1, 0, 1}` for Dani–Mainkar) and exact `finrank` bridge |
| `RREF.lean` | `rref`, `computeRankCert`, `bettiNumbers`, `poincarePoly`, `dixmierThetaMatrix` | Computable Gauss–Jordan RREF over $\mathbb{Q}$ / `ZMod p`, rank certificates, Poincaré polynomial, and Dixmier $\theta_X$ |
