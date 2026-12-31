# Codebase Map & Module Dependency Graph

`LieCohomology` contains **16 top-level Lean 4 modules** (**40 modules** total including
submodules under `DaniMainkar/Literature/` and `DaniMainkar/PathGraphs/`) organized into three
areas (`ForMathlib/`, `DaniMainkar/`, and `Compute/`). On branch `ai-formalization`, all 16/16
top-level modules are verified with zero `sorry` under `LieCohomology/`.

## Dependency DAG

```mermaid
flowchart TD
  subgraph FM["ForMathlib/ (Upstreamable to Mathlib)"]
    CB["Cohomology/Basic.lean"]
    CLD["Cohomology/LowDegree.lean"]
    CCM["Cohomology/CartanMagic.lean"]
    CDX["Cohomology/Dixmier.lean"]
    CGY["Cohomology/Gysin.lean"]
    CCP["Cohomology/CupProduct.lean"]
    MRC["Matrix/RankCert.lean"]
  end

  subgraph DM["DaniMainkar/ (Graph Lie Algebras & Literature)"]
    DMB["DaniMainkar/Basic.lean"]
    DME["DaniMainkar/Examples.lean"]
    DMG["DaniMainkar/Grading.lean"]
    DMX["DaniMainkar/ExactSeqs.lean"]
    DMES["DaniMainkar/Essential.lean"]
    DML["DaniMainkar/Literature.lean"]
    DMP["DaniMainkar/PathGraphs.lean"]
  end

  subgraph CP["Compute/ (Matrices & #eval)"]
    CDM["Compute/DiffMatrix.lean"]
    CRR["Compute/RREF.lean"]
  end

  CB --> CLD
  CB --> CCM
  CCM --> CDX
  CCM --> CGY
  CCM --> CCP
  DMB --> DME
  DMB --> DMG
  CB --> DMG
  DMB --> DMX
  CDX --> DMX
  CGY --> DMX
  DMG --> DMES
  CCM --> DMES
  DMES --> DML
  DMES --> DMP
  DMX --> DMP
  DME --> DMP
  DMG --> CDM
  CCM --> CDM
  MRC --> CDM
```

## Directory-by-Directory Symbol Guide

### `ForMathlib/Algebra/Lie/Cohomology/`

| Module | Key Declarations | Mathematical Role |
|---|---|---|
| `Basic.lean` | `removeTwo`, `cochain`, `interiorProduct`, `lieDeriv`, `ceDifferential`, `*_apply_of_isTrivial` | Arbitrary-degree alternating cochains `L [⋀^Fin n]→ₗ[R] M`, contraction \(\iota_x\), Lie derivative \(\mathcal{L}_x\), coboundary \(d_n\) |
| `LowDegree.lean` | `cochainZeroEquiv`, `cochainOneEquiv`, `cochainTwoEquiv`, `cochainTwoEquiv_ceDifferential_one`, `ceDifferential_two_eq_d₂₃` | Exact term-for-term compatibility with `Mathlib.Algebra.Lie.Cochain` (`d₁₂`, `d₂₃`) |
| `CartanMagic.lean` | `interiorProduct_ceDifferential_{zero,succ}`, `lieDeriv_comm_interiorProduct`, `lieDeriv_lie`, `lieDeriv_ceDifferential`, `ceDifferential_comp_ceDifferential`, `ceCochainComplex`, `ceCohomology`, `lieDerivCochainMap`, `lieDeriv_homology_eq_zero`, `pullbackHom` | Cartan magic formula, \(d^2 = 0\) by induction (no quadruple sums), `ModuleCat` complex, trivial action on `H*`, functoriality |
| `Dixmier.lean` | `CodimOneSplitting`, `shiftedIdealComplex`, `dixmierIncl`, `dixmierRes`, `dixmierShortComplex`, `dixmierShortExact`, `shiftedHomologyIso`, `lieDerivIdealMap`, `dixmier_connecting_eq_lieDeriv` | Codimension-1 ideal short/long exact sequence with connecting map \(\delta = \mathcal{L}_X\) |
| `Gysin.lean` | `CentralLineSplitting`, `interiorProduct_ceDifferential_of_central`, `gysinShortComplex`, `gysinShortExact` | 1-dimensional central ideal short/long exact sequence linking to `LieAlgebra.Extension.twoCocycleOf` |
| `CupProduct.lean` | `cupProduct`, `scalarCup`, `IsEquivariantPairing`, `interiorProduct_cupProduct`, `lieDeriv_cupProduct`, `ceDifferential_cupProduct`, `scalarCup_comm`, `scalarCup_assoc` | Factorial-free cup product over any `CommRing R` via `AlternatingMap.domCoprod` |

### `ForMathlib/LinearAlgebra/Matrix/`

| Module | Key Declarations | Mathematical Role |
|---|---|---|
| `RankCert.lean` | `Matrix.rank_eq_of_cert` | Zero-extra-axiom rank proof from `D = L * R` and `U * D * V = 1` |

### `DaniMainkar/`

| Module | Key Declarations | Mathematical Role |
|---|---|---|
| `Basic.lean` | `OrderedEdge`, `DaniMainkar`, `bracket_bracket_eq_zero`, `lowerCentralSeries_two_eq_bot`, `isNilpotent`, `vertSubmodule`, `edgeSubmodule`, `edgeSubmodule_le_center`, `vertGen`, `edgeGen`, `bracket_vertGen`, `basis`, `isoEquiv`, `lift` | Dani–Mainkar 2-step nilpotent Lie algebra \(\mathcal{L}(G)\), basis, functoriality, universal property |
| `Grading.lean` | `genWeight`, `subsetWeight`, `weightCochain`, `ceDifferential_mem_weightCochain`, `iSup_weightCochain_eq_top` | Weight grading (vertices wt 1, edges wt 2) preserved by \(d\) |
| `ExactSeqs.lean` | `vertexDeletedIdeal`, `vertexDeletedSplitting`, `edgeCentralIdeal`, `edgeCentralSplitting`, `quotEdgeEquiv` | Dixmier vertex deletion and Gysin edge deletion |
| `Examples.lean` | `pathGraphAlg`, `completeGraphAlg`, `cycleGraphAlg`, `pathThree`, `completeThree`, `cycleFour` | Standard graph-family aliases and small concrete examples |
| `Essential.lean` | `genSupport`, `supportCochain`, `supportDifferential`, `supportCochainComplex`, `essentialCohomology`, `bettiNumber`, `essentialBetti`, `poincarePoly`, `essentialPoincarePoly`, `supportCohomologyIsoEssential`, `bettiNumber_eq_sum_essential`, `poincarePoly_eq_sum_essential`, `sumGraph`, `essentialPoincarePoly_sum`, `bettiNumber_mono_of_induce`, `poincarePoly_eval_neg_one`, `essentialPoincarePoly_eval_neg_one` | Essential cohomology \(\mathcal{H}^\bullet(G)\), induced-subgraph decomposition (ABGGLP 2025), disjoint-union multiplicativity, Euler characteristic |
| `Literature.lean` | Re-exports `starGraph`, `HasSystemOfDistinctReps`, `HasSymplecticForm`, `bettiNumber_zero`, `bettiNumber_one`, `bettiNumber_two`, `bettiNumber_poincare_duality`, `hasSymplecticForm_iff`, `iso_iff_lieEquiv`, `bettiNumber_bot`, `bettiNumber_starGraph`, `totalBetti_starGraph`, `essentialBetti_starGraph_diag`, `totalBetti_ge_tirao` | Hub for 11 submodules (`Common`, `LowDegreeWt`, `LowDegree`, `PoincareDuality`, `Symplectic`, `RigidityDeriv`, `Rigidity`, `BooleanLattice`, `StarBool`, `StarGraphs`, `TiraoBound`). `iso_iff_lieEquiv` and `totalBetti_ge_tirao` hold over any `[Field k]`; the 3 star-graph theorems require `[CharZero k₀]` |
| `PathGraphs.lean` | Re-exports `pathPQRT`, `pathEssBettiRec`, `pathEssPolyRec`, `pathPolyRec`, `thetaPoly`, `psiPoly`, `pathEssBetti_eq_rec`, `pathEssBetti_rec_scalar`, `pathEssPoincarePoly_rec`, `pathEssPoincarePoly_explicit`, `pathPoincarePoly_convolution`, `pathPoincarePoly_rec`, `pathPoincarePoly_explicit`, `pathBetti_unimodal`, `pathTotalBetti_eq_fib`, `totalBetti_ge_diam_fib` | Hub for 12 submodules (`Defs`, `Exterior`, `Diff`, `TopSplit`, `Bridge`, `Operators`, `EssDixmier`, `OperatorRelations`, `OpDInjective`, `EssRecursion`, `EssPoly`, `TotalPoly`) proving `arXiv:2611.17014v2` Sections 3–6 over any `[Field k]` |

### `Compute/`

| Module | Key Declarations | Mathematical Role |
|---|---|---|
| `DiffMatrix.lean` | `orderedEdgeLinearOrder`, `lexSumFintype`, `CochainIdx`, `ceDiffMatrix`, `subsetWeightLex`, `dmDiffMatrix`, `cochainBasis`, `ceDiffMatrix_toLin_eq`, `finrank_cohomology_eq` | Sparse differential matrices (`{-1, 0, 1}` for Dani–Mainkar) and exact `finrank` bridge |
| `RREF.lean` | `RREFResult`, `rref`, `computeRankCert`, `bettiNumbers`, `poincarePoly`, `dixmierThetaMatrix` | Computable Gauss–Jordan RREF over `ℚ` / `ZMod p`, rank certificate emission, Poincaré polynomial, and Dixmier \(\theta_X\) matrix |
