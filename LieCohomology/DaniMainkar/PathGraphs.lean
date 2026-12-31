/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.PathGraphs.Defs
public import LieCohomology.DaniMainkar.PathGraphs.Exterior
public import LieCohomology.DaniMainkar.PathGraphs.Diff
public import LieCohomology.DaniMainkar.PathGraphs.TopSplit
public import LieCohomology.DaniMainkar.PathGraphs.Bridge
public import LieCohomology.DaniMainkar.PathGraphs.Operators
public import LieCohomology.DaniMainkar.PathGraphs.EssDixmier
public import LieCohomology.DaniMainkar.PathGraphs.OperatorRelations
public import LieCohomology.DaniMainkar.PathGraphs.OpDInjective
public import LieCohomology.DaniMainkar.PathGraphs.EssRecursion
public import LieCohomology.DaniMainkar.PathGraphs.EssPoly
public import LieCohomology.DaniMainkar.PathGraphs.TotalPoly
public import LieCohomology.DaniMainkar.PathGraphs.Arocha
public import LieCohomology.DaniMainkar.PathGraphs.Asymptotics
public import LieCohomology.DaniMainkar.PathGraphs.SaddlePoint

/-!
# Poincaré polynomials of Dani–Mainkar nilmanifolds for path graphs

Formalizes Sections 3–6 of `arXiv:2611.17014v2` (Samuel Bevins, *Poincaré polynomials of
Dani–Mainkar nilmanifolds associated to path graphs*) over an arbitrary field `k` (no
`CharZero` hypothesis required).

## Submodule layout

* `Defs`: computable `pathPQRT`, `pathEssBettiRec`, `pathEssPolyRec`, `pathPolyRec`, `thetaPoly`,
  and `psiPoly`, together with basic polynomial recurrences.
* `Exterior`: exterior-algebra model for the Chevalley–Eilenberg complex of `N(P_n)`.
* `Diff`: explicit differential formulas and grading compatibility on the exterior model.
* `TopSplit`: splitting of top-degree generators in the path-graph complex.
* `Bridge`: identification `essentialBetti_pathGraph_eq_finrank_HEss` with the explicit complex.
* `Operators`: structural operators `A`, `B₁`, `B₂`, `C`, `D` on path-graph cochains.
* `EssDixmier`: essential Dixmier exact sequence and dimension identity `ess_dixmier_finrank`.
* `OperatorRelations`: commutation and exactness relations among `A`, `B₁`, `B₂`, `C`, `D`.
* `OpDInjective`: injectivity of the operator `D` on the essential subspace.
* `EssRecursion`: proof of Theorem 3.10 (`pathEssBetti_eq_rec`).
* `EssPoly`: proofs of Lemma 4.1 (`pathEssBetti_rec_scalar`), Lemma 4.2
  (`pathEssPoincarePoly_rec`), and Theorem 4.3 (`pathEssPoincarePoly_explicit`).
* `TotalPoly`: proofs of Lemma 5.2 (`pathPoincarePoly_convolution`), Lemma 5.3
  (`pathPoincarePoly_rec`), Theorem 5.4 (`pathPoincarePoly_explicit`), Proposition 5.6
  (`pathBetti_unimodal`), Theorem 6.1 (`pathTotalBetti_eq_fib`), and Corollary 6.3
  (`totalBetti_ge_diam_fib`).
* `Arocha`: independent-set counts and Arocha's composition formula (Proposition 5.1).
* `Asymptotics`: Corollary 4.4 (vanishing order), Theorems 4.3 & 5.4 generating functions,
  Theorem 5.5 (Binet formula), Theorem 6.1 asymptotic, and Remark 6.2 (Tirao gap).
* `SaddlePoint`: Theorem 6.4 (`pathBetti_fourier_integral`, `pathBetti_saddlePoint_scaled`,
  `pathBetti_saddlePoint_asymptotic`) via rotated real Fourier–Laplace dominated convergence.
-/
