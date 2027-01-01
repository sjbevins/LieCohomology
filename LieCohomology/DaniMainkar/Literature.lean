/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Literature.Common
public import LieCohomology.DaniMainkar.Literature.DisjointUnion
public import LieCohomology.DaniMainkar.Literature.LowDegreeWt
public import LieCohomology.DaniMainkar.Literature.LowDegree
public import LieCohomology.DaniMainkar.Literature.PoincareDuality
public import LieCohomology.DaniMainkar.Literature.Symplectic
public import LieCohomology.DaniMainkar.Literature.SymplecticHall
public import LieCohomology.DaniMainkar.Literature.RigidityDeriv
public import LieCohomology.DaniMainkar.Literature.Rigidity
public import LieCohomology.DaniMainkar.Literature.BooleanLattice
public import LieCohomology.DaniMainkar.Literature.StarBool
public import LieCohomology.DaniMainkar.Literature.StarGraphs
public import LieCohomology.DaniMainkar.Literature.StarEssential
public import LieCohomology.DaniMainkar.Literature.TiraoBound
public import LieCohomology.DaniMainkar.Literature.GraphSolvable
public import LieCohomology.DaniMainkar.Literature.GraphSolvableChain
public import LieCohomology.DaniMainkar.Literature.GraphSolvableCohomology
public import LieCohomology.DaniMainkar.Literature.DegreeThreeData
public import LieCohomology.DaniMainkar.Literature.DegreeThreeCertsSmall
public import LieCohomology.DaniMainkar.Literature.DegreeThreeCerts5P0
public import LieCohomology.DaniMainkar.Literature.DegreeThreeCerts5P1
public import LieCohomology.DaniMainkar.Literature.DegreeThreeTable
public import LieCohomology.DaniMainkar.Literature.DegreeThree
public import LieCohomology.DaniMainkar.Literature.AGGHKBase
public import LieCohomology.DaniMainkar.Literature.AGGHK
public import LieCohomology.DaniMainkar.Literature.AGGHKBounds
public import LieCohomology.DaniMainkar.Literature.ABGGLPExtras
public import LieCohomology.DaniMainkar.Literature.Contact
public import LieCohomology.DaniMainkar.Literature.MultidegreeGranular
public import LieCohomology.DaniMainkar.Literature.MultidegreeStar
public import LieCohomology.DaniMainkar.Literature.VicinalAdjoint
public import LieCohomology.DaniMainkar.Literature.QSATDictionary
public import LieCohomology.DaniMainkar.Literature.ClassicalFamilies

/-!
# Classical literature results for Dani–Mainkar Lie algebras

Hub module re-exporting all classical Dani–Mainkar literature submodules:

* `DisjointUnion`: `poincarePoly_sumGraph`, `bettiNumber_sumGraph`, `essentialBetti_sumGraph`.
* `LowDegree` (with `LowDegreeWt`): `bettiNumber_zero`, `bettiNumber_one`, `bettiNumber_bot`,
  `bettiNumber_two`.
* `PoincareDuality`: `bettiNumber_poincare_duality`.
* `Symplectic` (with `SymplecticHall`): `hasSymplecticForm_iff`,
  `hasSymplecticForm_iff_components`.
* `Rigidity` (with `RigidityDeriv`): `iso_iff_lieEquiv`.
* `StarGraphs` (with `BooleanLattice`, `StarBool`, `StarEssential`): `bettiNumber_starGraph`,
  `totalBetti_starGraph`, `essentialBetti_starGraph_diag`, `essentialBetti_starGraph`.
* `TiraoBound`: `totalBetti_ge_tirao`.
* `GraphSolvable`, `GraphSolvableChain`, `GraphSolvableCohomology`: Grantcharov–Grantcharov–Iliev
  solvable graph Lie algebras (`GGISolvable`), Prop. 10 ideal chain, ABGGLP Theorem `isothm`
  (`ceCohomologyGgiIsoSumGraph`), and Künneth dimension formula `finrank_ceCohomology_ggi`.
* `DegreeThree` (with `DegreeThreeData`, `DegreeThreeCertsSmall`, `DegreeThreeCerts5P0`,
  `DegreeThreeCerts5P1`, `DegreeThreeTable`): ABGGLP (2025) Theorem 5 / Table 1 vanishing
  `essentialBetti_three_eq_zero_of_six_le`, 23-graph formula `bettiNumber_three_eq_sum_23`, and
  exact complete-graph formula `bettiNumber_three_top` (correcting the `26 → 14` typo for `K₄`).
* `AGGHK`: basic cohomology, independence polynomials (`lieIndepPoly`, `lieIndepNum`),
  `basicBetti_lower_bound_twoStep`, and exact graph equivalence
  `basicBetti_daniMainkar_eq_card_indepSet` (AGGHK 2026b, `arXiv:2504.19836`).
* `ClassicalFamilies`: cycle graphs `C_n` (deletion isos, Gysin Fibonacci squeeze, `b_2`,
  symplectic) and complete graphs `K_n` (`b_0`–`b_3`, symplectic classification, independence poly).
* `Contact`: contact form classification `hasContactForm_daniMainkar_iff` (Pouseele–Tirao 2009).
* `ABGGLPExtras`: support-degree bounds (Rem. 21), complete solvability of `L(G, Σ)` (Prop. 10),
  and Stirling asymptotic for `starGraph` (ABGGLP 2025).
* `AGGHKBounds`: `wedgeProd`, `IsLieIndepTuple`, Prop. 20, Thm. 27, Cor. 28 (AGGHK 2026b,
  `arXiv:2504.19836v2`).
* `MultidegreeGranular`, `MultidegreeStar`: `ℕ^V`-multidegree decomposition, `IsGranular`, and
  `isGranular_starGraph` (Hanlon–Moon–Park 2026, `arXiv:2612.37901v1`).
* `VicinalAdjoint`: vicinal preorder / threshold graph characterization, invariant symmetric
  bilinear forms dimension, Cartan–Koszul vanishing iff triangle-free, and weight-`(-3)` vanishing
  of alternating adjoint 2-cocycles (Menet 2026, `arXiv:2612.26226v2` & `arXiv:2612.33761v1`).
* `QSATDictionary`: algebraic gadget-free dictionary for strictly 2-local constraint systems on
  `n` qudits (Aldi–Gharibian–Rudolph 2026, `arXiv:2612.20269v1`).
-/
