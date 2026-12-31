/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Literature.Common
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
public import LieCohomology.DaniMainkar.Literature.TiraoBound

/-!
# Classical literature results for Dani–Mainkar Lie algebras

Hub module re-exporting all 11 classical Dani–Mainkar literature submodules:

* `LowDegree` (with `LowDegreeWt`): `bettiNumber_zero`, `bettiNumber_one`, `bettiNumber_bot`,
  `bettiNumber_two`.
* `PoincareDuality`: `bettiNumber_poincare_duality`.
* `Symplectic`: `hasSymplecticForm_iff`.
* `Rigidity` (with `RigidityDeriv`): `iso_iff_lieEquiv`.
* `StarGraphs` (with `BooleanLattice` and `StarBool`): `bettiNumber_starGraph`,
  `totalBetti_starGraph`, `essentialBetti_starGraph_diag`.
* `TiraoBound`: `totalBetti_ge_tirao`.
-/
