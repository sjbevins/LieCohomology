/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Experimental.ForMathlib.Algebra.Lie.Cohomology.Basic
public import Mathlib.Algebra.Lie.Cochain

/-!
# Low-degree comparison with `Mathlib.Algebra.Lie.Cochain`

Relates the general Chevalley–Eilenberg cochains `cochain R L M n` and differential
`ceDifferential` in degrees `0`, `1`, and `2` to Mathlib's `oneCochain`, `twoCochain`, `d₁₂`,
and `d₂₃`.

## Main definitions

* `LieModule.Cohomology.cochainZeroEquiv`: `cochain R L M 0 ≃ₗ[R] M`.
* `LieModule.Cohomology.cochainOneEquiv`: `cochain R L M 1 ≃ₗ[R] oneCochain R L M`.
* `LieModule.Cohomology.cochainTwoEquiv`: `cochain R L M 2 ≃ₗ[R] twoCochain R L M`.
* `LieModule.Cohomology.cochainTwoEquiv_ceDifferential_one`: `ceDifferential 1` matches `d₁₂`.
* `LieModule.Cohomology.ceDifferential_two_eq_d₂₃`: `ceDifferential 2` matches `d₂₃`.
-/

@[expose] public section

universe u v w

namespace LieModule.Cohomology

section LowDegree

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
variable (M : Type w) [AddCommGroup M] [Module R M]

/-- Equivalence between degree-`0` cochains and `M`. -/
def cochainZeroEquiv : cochain R L M 0 ≃ₗ[R] M := by
  -- Hint: `toFun α := α Fin.elim0`, `invFun m` is the constant alternating map.
  sorry

/-- Equivalence between degree-`1` cochains and `LieModule.Cohomology.oneCochain`. -/
def cochainOneEquiv : cochain R L M 1 ≃ₗ[R] oneCochain R L M := by
  -- Hint: `toFun α := fun x ↦ α ![x]`, `invFun f := fun v ↦ f (v 0)`.
  sorry

/-- Equivalence between degree-`2` cochains and `LieModule.Cohomology.twoCochain`. -/
def cochainTwoEquiv : cochain R L M 2 ≃ₗ[R] twoCochain R L M := by
  -- Hint: `toFun α := ⟨fun x y ↦ α ![x, y], ...⟩` using `α.map_eq_zero_of_eq` on `Fin.zero_ne_one`.
  sorry

variable [LieRingModule L M] [LieModule R L M]

/-- `ceDifferential 1` agrees with `LieModule.Cohomology.d₁₂` under `cochainOneEquiv` and
`cochainTwoEquiv`. -/
theorem cochainTwoEquiv_ceDifferential_one (f : oneCochain R L M) :
    cochainTwoEquiv R L M (ceDifferential R L M 1 ((cochainOneEquiv R L M).symm f)) =
      d₁₂ R L M f := by
  -- Hint: `ext x y`, unfold `ceDifferential_succ_apply`, evaluate the sums over `Fin 2` and the
  -- single pair `(0, 1)`, and compare with `d₁₂_apply_apply`.
  sorry

/-- `ceDifferential 2` agrees with `LieModule.Cohomology.d₂₃` under `cochainTwoEquiv`. -/
theorem ceDifferential_two_eq_d₂₃ (a : twoCochain R L M) (x y z : L) :
    ceDifferential R L M 2 ((cochainTwoEquiv R L M).symm a) ![x, y, z] =
      d₂₃ R L M a x y z := by
  -- Hint: unfold `ceDifferential_succ_apply`, expand the sums over `Fin 3` and the three pairs
  -- `(0, 1), (0, 2), (1, 2)`, and compare with `d₂₃_apply`.
  sorry

end LowDegree

end LieModule.Cohomology
