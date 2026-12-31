/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.CartanMagic
public import Mathlib.Algebra.Lie.Extension
public import Mathlib.Algebra.Lie.Quotient

/-!
# The Gysin exact sequence for a 1-dimensional central Lie ideal

For a 1-dimensional central ideal `I = R · z ⊆ LieAlgebra.center R L` acting trivially on `M`,
Cartan's magic formula gives `ι_z ∘ d = - d ∘ ι_z`, yielding a short exact sequence of cochain
complexes

`0 → C•(L ⧸ I, M) → C•(L, M) → C•(L ⧸ I, M)[-1] → 0`

whose connecting map `H^{p-1}(L ⧸ I, M) → H^{p+1}(L ⧸ I, M)` is (up to sign) cup product with the
extension 2-cocycle from `LieAlgebra.Extension.twoCocycleOf`.

## Main definitions

* `LieModule.Cohomology.CentralLineSplitting`: central generator and linear splitting data.
* `LieModule.Cohomology.interiorProduct_ceDifferential_of_central`: `ι_z ∘ d = - d ∘ ι_z`.
* `LieModule.Cohomology.gysinShortComplex`: the Gysin short complex.
* `LieModule.Cohomology.gysinShortExact`: exactness of the Gysin sequence.
-/

@[expose] public section

universe u v

namespace LieModule.Cohomology

section Gysin

variable {R : Type u} [CommRing R]
variable {L : Type v} [LieRing L] [LieAlgebra R L]
variable (M : Type v) [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- Data for a 1-dimensional central ideal `I = R · z ⊆ center R L` with a linear section `s`
of `I.mkQ : L →ₗ⁅R⁆ L ⧸ I`. -/
structure CentralLineSplitting (I : LieIdeal R L) where
  /-- Central generator of `I`. -/
  z : L
  /-- `z` lies in the center of `L`. -/
  z_mem_center : z ∈ LieAlgebra.center R L
  /-- Linear functional satisfying `ψ z = 1`. -/
  ψ : L →ₗ[R] R
  /-- Normalization `ψ z = 1`. -/
  ψ_z : ψ z = 1
  /-- Kernel of `ψ` complements `I`, giving the linear section `s : (L ⧸ I) →ₗ[R] L`. -/
  ideal_eq_span : I.toSubmodule = Submodule.span R {z}

/-- When `z` is central and acts trivially on `M`, `ι_z` anticommutes with `d`. -/
lemma interiorProduct_ceDifferential_of_central {n : ℕ} {z : L}
    (hz : z ∈ LieAlgebra.center R L) (hact : ∀ m : M, ⁅z, m⁆ = 0)
    (α : cochain R L M (n + 1)) :
    interiorProduct z (ceDifferential R L M (n + 1) α) =
      - ceDifferential R L M n (interiorProduct z α) := by
  -- Hint: use `interiorProduct_ceDifferential_succ` and show `lieDeriv z α = 0`.
  sorry

/-- For a 1-dimensional central ideal `I` with trivial action on `M`, the Gysin short exact
sequence is `0 → C•(L ⧸ I, M) → C•(L, M) → C•(L ⧸ I, M)[-1] → 0`, whose connecting map
`H^{p-1}(L ⧸ I, M) → H^{p+1}(L ⧸ I, M)` is (up to sign) cup product with the extension
2-cocycle `LieAlgebra.Extension.twoCocycleOf` determined by `s`. -/
def gysinShortComplex {I : LieIdeal R L} [LieModule.IsTrivial L M]
    [LieRingModule (L ⧸ I) M] [LieModule R (L ⧸ I) M]
    (s : CentralLineSplitting I) :
    CategoryTheory.ShortComplex (CochainComplex (ModuleCat.{v} R) ℕ) := by
  -- Hint: left map is `pullbackHom R M I.mkQ`. Right map in degree `n + 1` is `ι_z` followed by
  -- descending from `L` to `L ⧸ I` (well-defined because `ι_z (ι_z α) = 0`).
  sorry

/-- Exactness of the Gysin short exact sequence. -/
theorem gysinShortExact {I : LieIdeal R L} [LieModule.IsTrivial L M]
    [LieRingModule (L ⧸ I) M] [LieModule R (L ⧸ I) M]
    (s : CentralLineSplitting I) :
    (gysinShortComplex M s).ShortExact := by
  -- Hint: check injectivity of `π*`, surjectivity of `ι_z` (lift via `s.ψ ∧ -`), and exactness
  -- in the middle (a cochain killed by `ι_z` descends along `I.mkQ`).
  sorry

end Gysin

end LieModule.Cohomology
