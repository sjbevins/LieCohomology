/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.CartanMagic

/-!
# The Dixmier exact sequence for a codimension-1 Lie ideal

Given a codimension-1 Lie ideal `I : LieIdeal R L` with a linear splitting
`L = I ⊕ R · X` (`φ X = 1`, `ker φ = I`), there is a short exact sequence of Chevalley–Eilenberg
cochain complexes

`0 → C•(I, M)[-1] → C•(L, M) → C•(I, M) → 0`

whose connecting homomorphism in cohomology `H^p(I, M) → H^p(I, M)` agrees with the Lie derivative
`L_X` induced by the complementary element `X`.

## Main definitions

* `LieModule.Cohomology.CodimOneSplitting`: linear splitting data `(X, φ)` for `I`.
* `LieModule.Cohomology.dixmierShortComplex`: the Dixmier short complex.
* `LieModule.Cohomology.dixmierShortExact`: exactness of the Dixmier sequence.
* `LieModule.Cohomology.dixmier_connecting_eq_lieDeriv`: identification of the connecting map.
-/

@[expose] public section

universe u v

namespace LieModule.Cohomology

section Dixmier

variable {R : Type u} [CommRing R]
variable {L : Type v} [LieRing L] [LieAlgebra R L]
variable (M : Type v) [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- A linear splitting of a codimension-1 Lie ideal `I : LieIdeal R L`:
`L = I ⊕ R · X` with `φ X = 1` and `ker φ = I`. -/
structure CodimOneSplitting (I : LieIdeal R L) where
  /-- Complementary element `X ∉ I`. -/
  X : L
  /-- Linear functional vanishing on `I` with `φ X = 1`. -/
  φ : L →ₗ[R] R
  /-- Normalization `φ X = 1`. -/
  φ_X : φ X = 1
  /-- Kernel condition `ker φ = I`. -/
  ker_φ : LinearMap.ker φ = I.toSubmodule

/-- The shifted complex `C^{\bullet - 1}(I, M)` (zero in degree `0`). -/
def shiftedIdealComplex (I : LieIdeal R L) : CochainComplex (ModuleCat.{v} R) ℕ :=
  CochainComplex.of
    (fun
      | 0 => ModuleCat.of R PUnit.{v + 1}
      | n + 1 => ModuleCat.of R (cochain R I M n))
    (fun
      | 0 => 0
      | n + 1 => ModuleCat.ofHom (-ceDifferential R I M n))
    (fun n ↦ by
      -- Hint: case split on `n`; for `n + 1`, use `ceDifferential_comp_ceDifferential`.
      sorry)

/-- The inclusion `φ ∧ - : C^{n-1}(I, M) → C^n(L, M)` in the Dixmier short exact sequence. -/
def dixmierIncl {I : LieIdeal R L} (s : CodimOneSplitting I) :
    shiftedIdealComplex M I ⟶ ceCochainComplex R L M := by
  -- Hint: in degree `0`, the zero map. In degree `n + 1`, send `β : C^n(I, M)` to the
  -- alternating map `v ↦ ∑ i, (-1)^i • φ (v i) • β (fun k ↦ projI (i.removeNth v k))`,
  -- where `projI x = ⟨x - φ x • s.X, ...⟩ : I`.
  sorry

/-- Restriction `res : C^n(L, M) → C^n(I, M)` in the Dixmier short exact sequence. -/
def dixmierRes (I : LieIdeal R L) :
    ceCochainComplex R L M ⟶ ceCochainComplex R I M :=
  pullbackHom R M I.incl

/-- The Dixmier short exact sequence of cochain complexes:
`0 → C•(I, M)[-1] → C•(L, M) → C•(I, M) → 0`. -/
def dixmierShortComplex {I : LieIdeal R L} (s : CodimOneSplitting I) :
    CategoryTheory.ShortComplex (CochainComplex (ModuleCat.{v} R) ℕ) :=
  CategoryTheory.ShortComplex.mk (dixmierIncl M s) (dixmierRes M I) (by
    -- Hint: evaluating a wedge with `φ` on elements of `I = ker φ` gives `0` termwise.
    sorry)

/-- Exactness of the Dixmier short exact sequence of cochain complexes. -/
theorem dixmierShortExact {I : LieIdeal R L} (s : CodimOneSplitting I) :
    (dixmierShortComplex M s).ShortExact := by
  -- Hint: prove degreewise exactness in `ModuleCat R`:
  -- * `dixmierIncl` is injective (apply `interiorProduct s.X` to recover `β`).
  -- * `dixmierRes` is surjective (extend `α : C^n(I, M)` by `projI`).
  -- * `ker (dixmierRes) = range (dixmierIncl)` (decompose `α = φ ∧ ι_X α + projI^* (res α)`).
  sorry

/-- Degree-shift isomorphism `H^{p+1}(C^{\bullet - 1}(I, M)) ≅ H^p(I, M)`. -/
noncomputable def shiftedHomologyIso (I : LieIdeal R L) (p : ℕ) :
    (shiftedIdealComplex M I).homology (p + 1) ≅ ceCohomology R I M p := by
  -- Hint: negating the differential leaves kernels and images unchanged, so compare the
  -- `ShortComplex`es at degree `p + 1` and `p` via `ShortComplex.homologyMapIso`.
  sorry

/-- Cochain endomorphism of `C•(I, M)` induced by the derivation `ad_{s.X}` on `I` and the
action of `s.X` on `M`. -/
def lieDerivIdealMap {I : LieIdeal R L} (s : CodimOneSplitting I) :
    ceCochainComplex R I M ⟶ ceCochainComplex R I M := by
  -- Hint: define `(L_{s.X} β)(v) = ⁅s.X, β v⁆ - ∑ i, β (update v i ⟨⁅s.X, v i⁆, I.lie_mem ...⟩)`,
  -- prove it commutes with `ceDifferential R I M`, and wrap with `CochainComplex.ofHom`.
  sorry

open CategoryTheory in
/-- The Dixmier connecting homomorphism `H^p(I, M) → H^p(I, M)` agrees with the Lie derivative
`L_{s.X}` induced by the complementary element `s.X`. -/
theorem dixmier_connecting_eq_lieDeriv {I : LieIdeal R L} (s : CodimOneSplitting I) (p : ℕ) :
    (dixmierShortExact M s).δ p (p + 1) rfl ≫ (shiftedHomologyIso M I p).hom =
      HomologicalComplex.homologyMap (lieDerivIdealMap M s) p := by
  -- Hint: lift a cocycle `β ∈ Z^p(I, M)` along `dixmierRes` via `projI^* β`, apply
  -- `ceDifferential R L M p`, and apply `interiorProduct s.X` (using Cartan magic!).
  sorry

end Dixmier

end LieModule.Cohomology
