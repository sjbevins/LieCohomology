/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Experimental.ForMathlib.Algebra.Lie.Cohomology.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Cartan magic formula and the Chevalley–Eilenberg cochain complex

Using Cartan's magic formula `ι_x ∘ d + d ∘ ι_x = L_x`, we deduce `L_x ∘ d = d ∘ L_x` and
`d ∘ d = 0` by a short simultaneous induction on degree, avoiding quadruple sums. Packaging the
resulting complex as a `CochainComplex (ModuleCat R) ℕ` defines `ceCohomology` and unlocks
Mathlib's long exact sequence machinery in `Mathlib.Algebra.Homology.HomologySequence`.

## Main definitions

* `LieModule.Cohomology.interiorProduct_ceDifferential_zero`,
  `LieModule.Cohomology.interiorProduct_ceDifferential_succ`: Cartan's magic formula.
* `LieModule.Cohomology.ceDifferential_comp_ceDifferential`: `d_{n+1} ∘ d_n = 0`.
* `LieModule.Cohomology.ceCochainComplex`: the Chevalley–Eilenberg cochain complex.
* `LieModule.Cohomology.ceCohomology`: `H^n(L, M)` as a `ModuleCat R`.
* `LieModule.Cohomology.pullbackHom`: contravariant functoriality along Lie algebra homs.
-/

@[expose] public section

universe u v

namespace LieModule.Cohomology

section CartanMagic

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
variable (M : Type v) [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- Degree-`0` Cartan magic formula: `ι_x (d_0 α) = L_x α`. -/
theorem interiorProduct_ceDifferential_zero (x : L) (α : cochain R L M 0) :
    interiorProduct x (ceDifferential R L M 0 α) = lieDeriv x α := by
  -- Hint: `ext v; simp [Fin.eq_empty_of_isEmpty]`
  sorry

/-- Cartan magic formula in positive degree: `ι_x (d_{n+1} α) + d_n (ι_x α) = L_x α`. -/
theorem interiorProduct_ceDifferential_succ (n : ℕ) (x : L) (α : cochain R L M (n + 1)) :
    interiorProduct x (ceDifferential R L M (n + 1) α) +
      ceDifferential R L M n (interiorProduct x α) = lieDeriv x α := by
  -- Hint: evaluate at `v : Fin (n + 1) → L`. In `d_{n+1} α (vecCons x v)`, split the first sum
  -- into `i = 0` (gives `⁅x, α v⁆`) and `i = k.succ`, and split the pair sum into `(0, k.succ)`
  -- (gives `-α (update v k ⁅x, v k⁆)` via sign `(-1)^k`) and `(j.succ, k.succ)` (cancels
  -- the pair sum in `d_n (ι_x α)`).
  sorry

/-- Commutator between Lie derivative and interior product:
`L_x (ι_y α) - ι_y (L_x α) = ι_{[x, y]} α`. -/
theorem lieDeriv_comm_interiorProduct (n : ℕ) (x y : L) (α : cochain R L M (n + 1)) :
    lieDeriv x (interiorProduct y α) - interiorProduct y (lieDeriv x α) =
      interiorProduct ⁅x, y⁆ α := by
  -- Hint: `ext v`, split the `Fin (n + 1)` sum in `lieDeriv x α (vecCons y v)` into `0` and
  -- `i.succ` via `Fin.sum_univ_succ`; everything cancels except `α (vecCons ⁅x, y⁆ v)`.
  sorry

/-- Lie derivatives form a representation of `L` on cochains:
`L_{⁅x, y⁆} α = L_x (L_y α) - L_y (L_x α)`. -/
theorem lieDeriv_lie (n : ℕ) (x y : L) (α : cochain R L M n) :
    lieDeriv ⁅x, y⁆ α = lieDeriv x (lieDeriv y α) - lieDeriv y (lieDeriv x α) := by
  -- Hint: induct on `n`. For `n = 0`, apply `lie_lie` (Jacobi identity on `M`).
  -- For `n + 1`, show two `(n+1)`-cochains are equal by applying `interiorProduct z` for all `z`
  -- and using `lieDeriv_comm_interiorProduct` together with the induction hypothesis!
  sorry

/-- Lie derivatives commute with the Chevalley–Eilenberg differential. -/
theorem lieDeriv_ceDifferential (n : ℕ) (x : L) (α : cochain R L M n) :
    lieDeriv x (ceDifferential R L M n α) = ceDifferential R L M n (lieDeriv x α) := by
  -- Hint: induct on `n`. For `n = 0`, evaluate at `v : Fin 1 → L` and apply `lie_lie`.
  -- For `n + 1`, apply `interiorProduct y` to both sides and simplify using Cartan magic,
  -- `lieDeriv_comm_interiorProduct`, `lieDeriv_lie`, and the induction hypothesis.
  sorry

/-- The Chevalley–Eilenberg differential squares to zero: `d_{n+1} ∘ d_n = 0`. -/
theorem ceDifferential_comp_ceDifferential (n : ℕ) :
    ceDifferential R L M (n + 1) ∘ₗ ceDifferential R L M n = 0 := by
  -- Hint: apply `interiorProduct x` to `d_{n+1} (d_n α)`, rewrite via Cartan magic, and apply
  -- `lieDeriv_ceDifferential` (for `n = 0`, use `interiorProduct_ceDifferential_zero`).
  sorry

/-- The Chevalley–Eilenberg cochain complex in `ModuleCat R`. -/
def ceCochainComplex : CochainComplex (ModuleCat.{v} R) ℕ :=
  CochainComplex.of
    (fun n ↦ ModuleCat.of R (cochain R L M n))
    (fun n ↦ ModuleCat.ofHom (ceDifferential R L M n))
    (fun n ↦ by
      -- Hint: `ext α; exact LinearMap.congr_fun (ceDifferential_comp_ceDifferential R L M n) α`
      sorry)

/-- The `n`-th Chevalley–Eilenberg cohomology module `H^n(L, M)`. -/
noncomputable def ceCohomology (n : ℕ) : ModuleCat.{v} R :=
  (ceCochainComplex R L M).homology n

/-- The `lieDeriv x` endomorphism of the Chevalley–Eilenberg cochain complex. -/
def lieDerivCochainMap (x : L) : ceCochainComplex R L M ⟶ ceCochainComplex R L M :=
  CochainComplex.ofHom
    (fun n ↦ ModuleCat.ofHom (lieDeriv (R := R) (L := L) (M := M) (n := n) x))
    (fun n ↦ by
      ext α
      simp [ceCochainComplex]
      exact lieDeriv_ceDifferential R L M n x α)

/-- The induced Lie derivative action of `L` on `H^n(L, M)` is trivial. -/
theorem lieDeriv_homology_eq_zero (n : ℕ) (x : L) :
    HomologicalComplex.homologyMap (lieDerivCochainMap R L M x) n = 0 := by
  -- Hint: Cartan magic (`ι_x ∘ d + d ∘ ι_x = L_x`) exhibits `interiorProduct x` as a chain
  -- homotopy from `lieDerivCochainMap R L M x` to `0`.
  sorry

/-- Contravariant functoriality: a Lie algebra homomorphism `f : L₁ →ₗ⁅R⁆ L₂` induces a
pullback cochain map `C•(L₂, M) → C•(L₁, M)`. -/
def pullbackHom {L₁ L₂ : Type v} [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L₂] [LieAlgebra R L₂] [LieRingModule L₂ M] [LieModule R L₂ M]
    (f : L₁ →ₗ⁅R⁆ L₂) :
    letI : LieRingModule L₁ M := LieRingModule.compLieHom M f
    haveI : LieModule R L₁ M := LieModule.compLieHom M f
    ceCochainComplex R L₂ M ⟶ ceCochainComplex R L₁ M := by
  -- Hint: in degree `n`, use `AlternatingMap.compLinearMap f.toLinearMap` and
  -- `CochainComplex.ofHom`.
  sorry

end CartanMagic

end LieModule.Cohomology
