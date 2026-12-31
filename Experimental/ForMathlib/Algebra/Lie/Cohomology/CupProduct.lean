/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.CartanMagic
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Cup product on Chevalley–Eilenberg cochains

We construct the Chevalley–Eilenberg cup product using `AlternatingMap.domCoprod` composed with
`finSumFinEquiv`, which avoids dividing by `p! * q!` and therefore works over any commutative ring
`R`.

## Main definitions

* `LieModule.Cohomology.cupProduct`: bilinear pairing cup product on cochains.
* `LieModule.Cohomology.scalarCup`: scalar-coefficient specialization.
* `LieModule.Cohomology.IsEquivariantPairing`: `L`-equivariance condition on a pairing.
* `LieModule.Cohomology.ceDifferential_cupProduct`: graded Leibniz rule.
* `LieModule.Cohomology.scalarCup_comm`, `LieModule.Cohomology.scalarCup_assoc`.
-/

@[expose] public section

universe u v w₁ w₂ w₃

namespace LieModule.Cohomology

section CupProduct

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]

/-- The cup product on Chevalley–Eilenberg cochains with coefficients in an `L`-equivariant
bilinear pairing `μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃`, built from `AlternatingMap.domCoprod` and
`finSumFinEquiv` (no division by factorials; valid over any `CommRing R`). -/
def cupProduct {M₁ : Type w₁} {M₂ : Type w₂} {M₃ : Type w₃}
    [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃]
    (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)
    (p q : ℕ) :
    cochain R L M₁ p →ₗ[R] cochain R L M₂ q →ₗ[R] cochain R L M₃ (p + q) where
  toFun α :=
    { toFun := fun β ↦
        (TensorProduct.lift μ).compAlternatingMap
          ((α.domCoprod β).domDomCongr finSumFinEquiv)
      map_add' := by
        -- Hint: linearity of `domCoprod`, `domDomCongr`, and `compAlternatingMap` in `β`.
        sorry
      map_smul' := by sorry }
  map_add' := by sorry
  map_smul' := by sorry

/-- The cup product for trivial scalar coefficients `R`. -/
def scalarCup (p q : ℕ) :
    cochain R L R p →ₗ[R] cochain R L R q →ₗ[R] cochain R L R (p + q) :=
  cupProduct R L (LinearMap.mul R R) p q

variable {R L}
variable {M₁ : Type w₁} {M₂ : Type w₂} {M₃ : Type w₃}
  [AddCommGroup M₁] [Module R M₁] [LieRingModule L M₁] [LieModule R L M₁]
  [AddCommGroup M₂] [Module R M₂] [LieRingModule L M₂] [LieModule R L M₂]
  [AddCommGroup M₃] [Module R M₃] [LieRingModule L M₃] [LieModule R L M₃]

/-- `L`-equivariance condition on a bilinear pairing `μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃`. -/
def IsEquivariantPairing (L : Type v) [LieRing L] [LieAlgebra R L]
    [LieRingModule L M₁] [LieRingModule L M₂] [LieRingModule L M₃]
    (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) : Prop :=
  ∀ (x : L) (m₁ : M₁) (m₂ : M₂), ⁅x, μ m₁ m₂⁆ = μ ⁅x, m₁⁆ m₂ + μ m₁ ⁅x, m₂⁆

/-- Graded derivation rule for interior product:
`ι_x (α ⌣ β) = (ι_x α) ⌣ β + (-1)^p • (α ⌣ ι_x β)`. -/
theorem interiorProduct_cupProduct (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)
    (p q : ℕ) (x : L) (α : cochain R L M₁ (p + 1)) (β : cochain R L M₂ (q + 1)) :
    interiorProduct x (cupProduct R L μ (p + 1) (q + 1) α β) =
      (cupProduct R L μ p (q + 1) (interiorProduct x α) β).domDomCongr
        (finCongr (by rw [Nat.add_eq]; omega)) +
      (-1 : ℤ) ^ (p + 1) •
        (cupProduct R L μ (p + 1) q α (interiorProduct x β)).domDomCongr
          (finCongr (by rw [Nat.add_eq])) := by
  -- Hint: split the `(p + 1, q + 1)`-shuffles according to whether `0` lands in `Sum.inl` or
  -- `Sum.inr` (moving `0` past `p + 1` indices gives sign `(-1)^(p+1)`).
  sorry

/-- Derivation rule for the Lie derivative on cup products:
`L_x (α ⌣ β) = (L_x α) ⌣ β + α ⌣ (L_x β)`. -/
theorem lieDeriv_cupProduct (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (hμ : IsEquivariantPairing L μ)
    (p q : ℕ) (x : L) (α : cochain R L M₁ p) (β : cochain R L M₂ q) :
    lieDeriv x (cupProduct R L μ p q α β) =
      cupProduct R L μ p q (lieDeriv x α) β + cupProduct R L μ p q α (lieDeriv x β) := by
  -- Hint: expand `lieDeriv x` and `domCoprod` over shuffles; each `Function.update` lands in
  -- the `inl` or `inr` block, and `hμ` distributes `⁅x, -⁆`.
  sorry

/-- Graded Leibniz rule for the Chevalley–Eilenberg differential:
`d (α ⌣ β) = (d α) ⌣ β + (-1)^p • (α ⌣ d β)`. -/
theorem ceDifferential_cupProduct (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (hμ : IsEquivariantPairing L μ)
    (p q : ℕ) (α : cochain R L M₁ p) (β : cochain R L M₂ q) :
    ceDifferential R L M₃ (p + q) (cupProduct R L μ p q α β) =
      (cupProduct R L μ (p + 1) q (ceDifferential R L M₁ p α) β).domDomCongr
        (finCongr (by omega)) +
      (-1 : ℤ) ^ p •
        (cupProduct R L μ p (q + 1) α (ceDifferential R L M₂ q β)).domDomCongr
          (finCongr (by omega)) := by
  -- Hint: induct on `p + q` via `interiorProduct x`, Cartan magic, `interiorProduct_cupProduct`,
  -- and `lieDeriv_cupProduct`!
  sorry

/-- Graded-commutativity of the scalar cup product:
`α ⌣ β = (-1)^(p * q) • (β ⌣ α)` (up to `finCongr`). -/
theorem scalarCup_comm (p q : ℕ) (α : cochain R L R p) (β : cochain R L R q) :
    scalarCup R L p q α β =
      (-1 : ℤ) ^ (p * q) •
        (scalarCup R L q p β α).domDomCongr (finCongr (Nat.add_comm q p)) := by
  -- Hint: use `Equiv.sumComm` and compute the sign of swapping blocks of sizes `p` and `q`.
  sorry

/-- Associativity of the scalar cup product (up to `finCongr`). -/
theorem scalarCup_assoc (p q r : ℕ)
    (α : cochain R L R p) (β : cochain R L R q) (γ : cochain R L R r) :
    (scalarCup R L (p + q) r (scalarCup R L p q α β) γ).domDomCongr
      (finCongr (Nat.add_assoc p q r)) =
      scalarCup R L p (q + r) α (scalarCup R L q r β γ) := by
  -- Hint: compare sums over `(p, q, r)`-shuffles via `Equiv.sumAssoc` and `mul_assoc`.
  sorry

end CupProduct

end LieModule.Cohomology
