/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.CartanMagic
public import Mathlib.GroupTheory.Perm.Fin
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
      map_add' := fun β₁ β₂ ↦ by
        ext v
        have h : α.domCoprod (β₁ + β₂) = α.domCoprod β₁ + α.domCoprod β₂ := by
          rw [← AlternatingMap.domCoprod'_apply, TensorProduct.tmul_add, map_add,
            AlternatingMap.domCoprod'_apply, AlternatingMap.domCoprod'_apply]
        simp [h]
      map_smul' := fun r β ↦ by
        ext v
        have h : α.domCoprod (r • β) = r • α.domCoprod β := by
          rw [← AlternatingMap.domCoprod'_apply, TensorProduct.tmul_smul, map_smul,
            AlternatingMap.domCoprod'_apply]
        simp [h] }
  map_add' α₁ α₂ := by
    ext β v
    have h : (α₁ + α₂).domCoprod β = α₁.domCoprod β + α₂.domCoprod β := by
      rw [← AlternatingMap.domCoprod'_apply, TensorProduct.add_tmul, map_add,
        AlternatingMap.domCoprod'_apply, AlternatingMap.domCoprod'_apply]
    simp [h]
  map_smul' r α := by
    ext β v
    have h : (r • α).domCoprod β = r • α.domCoprod β := by
      rw [← AlternatingMap.domCoprod'_apply, ← TensorProduct.smul_tmul', map_smul,
        AlternatingMap.domCoprod'_apply]
    simp [h]

/-- The cup product for trivial scalar coefficients `R`. -/
def scalarCup (p q : ℕ) :
    cochain R L R p →ₗ[R] cochain R L R q →ₗ[R] cochain R L R (p + q) :=
  cupProduct R L (LinearMap.mul R R) p q

variable {R L}
variable {M₁ : Type w₁} {M₂ : Type w₂} {M₃ : Type w₃}
  [AddCommGroup M₁] [Module R M₁] [LieRingModule L M₁] [LieModule R L M₁]
  [AddCommGroup M₂] [Module R M₂] [LieRingModule L M₂] [LieModule R L M₂]
  [AddCommGroup M₃] [Module R M₃] [LieRingModule L M₃] [LieModule R L M₃]

/-- Explicit expansion of `cupProduct` as a sum over `Equiv.Perm.ModSumCongr`. -/
private def cupSummand (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) {p q : ℕ}
    (α : cochain R L M₁ p) (β : cochain R L M₂ q)
    (v : Fin (p + q) → L) (σ : Equiv.Perm.ModSumCongr (Fin p) (Fin q)) : M₃ :=
  TensorProduct.lift μ (AlternatingMap.domCoprod.summand α β σ (v ∘ finSumFinEquiv))

omit [LieRingModule L M₁] [LieModule R L M₁]
  [LieRingModule L M₂] [LieModule R L M₂] [LieRingModule L M₃] [LieModule R L M₃] in
private lemma cupSummand_mk (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) {p q : ℕ}
    (α : cochain R L M₁ p) (β : cochain R L M₂ q)
    (v : Fin (p + q) → L) (τ : Equiv.Perm (Fin p ⊕ Fin q)) :
    cupSummand μ α β v (Quotient.mk'' τ) =
      Equiv.Perm.sign τ •
        μ (α fun a ↦ v (finSumFinEquiv (τ (Sum.inl a))))
          (β fun b ↦ v (finSumFinEquiv (τ (Sum.inr b)))) := by
  simp only [cupSummand, AlternatingMap.domCoprod.summand_mk'', smul_apply,
    MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
    AlternatingMap.coe_multilinearMap, Function.comp_apply]
  change (TensorProduct.lift μ) (((Equiv.Perm.sign τ : ℤˣ) : ℤ) • _) = _
  rw [map_zsmul, TensorProduct.lift.tmul]
  rfl

omit [LieRingModule L M₁] [LieModule R L M₁]
  [LieRingModule L M₂] [LieModule R L M₂] [LieRingModule L M₃] [LieModule R L M₃] in
private lemma cupProduct_apply_eq_sum (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) {p q : ℕ}
    (α : cochain R L M₁ p) (β : cochain R L M₂ q) (v : Fin (p + q) → L) :
    cupProduct R L μ p q α β v =
      ∑ σ : Equiv.Perm.ModSumCongr (Fin p) (Fin q), cupSummand μ α β v σ := by
  simp only [cupProduct, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply, cupSummand]
  change TensorProduct.lift μ
      ((↑(α.domCoprod β) : (_ → _) →ₘₗ[R] _) (v ∘ finSumFinEquiv)) = _
  rw [AlternatingMap.domCoprod_coe, sum_apply, map_sum]

/-- `L`-equivariance condition on a bilinear pairing `μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃`. -/
def IsEquivariantPairing (L : Type v) [LieRing L]
    [LieRingModule L M₁] [LieRingModule L M₂] [LieRingModule L M₃]
    (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) : Prop :=
  ∀ (x : L) (m₁ : M₁) (m₂ : M₂), ⁅x, μ m₁ m₂⁆ = μ ⁅x, m₁⁆ m₂ + μ m₁ ⁅x, m₂⁆

/-- Helper predicate: whether `τ⁻¹ (Sum.inl 0)` lies in the left summand. -/
private def invInlZeroIsLeft {p q : ℕ}
    (σ : Equiv.Perm.ModSumCongr (Fin (p + 1)) (Fin (q + 1))) : Prop :=
  Quotient.liftOn' σ (fun τ : Equiv.Perm (Fin (p + 1) ⊕ Fin (q + 1)) ↦
    (τ⁻¹ (Sum.inl 0)).isLeft) fun τ₁ τ₂ H ↦ by
    rw [QuotientGroup.leftRel_apply] at H
    obtain ⟨⟨sl, sr⟩, h⟩ := H
    have heq : τ₂⁻¹ (Sum.inl 0) = (Equiv.Perm.sumCongr sl sr)⁻¹ (τ₁⁻¹ (Sum.inl 0)) := by
      have : τ₂ = τ₁ * Equiv.Perm.sumCongr sl sr :=
        eq_mul_of_inv_mul_eq (by simpa [mul_assoc] using h.symm)
      subst this; simp [mul_inv_rev]
    rw [heq]
    cases τ₁⁻¹ (Sum.inl 0) <;> simp

/-- Sign of the `(p + 2)`-cycle shifting `inl 0, ..., inl p, inr 0` forward by 1. -/
private lemma sign_shiftCycle (p q : ℕ) :
    let e : Fin (p + 2) ⊕ Fin q ≃ Fin (p + 1) ⊕ Fin (q + 1) :=
      finSumFinEquiv.trans ((finCongr (by omega)).trans finSumFinEquiv.symm)
    Equiv.Perm.sign (e.permCongr ((finRotate (p + 2)).sumCongr (Equiv.refl (Fin q)))) =
      (-1 : ℤˣ) ^ (p + 1) := by
  intro e
  rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_refl, mul_one,
    sign_finRotate]
  simp

omit [LieRingModule L M₁] [LieModule R L M₁] [LieRingModule L M₂] [LieModule R L M₂]
  [LieRingModule L M₃] [LieModule R L M₃] in
/-- Degree-`(0, q)` interior product of a cup product. -/
private lemma interiorProduct_cupProduct_zero_left (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)
    (q : ℕ) (x : L) (α : cochain R L M₁ 0) (β : cochain R L M₂ (q + 1)) :
    interiorProduct x (cupProduct R L μ 0 (q + 1) α β) =
      (cupProduct R L μ 0 q α (interiorProduct x β)).domDomCongr (finCongr rfl) := by
  ext v
  simp only [interiorProduct_apply, AlternatingMap.domDomCongr_apply, cupProduct_apply_eq_sum]
  let e0 : Fin (q + 1) ≃ Fin 0 ⊕ Fin (q + 1) := (Equiv.emptySum (Fin 0) (Fin (q + 1))).symm
  let e1 : Fin q ≃ Fin 0 ⊕ Fin q := (Equiv.emptySum (Fin 0) (Fin q)).symm
  have h1 : ∀ σ : Equiv.Perm.ModSumCongr (Fin 0) (Fin (q + 1)), σ = Quotient.mk'' 1 := fun σ ↦ by
    induction σ using Quotient.inductionOn with | _ τ
    apply Quotient.sound
    refine QuotientGroup.leftRel_apply.mpr ⟨(1, e0.symm.permCongr τ⁻¹), ?_⟩
    ext k; cases k with
    | inl a => exact a.elim0
    | inr b =>
      change Sum.inr (e0.symm (τ⁻¹ (e0 b))) = τ⁻¹ (Sum.inr b)
      cases h : τ⁻¹ (Sum.inr b) with
      | inl a => exact a.elim0
      | inr b' => simp [e0, h]
  have h2 : ∀ σ : Equiv.Perm.ModSumCongr (Fin 0) (Fin q), σ = Quotient.mk'' 1 := fun σ ↦ by
    induction σ using Quotient.inductionOn with | _ τ
    apply Quotient.sound
    refine QuotientGroup.leftRel_apply.mpr ⟨(1, e1.symm.permCongr τ⁻¹), ?_⟩
    ext k; cases k with
    | inl a => exact a.elim0
    | inr b =>
      change Sum.inr (e1.symm (τ⁻¹ (e1 b))) = τ⁻¹ (Sum.inr b)
      cases h : τ⁻¹ (Sum.inr b) with
      | inl a => exact a.elim0
      | inr b' => simp [e1, h]
  rw [show ∑ σ, cupSummand μ α β (Matrix.vecCons x v) σ =
        cupSummand μ α β (Matrix.vecCons x v) (Quotient.mk'' 1) from
      Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun σ _ hne ↦ absurd (h1 σ) hne,
    show ∑ σ, cupSummand μ α (interiorProduct x β) (v ∘ finCongr rfl) σ =
        cupSummand μ α (interiorProduct x β) (v ∘ finCongr rfl) (Quotient.mk'' 1) from
      Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun σ _ hne ↦ absurd (h2 σ) hne]
  rw [cupSummand_mk, cupSummand_mk]
  simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq, interiorProduct_apply]
  refine congrArg₂ (fun a b ↦ μ a b) ?_ ?_
  · exact congrArg α (Subsingleton.elim _ _)
  · congr 1; ext i; cases i using Fin.cases with
    | zero => simp [finSumFinEquiv_apply_right]
    | succ j => simp [finSumFinEquiv_apply_right]

omit [LieRingModule L M₁] [LieModule R L M₁] [LieRingModule L M₂] [LieModule R L M₂]
  [LieRingModule L M₃] [LieModule R L M₃] in
/-- Degree-`(p, 0)` interior product of a cup product. -/
private lemma interiorProduct_cupProduct_zero_right (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)
    (p : ℕ) (x : L) (α : cochain R L M₁ (p + 1)) (β : cochain R L M₂ 0) :
    interiorProduct x (cupProduct R L μ (p + 1) 0 α β) =
      (cupProduct R L μ p 0 (interiorProduct x α) β).domDomCongr (finCongr rfl) := by
  ext v
  simp only [interiorProduct_apply, AlternatingMap.domDomCongr_apply, cupProduct_apply_eq_sum]
  let e0 : Fin (p + 1) ≃ Fin (p + 1) ⊕ Fin 0 := (Equiv.sumEmpty (Fin (p + 1)) (Fin 0)).symm
  let e1 : Fin p ≃ Fin p ⊕ Fin 0 := (Equiv.sumEmpty (Fin p) (Fin 0)).symm
  have h1 : ∀ σ : Equiv.Perm.ModSumCongr (Fin (p + 1)) (Fin 0), σ = Quotient.mk'' 1 := fun σ ↦ by
    induction σ using Quotient.inductionOn with | _ τ
    apply Quotient.sound
    refine QuotientGroup.leftRel_apply.mpr ⟨(e0.symm.permCongr τ⁻¹, 1), ?_⟩
    ext k; cases k with
    | inl a =>
      change Sum.inl (e0.symm (τ⁻¹ (e0 a))) = τ⁻¹ (Sum.inl a)
      cases h : τ⁻¹ (Sum.inl a) with
      | inl a' => simp [e0, h]
      | inr b => exact b.elim0
    | inr b => exact b.elim0
  have h2 : ∀ σ : Equiv.Perm.ModSumCongr (Fin p) (Fin 0), σ = Quotient.mk'' 1 := fun σ ↦ by
    induction σ using Quotient.inductionOn with | _ τ
    apply Quotient.sound
    refine QuotientGroup.leftRel_apply.mpr ⟨(e1.symm.permCongr τ⁻¹, 1), ?_⟩
    ext k; cases k with
    | inl a =>
      change Sum.inl (e1.symm (τ⁻¹ (e1 a))) = τ⁻¹ (Sum.inl a)
      cases h : τ⁻¹ (Sum.inl a) with
      | inl a' => simp [e1, h]
      | inr b => exact b.elim0
    | inr b => exact b.elim0
  rw [show ∑ σ, cupSummand μ α β (Matrix.vecCons x v) σ =
        cupSummand μ α β (Matrix.vecCons x v) (Quotient.mk'' 1) from
      Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun σ _ hne ↦ absurd (h1 σ) hne,
    show ∑ σ, cupSummand μ (interiorProduct x α) β (v ∘ finCongr rfl) σ =
        cupSummand μ (interiorProduct x α) β (v ∘ finCongr rfl) (Quotient.mk'' 1) from
      Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun σ _ hne ↦ absurd (h2 σ) hne]
  rw [cupSummand_mk, cupSummand_mk]
  simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq, interiorProduct_apply]
  refine congrArg₂ (fun a b ↦ μ a b) ?_ ?_
  · congr 1
  · exact congrArg β (Subsingleton.elim _ _)

/-- Embedding of `Fin p ⊕ Fin (q + 1)` onto the complement of `Sum.inl 0`. -/
private def embSkipInlZero (p q : ℕ) :
    Fin p ⊕ Fin (q + 1) ≃ { y : Fin (p + 1) ⊕ Fin (q + 1) // y ≠ Sum.inl 0 } where
  toFun
    | Sum.inl k => ⟨Sum.inl k.succ, by simp [Fin.succ_ne_zero]⟩
    | Sum.inr j => ⟨Sum.inr j, by simp⟩
  invFun := fun ⟨y, hy⟩ ↦ match y with
    | Sum.inl a => Sum.inl (a.pred fun h ↦ hy (by rw [h]))
    | Sum.inr j => Sum.inr j
  left_inv k := by cases k <;> simp
  right_inv := fun ⟨y, hy⟩ ↦ by cases y <;> simp [Fin.succ_pred]

/-- Embedding of `Fin (p + 1) ⊕ Fin q` onto the complement of `Sum.inr 0`. -/
private def embSkipInrZero (p q : ℕ) :
    Fin (p + 1) ⊕ Fin q ≃ { y : Fin (p + 1) ⊕ Fin (q + 1) // y ≠ Sum.inr 0 } where
  toFun
    | Sum.inl i => ⟨Sum.inl i, by simp⟩
    | Sum.inr k => ⟨Sum.inr k.succ, by simp [Fin.succ_ne_zero]⟩
  invFun := fun ⟨y, hy⟩ ↦ match y with
    | Sum.inl i => Sum.inl i
    | Sum.inr b => Sum.inr (b.pred fun h ↦ hy (by rw [h]))
  left_inv k := by cases k <;> simp
  right_inv := fun ⟨y, hy⟩ ↦ by cases y <;> simp [Fin.succ_pred]

private lemma extendDomain_inv_mul {α β : Type*} {p : β → Prop} [DecidablePred p]
    (e : α ≃ { b : β // p b }) (τ₁ τ₂ : Equiv.Perm α) :
    (τ₁.extendDomain e)⁻¹ * τ₂.extendDomain e = (τ₁⁻¹ * τ₂).extendDomain e := by
  ext y
  by_cases hy : p y
  · obtain ⟨k, hk⟩ := e.surjective ⟨y, hy⟩
    have hy' : y = (e k).val := congrArg Subtype.val hk.symm
    rw [hy', Equiv.Perm.mul_apply, Equiv.Perm.extendDomain_apply_image,
      Equiv.Perm.extendDomain_apply_image]
    have hinv : (τ₁.extendDomain e)⁻¹ (e (τ₂ k)).val = (e (τ₁⁻¹ (τ₂ k))).val :=
      Equiv.Perm.inv_eq_iff_eq.mpr (by
        rw [Equiv.Perm.extendDomain_apply_image]; simp)
    exact hinv
  · rw [Equiv.Perm.mul_apply,
      Equiv.Perm.extendDomain_apply_not_subtype τ₂ e hy,
      Equiv.Perm.extendDomain_apply_not_subtype (τ₁⁻¹ * τ₂) e hy]
    exact Equiv.Perm.inv_eq_iff_eq.mpr
      (Equiv.Perm.extendDomain_apply_not_subtype τ₁ e hy).symm

/-- Shift cycle sending `Sum.inr 0` to `Sum.inl 0` and shifting `inl 0..p` up by 1. -/
private def shiftCycle (p q : ℕ) : Equiv.Perm (Fin (p + 1) ⊕ Fin (q + 1)) :=
  let e : Fin (p + 2) ⊕ Fin q ≃ Fin (p + 1) ⊕ Fin (q + 1) :=
    finSumFinEquiv.trans ((finCongr (by omega)).trans finSumFinEquiv.symm)
  e.permCongr ((finRotate (p + 2)).sumCongr (Equiv.refl (Fin q)))

private lemma shiftCycle_inr_zero (p q : ℕ) :
    shiftCycle p q (Sum.inr 0) = Sum.inl 0 := by
  have hc1 : p + 1 + (q + 1) = p + 2 + q := by omega
  have hc2 : p + 2 + q = p + 1 + (q + 1) := by omega
  apply finSumFinEquiv.injective; ext
  simp only [shiftCycle, Equiv.permCongr_apply, Equiv.trans_apply, Equiv.symm_trans_apply]
  have hval : finSumFinEquiv.symm
      (finCongr hc1 (finSumFinEquiv (Sum.inr (0 : Fin (q + 1))))) =
      Sum.inl (Fin.last (p + 1)) := by
    apply finSumFinEquiv.injective; ext
    change (finSumFinEquiv (finSumFinEquiv.symm _)).val = (Fin.castAdd q (Fin.last (p + 1))).val
    rw [Equiv.apply_symm_apply]
    simp [finSumFinEquiv_apply_right]
  change (finSumFinEquiv (finSumFinEquiv.symm ((finCongr hc2)
    (finSumFinEquiv (((finRotate (p + 2)).sumCongr (Equiv.refl (Fin q)))
      (finSumFinEquiv.symm (finCongr hc1 (finSumFinEquiv (Sum.inr 0))))))))).val = _
  rw [Equiv.apply_symm_apply, hval]
  simp [finSumFinEquiv_apply_left]

private lemma shiftCycle_embSkipInrZero (p q : ℕ) (k : Fin (p + 1) ⊕ Fin q) :
    finSumFinEquiv (shiftCycle p q (embSkipInrZero p q k).val) =
      (finCongr rfl (finSumFinEquiv k)).succ := by
  have hc1 : p + 1 + (q + 1) = p + 2 + q := by omega
  have hc2 : p + 2 + q = p + 1 + (q + 1) := by omega
  ext
  cases k with
  | inl i =>
    have hval : finSumFinEquiv.symm
        (finCongr hc1 (finSumFinEquiv (Sum.inl i : Fin (p + 1) ⊕ Fin (q + 1)))) =
        Sum.inl ⟨i.val, by omega⟩ := by
      apply finSumFinEquiv.injective; ext
      rw [Equiv.apply_symm_apply]; simp [finSumFinEquiv_apply_left]
    change (finSumFinEquiv (finSumFinEquiv.symm ((finCongr hc2)
      (finSumFinEquiv (((finRotate (p + 2)).sumCongr (Equiv.refl (Fin q)))
        (finSumFinEquiv.symm (finCongr hc1
          (finSumFinEquiv (Sum.inl i : Fin (p + 1) ⊕ Fin (q + 1)))))))))).val = _
    rw [Equiv.apply_symm_apply, hval]
    have hne : (⟨i.val, by omega⟩ : Fin (p + 2)) ≠ Fin.last (p + 1) := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [finSumFinEquiv_apply_left,
      Fin.val_add, Nat.mod_eq_of_lt (show i.val + 1 < p + 2 by omega)]
  | inr j =>
    have hval : finSumFinEquiv.symm
        (finCongr hc1 (finSumFinEquiv (Sum.inr j.succ : Fin (p + 1) ⊕ Fin (q + 1)))) =
        Sum.inr j := by
      apply finSumFinEquiv.injective; ext
      rw [Equiv.apply_symm_apply]; simp [finSumFinEquiv_apply_right]; omega
    change (finSumFinEquiv (finSumFinEquiv.symm ((finCongr hc2)
      (finSumFinEquiv (((finRotate (p + 2)).sumCongr (Equiv.refl (Fin q)))
        (finSumFinEquiv.symm (finCongr hc1
          (finSumFinEquiv (Sum.inr j.succ : Fin (p + 1) ⊕ Fin (q + 1)))))))))).val = _
    rw [Equiv.apply_symm_apply, hval]
    simp [finSumFinEquiv_apply_right]
    omega

private lemma embSkipInlZero_val (p q : ℕ) (k : Fin p ⊕ Fin (q + 1)) :
    finSumFinEquiv (embSkipInlZero p q k).val =
      (finCongr (show p + (q + 1) = p + 1 + q by omega) (finSumFinEquiv k)).succ := by
  ext; cases k with
  | inl i => simp [embSkipInlZero, finSumFinEquiv_apply_left]
  | inr j => simp [embSkipInlZero, finSumFinEquiv_apply_right]; omega

open scoped Classical in
omit [LieRingModule L M₁] [LieModule R L M₁] [LieRingModule L M₂] [LieModule R L M₂]
  [LieRingModule L M₃] [LieModule R L M₃] in
/-- Left block sum for `interiorProduct_cupProduct`. -/
private lemma interiorProduct_cupProduct_left (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)
    (p q : ℕ) (x : L) (α : cochain R L M₁ (p + 1)) (β : cochain R L M₂ (q + 1))
    (v : Fin (p + 1 + q) → L) :
    ∑ σ ∈ Finset.univ.filter (invInlZeroIsLeft (p := p) (q := q)),
        cupSummand μ α β (Matrix.vecCons x v) σ =
      ∑ σ : Equiv.Perm.ModSumCongr (Fin p) (Fin (q + 1)),
        cupSummand μ (interiorProduct x α) β
          (v ∘ finCongr (by omega)) σ := by
  let iL := embSkipInlZero p q
  let mapPerm : Equiv.Perm (Fin p ⊕ Fin (q + 1)) → Equiv.Perm (Fin (p + 1) ⊕ Fin (q + 1)) :=
    fun τ ↦ τ.extendDomain iL
  have hrel : ∀ (τ₁ τ₂ : Equiv.Perm (Fin p ⊕ Fin (q + 1))),
      Quotient.mk'' (mapPerm τ₁) =
        (Quotient.mk'' (mapPerm τ₂) : Equiv.Perm.ModSumCongr (Fin (p + 1)) (Fin (q + 1))) ↔
      Quotient.mk'' τ₁ =
        (Quotient.mk'' τ₂ : Equiv.Perm.ModSumCongr (Fin p) (Fin (q + 1))) := by
    intro τ₁ τ₂
    simp only [Quotient.eq'', QuotientGroup.leftRel_apply, MonoidHom.mem_range,
      Equiv.Perm.sumCongrHom_apply]
    constructor
    · rintro ⟨⟨sl, sr⟩, h⟩
      have hsl0 : sl 0 = 0 := by
        have h1 := congrArg (fun σ : Equiv.Perm _ ↦ σ (Sum.inl 0)) h
        rw [Equiv.Perm.mul_apply] at h1
        have h0₁ : mapPerm τ₁ (Sum.inl 0) = Sum.inl 0 :=
          Equiv.Perm.extendDomain_apply_not_subtype τ₁ iL (by simp)
        have h0₂ : mapPerm τ₂ (Sum.inl 0) = Sum.inl 0 :=
          Equiv.Perm.extendDomain_apply_not_subtype τ₂ iL (by simp)
        have h2 : (mapPerm τ₁)⁻¹ (mapPerm τ₂ (Sum.inl 0)) = Sum.inl 0 := by
          rw [h0₂]; exact (Equiv.Perm.inv_eq_iff_eq).mpr h0₁.symm
        rw [← h1] at h2; exact Sum.inl.inj h2
      let sl' : Equiv.Perm (Fin p) :=
        { toFun := fun k ↦ (sl k.succ).pred fun hk ↦
            Fin.succ_ne_zero k (sl.injective (hk.trans hsl0.symm))
          invFun := fun k ↦ (sl⁻¹ k.succ).pred fun hk ↦
            Fin.succ_ne_zero k (sl⁻¹.injective (hk.trans
              (sl.symm_apply_eq.mpr hsl0.symm).symm))
          left_inv := fun k ↦ by simp [Fin.succ_pred]
          right_inv := fun k ↦ by simp [Fin.succ_pred] }
      refine ⟨(sl', sr), ?_⟩
      ext k
      have hk := congrArg (fun σ : Equiv.Perm _ ↦ σ (iL k).val) h
      have hmul : ((mapPerm τ₁)⁻¹ * mapPerm τ₂) (iL k).val = (iL (τ₁⁻¹ (τ₂ k))).val := by
        change ((τ₁.extendDomain iL)⁻¹ * (τ₂.extendDomain iL)) (iL k).val = _
        rw [extendDomain_inv_mul, Equiv.Perm.extendDomain_apply_image]; rfl
      rw [hmul] at hk
      cases k with
      | inl a =>
        apply iL.injective; apply Subtype.ext
        simpa [sl', iL, embSkipInlZero, Fin.succ_pred] using hk
      | inr b =>
        apply iL.injective; apply Subtype.ext
        simpa [iL, embSkipInlZero] using hk
    · rintro ⟨⟨sl, sr⟩, h⟩
      let sl' : Equiv.Perm (Fin (p + 1)) :=
        { toFun := Fin.cases 0 fun k ↦ (sl k).succ
          invFun := Fin.cases 0 fun k ↦ (sl⁻¹ k).succ
          left_inv := fun a ↦ by cases a using Fin.cases <;> simp
          right_inv := fun a ↦ by cases a using Fin.cases <;> simp }
      refine ⟨(sl', sr), ?_⟩
      ext y
      by_cases hy : y = Sum.inl 0
      · subst hy
        have h0₁ : mapPerm τ₁ (Sum.inl 0) = Sum.inl 0 :=
          Equiv.Perm.extendDomain_apply_not_subtype τ₁ iL (by simp)
        have h0₂ : mapPerm τ₂ (Sum.inl 0) = Sum.inl 0 :=
          Equiv.Perm.extendDomain_apply_not_subtype τ₂ iL (by simp)
        change (sl'.sumCongr sr) (Sum.inl 0) = (mapPerm τ₁)⁻¹ (mapPerm τ₂ (Sum.inl 0))
        rw [h0₂, show (mapPerm τ₁)⁻¹ (Sum.inl 0) = Sum.inl 0 from
          Equiv.Perm.inv_eq_iff_eq.mpr h0₁.symm]
        simp [sl']
      · obtain ⟨k, hk⟩ := iL.surjective ⟨y, hy⟩
        have hy' : y = (iL k).val := congrArg Subtype.val hk.symm
        rw [hy']
        have hmul : (mapPerm τ₁)⁻¹ (mapPerm τ₂ (iL k).val) = (iL (τ₁⁻¹ (τ₂ k))).val := by
          change ((τ₁.extendDomain iL)⁻¹ * (τ₂.extendDomain iL)) (iL k).val = _
          rw [extendDomain_inv_mul, Equiv.Perm.extendDomain_apply_image]; rfl
        rw [show ((mapPerm τ₁)⁻¹ * mapPerm τ₂) (iL k).val = (iL (τ₁⁻¹ (τ₂ k))).val from hmul]
        have hk' := congrArg (fun σ : Equiv.Perm _ ↦ σ k) h
        change (sl'.sumCongr sr) (iL k).val = (iL ((τ₁⁻¹ * τ₂) k)).val
        rw [← hk']
        cases k with
        | inl a => simp [iL, embSkipInlZero, sl']
        | inr b => simp [iL, embSkipInlZero]
  symm
  refine Finset.sum_bij
    (fun σ _ ↦ Quotient.liftOn' σ (fun τ ↦ Quotient.mk'' (mapPerm τ)) fun τ₁ τ₂ H ↦
      (hrel τ₁ τ₂).mpr (Quotient.sound H))
    (fun σ _ ↦ by
      induction σ using Quotient.inductionOn with | _ τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, invInlZeroIsLeft,
        Quotient.liftOn'_mk'']
      have h0 : mapPerm τ (Sum.inl 0) = Sum.inl 0 :=
        Equiv.Perm.extendDomain_apply_not_subtype τ iL (by simp)
      have hi : (mapPerm τ)⁻¹ (Sum.inl 0) = Sum.inl 0 := Equiv.Perm.inv_eq_iff_eq.mpr h0.symm
      simp [hi])
    (fun σ₁ _ σ₂ _ heq ↦ by
      induction σ₁ using Quotient.inductionOn with | _ τ₁
      induction σ₂ using Quotient.inductionOn with | _ τ₂
      exact (hrel τ₁ τ₂).mp heq)
    (fun σ hσ ↦ by
      induction σ using Quotient.inductionOn with | _ ρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, invInlZeroIsLeft,
        Quotient.liftOn'_mk''] at hσ
      cases h0 : ρ⁻¹ (Sum.inl 0) with
      | inr b => simp [h0] at hσ
      | inl a =>
        let ρ' := ρ * Equiv.Perm.sumCongr (Equiv.swap 0 a) 1
        have hρ'0 : ρ' (Sum.inl 0) = Sum.inl 0 := by simp [ρ', ← h0]
        let τ : Equiv.Perm (Fin p ⊕ Fin (q + 1)) :=
          { toFun := fun k ↦ iL.symm ⟨ρ' (iL k).val, fun h ↦
              (iL k).property (ρ'.injective (h.trans hρ'0.symm))⟩
            invFun := fun k ↦ iL.symm ⟨ρ'⁻¹ (iL k).val, fun h ↦ by
              have h' : ρ' (ρ'.symm (iL k).val) = ρ' (Sum.inl 0) := congrArg ρ' h
              rw [Equiv.apply_symm_apply, hρ'0] at h'
              exact (iL k).property h'⟩
            left_inv := fun k ↦ by simp
            right_inv := fun k ↦ by simp }
        refine ⟨Quotient.mk'' τ, Finset.mem_univ _, ?_⟩
        have hEq : mapPerm τ = ρ' := by
          ext y
          by_cases hy : y = Sum.inl 0
          · subst hy
            rw [hρ'0]
            exact Equiv.Perm.extendDomain_apply_not_subtype τ iL (by simp)
          · obtain ⟨k, hk⟩ := iL.surjective ⟨y, hy⟩
            have hy' : y = (iL k).val := congrArg Subtype.val hk.symm
            rw [hy']
            change (τ.extendDomain iL) (iL k).val = _
            rw [Equiv.Perm.extendDomain_apply_image]
            simp [τ]
        change Quotient.mk'' (mapPerm τ) = Quotient.mk'' ρ
        rw [hEq]
        apply Quotient.sound
        exact QuotientGroup.leftRel_apply.mpr ⟨(Equiv.swap 0 a, 1), by simp [ρ', mul_assoc]⟩)
    (fun σ _ ↦ by
      induction σ using Quotient.inductionOn with | _ τ
      change cupSummand μ (interiorProduct x α) β
          (v ∘ finCongr (show p + (q + 1) = p + 1 + q by omega)) (Quotient.mk'' τ) =
        cupSummand μ α β (Matrix.vecCons x v) (Quotient.mk'' (mapPerm τ))
      rw [cupSummand_mk, cupSummand_mk, Equiv.Perm.sign_extendDomain]
      congr 1
      refine congrArg₂ (fun a b ↦ μ a b) ?_ ?_
      · simp only [interiorProduct_apply]
        congr 1; ext i; cases i using Fin.cases with
        | zero =>
          have h0 : mapPerm τ (Sum.inl 0) = Sum.inl 0 :=
            Equiv.Perm.extendDomain_apply_not_subtype τ iL (by simp)
          change x = Matrix.vecCons x v (finSumFinEquiv (mapPerm τ (Sum.inl 0)))
          rw [h0, finSumFinEquiv_apply_left]; rfl
        | succ k =>
          change v _ =
            Matrix.vecCons x v (finSumFinEquiv ((τ.extendDomain iL) (iL (Sum.inl k)).val))
          rw [Equiv.Perm.extendDomain_apply_image, embSkipInlZero_val]
          simp
      · congr 1; ext j
        change v _ = Matrix.vecCons x v (finSumFinEquiv ((τ.extendDomain iL) (iL (Sum.inr j)).val))
        rw [Equiv.Perm.extendDomain_apply_image, embSkipInlZero_val]
        simp)

open scoped Classical in
omit [LieRingModule L M₁] [LieModule R L M₁] [LieRingModule L M₂] [LieModule R L M₂]
  [LieRingModule L M₃] [LieModule R L M₃] in
/-- Right block sum for `interiorProduct_cupProduct`. -/
private lemma interiorProduct_cupProduct_right (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)
    (p q : ℕ) (x : L) (α : cochain R L M₁ (p + 1)) (β : cochain R L M₂ (q + 1))
    (v : Fin (p + 1 + q) → L) :
    ∑ σ ∈ Finset.univ.filter (fun σ ↦ ¬invInlZeroIsLeft (p := p) (q := q) σ),
        cupSummand μ α β (Matrix.vecCons x v) σ =
      (-1 : ℤ) ^ (p + 1) •
        ∑ σ : Equiv.Perm.ModSumCongr (Fin (p + 1)) (Fin q),
          cupSummand μ α (interiorProduct x β)
            (v ∘ finCongr rfl) σ := by
  let iR := embSkipInrZero p q
  let sC := shiftCycle p q
  let mapPerm : Equiv.Perm (Fin (p + 1) ⊕ Fin q) → Equiv.Perm (Fin (p + 1) ⊕ Fin (q + 1)) :=
    fun τ ↦ sC * τ.extendDomain iR
  have hrel : ∀ (τ₁ τ₂ : Equiv.Perm (Fin (p + 1) ⊕ Fin q)),
      Quotient.mk'' (mapPerm τ₁) =
        (Quotient.mk'' (mapPerm τ₂) : Equiv.Perm.ModSumCongr (Fin (p + 1)) (Fin (q + 1))) ↔
      Quotient.mk'' τ₁ =
        (Quotient.mk'' τ₂ : Equiv.Perm.ModSumCongr (Fin (p + 1)) (Fin q)) := by
    intro τ₁ τ₂
    have hmul_eq : (mapPerm τ₁)⁻¹ * mapPerm τ₂ = (τ₁⁻¹ * τ₂).extendDomain iR := by
      simp only [mapPerm, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      exact extendDomain_inv_mul iR τ₁ τ₂
    simp only [Quotient.eq'', QuotientGroup.leftRel_apply, MonoidHom.mem_range,
      Equiv.Perm.sumCongrHom_apply, hmul_eq]
    constructor
    · rintro ⟨⟨sl, sr⟩, h⟩
      have hsr0 : sr 0 = 0 := by
        have h1 := congrArg (fun σ : Equiv.Perm _ ↦ σ (Sum.inr 0)) h
        have h2 : (τ₁⁻¹ * τ₂).extendDomain iR (Sum.inr 0) = Sum.inr 0 :=
          Equiv.Perm.extendDomain_apply_not_subtype _ iR (by simp)
        rw [h2] at h1; exact Sum.inr.inj h1
      let sr' : Equiv.Perm (Fin q) :=
        { toFun := fun k ↦ (sr k.succ).pred fun hk ↦
            Fin.succ_ne_zero k (sr.injective (hk.trans hsr0.symm))
          invFun := fun k ↦ (sr⁻¹ k.succ).pred fun hk ↦
            Fin.succ_ne_zero k (sr⁻¹.injective (hk.trans
              (sr.symm_apply_eq.mpr hsr0.symm).symm))
          left_inv := fun k ↦ by simp [Fin.succ_pred]
          right_inv := fun k ↦ by simp [Fin.succ_pred] }
      refine ⟨(sl, sr'), ?_⟩
      ext k
      have hk := congrArg (fun σ : Equiv.Perm _ ↦ σ (iR k).val) h
      rw [Equiv.Perm.extendDomain_apply_image] at hk
      cases k with
      | inl a =>
        apply iR.injective; apply Subtype.ext
        simpa [iR, embSkipInrZero] using hk
      | inr b =>
        apply iR.injective; apply Subtype.ext
        simpa [sr', iR, embSkipInrZero, Fin.succ_pred] using hk
    · rintro ⟨⟨sl, sr⟩, h⟩
      let sr' : Equiv.Perm (Fin (q + 1)) :=
        { toFun := Fin.cases 0 fun k ↦ (sr k).succ
          invFun := Fin.cases 0 fun k ↦ (sr⁻¹ k).succ
          left_inv := fun b ↦ by cases b using Fin.cases <;> simp
          right_inv := fun b ↦ by cases b using Fin.cases <;> simp }
      refine ⟨(sl, sr'), ?_⟩
      ext y
      by_cases hy : y = Sum.inr 0
      · subst hy
        rw [Equiv.Perm.extendDomain_apply_not_subtype _ iR (by simp)]
        simp [sr']
      · obtain ⟨k, hk⟩ := iR.surjective ⟨y, hy⟩
        have hy' : y = (iR k).val := congrArg Subtype.val hk.symm
        rw [hy', Equiv.Perm.extendDomain_apply_image]
        have hk' := congrArg (fun σ : Equiv.Perm _ ↦ σ k) h
        change (sl.sumCongr sr') (iR k).val = (iR ((τ₁⁻¹ * τ₂) k)).val
        rw [← hk']
        cases k with
        | inl a => simp [iR, embSkipInrZero]
        | inr b => simp [iR, embSkipInrZero, sr']
  rw [Finset.smul_sum]
  symm
  refine Finset.sum_bij
    (fun σ _ ↦ Quotient.liftOn' σ (fun τ ↦ Quotient.mk'' (mapPerm τ)) fun τ₁ τ₂ H ↦
      (hrel τ₁ τ₂).mpr (Quotient.sound H))
    (fun σ _ ↦ by
      induction σ using Quotient.inductionOn with | _ τ
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [invInlZeroIsLeft, Quotient.liftOn'_mk'']
      have h0 : mapPerm τ (Sum.inr 0) = Sum.inl 0 := by
        change sC (τ.extendDomain iR (Sum.inr 0)) = Sum.inl 0
        rw [Equiv.Perm.extendDomain_apply_not_subtype τ iR (by simp)]
        exact shiftCycle_inr_zero p q
      have hi : (mapPerm τ)⁻¹ (Sum.inl 0) = Sum.inr 0 := Equiv.Perm.inv_eq_iff_eq.mpr h0.symm
      rw [hi]; simp)
    (fun σ₁ _ σ₂ _ heq ↦ by
      induction σ₁ using Quotient.inductionOn with | _ τ₁
      induction σ₂ using Quotient.inductionOn with | _ τ₂
      exact (hrel τ₁ τ₂).mp heq)
    (fun σ hσ ↦ by
      induction σ using Quotient.inductionOn with | _ ρ
      rw [Finset.mem_filter] at hσ
      have hσ' := hσ.2
      simp only [invInlZeroIsLeft, Quotient.liftOn'_mk''] at hσ'
      cases h0 : ρ⁻¹ (Sum.inl 0) with
      | inl a =>
        rw [h0] at hσ'; simp at hσ'
      | inr b =>
        let ρ' := ρ * Equiv.Perm.sumCongr 1 (Equiv.swap 0 b)
        have hρ'0 : ρ' (Sum.inr 0) = Sum.inl 0 := by simp [ρ', ← h0]
        let ρ₀ := sC⁻¹ * ρ'
        have hρ₀0 : ρ₀ (Sum.inr 0) = Sum.inr 0 := by
          change sC⁻¹ (ρ' (Sum.inr 0)) = Sum.inr 0
          rw [hρ'0]
          exact Equiv.Perm.inv_eq_iff_eq.mpr (shiftCycle_inr_zero p q).symm
        let τ : Equiv.Perm (Fin (p + 1) ⊕ Fin q) :=
          { toFun := fun k ↦ iR.symm ⟨ρ₀ (iR k).val, fun h ↦
              (iR k).property (ρ₀.injective (h.trans hρ₀0.symm))⟩
            invFun := fun k ↦ iR.symm ⟨ρ₀⁻¹ (iR k).val, fun h ↦ by
              have h' : ρ₀ (ρ₀.symm (iR k).val) = ρ₀ (Sum.inr 0) := congrArg ρ₀ h
              rw [Equiv.apply_symm_apply, hρ₀0] at h'
              exact (iR k).property h'⟩
            left_inv := fun k ↦ by simp
            right_inv := fun k ↦ by simp }
        refine ⟨Quotient.mk'' τ, Finset.mem_univ _, ?_⟩
        have hEq : τ.extendDomain iR = ρ₀ := by
          ext y
          by_cases hy : y = Sum.inr 0
          · subst hy; rw [hρ₀0]
            exact Equiv.Perm.extendDomain_apply_not_subtype τ iR (by simp)
          · obtain ⟨k, hk⟩ := iR.surjective ⟨y, hy⟩
            have hy' : y = (iR k).val := congrArg Subtype.val hk.symm
            rw [hy', Equiv.Perm.extendDomain_apply_image]
            simp [τ]
        change Quotient.mk'' (mapPerm τ) = Quotient.mk'' ρ
        have hmap : mapPerm τ = ρ' := by
          simp only [mapPerm, hEq, ρ₀, mul_inv_cancel_left]
        rw [hmap]
        apply Quotient.sound
        exact QuotientGroup.leftRel_apply.mpr ⟨(1, Equiv.swap 0 b), by simp [ρ', mul_assoc]⟩)
    (fun σ _ ↦ by
      induction σ using Quotient.inductionOn with | _ τ
      change (-1 : ℤ) ^ (p + 1) •
          cupSummand μ α (interiorProduct x β)
            (v ∘ finCongr rfl) (Quotient.mk'' τ) =
        cupSummand μ α β (Matrix.vecCons x v) (Quotient.mk'' (mapPerm τ))
      rw [cupSummand_mk, cupSummand_mk]
      have hsign : Equiv.Perm.sign (mapPerm τ) = (-1 : ℤˣ) ^ (p + 1) * Equiv.Perm.sign τ := by
        simp only [mapPerm, map_mul, Equiv.Perm.sign_extendDomain, sC, shiftCycle, sign_shiftCycle]
      rw [hsign, mul_smul]
      have hu : ∀ a : M₃, ((-1 : ℤˣ) ^ (p + 1)) • a = ((-1 : ℤ) ^ (p + 1)) • a := fun a ↦ by
        simp [Units.smul_def, Units.val_pow_eq_pow_val]
      rw [hu]
      congr 1; congr 1
      refine congrArg₂ (fun a b ↦ μ a b) ?_ ?_
      · congr 1; ext i
        change v _ = Matrix.vecCons x v
          (finSumFinEquiv (sC ((τ.extendDomain iR) (iR (Sum.inl i)).val)))
        rw [Equiv.Perm.extendDomain_apply_image, shiftCycle_embSkipInrZero]
        simp
      · simp only [interiorProduct_apply]
        congr 1; ext j; cases j using Fin.cases with
        | zero =>
          have h0 : mapPerm τ (Sum.inr 0) = Sum.inl 0 := by
            change sC (τ.extendDomain iR (Sum.inr 0)) = Sum.inl 0
            rw [Equiv.Perm.extendDomain_apply_not_subtype τ iR (by simp)]
            exact shiftCycle_inr_zero p q
          change x = Matrix.vecCons x v (finSumFinEquiv (mapPerm τ (Sum.inr 0)))
          rw [h0, finSumFinEquiv_apply_left]; rfl
        | succ k =>
          change v _ = Matrix.vecCons x v
            (finSumFinEquiv (sC ((τ.extendDomain iR) (iR (Sum.inr k)).val)))
          rw [Equiv.Perm.extendDomain_apply_image, shiftCycle_embSkipInrZero]
          simp)

omit [LieRingModule L M₁] [LieModule R L M₁] [LieRingModule L M₂] [LieModule R L M₂]
  [LieRingModule L M₃] [LieModule R L M₃] in
/-- Graded derivation rule for interior product:
`ι_x (α ⌣ β) = (ι_x α) ⌣ β + (-1)^(p+1) • (α ⌣ ι_x β)`. -/
theorem interiorProduct_cupProduct (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)
    (p q : ℕ) (x : L) (α : cochain R L M₁ (p + 1)) (β : cochain R L M₂ (q + 1)) :
    interiorProduct x (cupProduct R L μ (p + 1) (q + 1) α β) =
      (cupProduct R L μ p (q + 1) (interiorProduct x α) β).domDomCongr
        (finCongr (by rw [Nat.add_eq]; omega)) +
      (-1 : ℤ) ^ (p + 1) •
        (cupProduct R L μ (p + 1) q α (interiorProduct x β)).domDomCongr
          (finCongr (by rw [Nat.add_eq])) := by
  classical
  ext v
  simp only [interiorProduct_apply, add_apply, smul_apply, AlternatingMap.domDomCongr_apply,
    cupProduct_apply_eq_sum]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (invInlZeroIsLeft (p := p) (q := q))]
  exact congrArg₂ (· + ·)
    (interiorProduct_cupProduct_left μ p q x α β v)
    (interiorProduct_cupProduct_right μ p q x α β v)

/-- Derivation rule for the Lie derivative on cup products:
`L_x (α ⌣ β) = (L_x α) ⌣ β + α ⌣ (L_x β)`. -/
theorem lieDeriv_cupProduct (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (hμ : IsEquivariantPairing L μ)
    (p q : ℕ) (x : L) (α : cochain R L M₁ p) (β : cochain R L M₂ q) :
    lieDeriv x (cupProduct R L μ p q α β) =
      cupProduct R L μ p q (lieDeriv x α) β + cupProduct R L μ p q α (lieDeriv x β) := by
  ext v
  simp only [lieDeriv_apply, add_apply, cupProduct_apply_eq_sum]
  rw [lie_sum, Finset.sum_comm, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  induction σ using Quotient.inductionOn with | _ τ
  simp only [cupSummand_mk, Units.smul_def, lie_zsmul, ← Finset.smul_sum, map_sub,
    LinearMap.sub_apply, hμ x, lieDeriv_apply, ← smul_sub, ← smul_add]
  refine congrArg (fun u : M₃ ↦ ((Equiv.Perm.sign τ : ℤ) : ℤ) • u) ?_
  have hsum :
      ∑ i : Fin (p + q),
          μ (α fun a ↦ Function.update v i ⁅x, v i⁆ (finSumFinEquiv (τ (Sum.inl a))))
            (β fun b ↦ Function.update v i ⁅x, v i⁆ (finSumFinEquiv (τ (Sum.inr b)))) =
        ∑ a : Fin p,
          μ (α (Function.update (fun a' ↦ v (finSumFinEquiv (τ (Sum.inl a'))))
              a ⁅x, v (finSumFinEquiv (τ (Sum.inl a)))⁆))
            (β fun b ↦ v (finSumFinEquiv (τ (Sum.inr b)))) +
        ∑ b : Fin q,
          μ (α fun a ↦ v (finSumFinEquiv (τ (Sum.inl a))))
            (β (Function.update (fun b' ↦ v (finSumFinEquiv (τ (Sum.inr b'))))
              b ⁅x, v (finSumFinEquiv (τ (Sum.inr b)))⁆)) := by
    let e : Fin p ⊕ Fin q ≃ Fin (p + q) := τ.trans finSumFinEquiv
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      refine congrArg₂ (fun x₁ x₂ ↦ μ x₁ x₂) ?_ ?_
      · congr 1; funext a'
        by_cases h : a' = a
        · subst h; simp [e]
        · have hne : finSumFinEquiv (τ (Sum.inl a')) ≠ e (Sum.inl a) := fun heq ↦ h (by
            have := e.injective heq; exact Sum.inl.inj this)
          simp [Function.update_of_ne h, Function.update_of_ne hne]
      · congr 1; funext b'
        have hne : finSumFinEquiv (τ (Sum.inr b')) ≠ e (Sum.inl a) := fun heq ↦ by
          have := e.injective heq; cases this
        simp [Function.update_of_ne hne]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      refine congrArg₂ (fun x₁ x₂ ↦ μ x₁ x₂) ?_ ?_
      · congr 1; funext a'
        have hne : finSumFinEquiv (τ (Sum.inl a')) ≠ e (Sum.inr b) := fun heq ↦ by
          have := e.injective heq; cases this
        simp [Function.update_of_ne hne]
      · congr 1; funext b'
        by_cases h : b' = b
        · subst h; simp [e]
        · have hne : finSumFinEquiv (τ (Sum.inr b')) ≠ e (Sum.inr b) := fun heq ↦ h (by
            have := e.injective heq; exact Sum.inr.inj this)
          simp [Function.update_of_ne h, Function.update_of_ne hne]
  rw [show ∑ i : Fin (p + q),
        μ (α fun a ↦ Function.update v i ⁅x, v i⁆ (finSumFinEquiv (τ (Sum.inl a))))
          (β fun b ↦ Function.update v i ⁅x, v i⁆ (finSumFinEquiv (τ (Sum.inr b)))) =
      ∑ a : Fin p,
        μ (α (Function.update (fun a' ↦ v (finSumFinEquiv (τ (Sum.inl a'))))
            a ⁅x, v (finSumFinEquiv (τ (Sum.inl a)))⁆))
          (β fun b ↦ v (finSumFinEquiv (τ (Sum.inr b)))) +
      ∑ b : Fin q,
        μ (α fun a ↦ v (finSumFinEquiv (τ (Sum.inl a))))
          (β (Function.update (fun b' ↦ v (finSumFinEquiv (τ (Sum.inr b'))))
            b ⁅x, v (finSumFinEquiv (τ (Sum.inr b)))⁆)) from by convert hsum]
  simp only [map_sum, LinearMap.sum_apply]
  abel

private lemma interiorProduct_domDomCongr {M : Type w₁} [AddCommGroup M] [Module R M]
    {a b : ℕ} (hab : a = b) (x : L) (γ : cochain R L M (a + 1)) :
    interiorProduct x (γ.domDomCongr (finCongr (by omega : a + 1 = b + 1))) =
      (interiorProduct x γ).domDomCongr (finCongr hab) := by
  subst hab; ext u; rfl

private lemma ceDifferential_domDomCongr {M : Type w₁} [AddCommGroup M] [Module R M]
    [LieRingModule L M] [LieModule R L M]
    {a b : ℕ} (hab : a = b) (γ : cochain R L M a) :
    ceDifferential R L M b (γ.domDomCongr (finCongr hab)) =
      (ceDifferential R L M a γ).domDomCongr (finCongr (by omega : a + 1 = b + 1)) := by
  subst hab; rfl

private lemma domDomCongr_domDomCongr_finCongr {M : Type w₁} [AddCommGroup M] [Module R M]
    {a b c : ℕ} (h₁ : a = b) (h₂ : b = c) (γ : cochain R L M a) :
    (γ.domDomCongr (finCongr h₁)).domDomCongr (finCongr h₂) =
      γ.domDomCongr (finCongr (h₁.trans h₂)) := by
  subst h₁; subst h₂; rfl

private lemma domDomCongr_finCongr_rfl {M : Type w₁} [AddCommGroup M] [Module R M]
    {a : ℕ} (γ : cochain R L M a) :
    γ.domDomCongr (finCongr rfl) = γ := rfl

private lemma domDomCongr_sub {M : Type w₁} [AddCommGroup M] [Module R M]
    {a b : ℕ} (hab : a = b) (γ₁ γ₂ : cochain R L M a) :
    (γ₁ - γ₂).domDomCongr (finCongr hab) =
      γ₁.domDomCongr (finCongr hab) - γ₂.domDomCongr (finCongr hab) := by
  ext u; rfl

private lemma lieDeriv_domDomCongr {M : Type w₁} [AddCommGroup M] [Module R M]
    [LieRingModule L M] [LieModule R L M]
    {a b : ℕ} (hab : a = b) (x : L) (γ : cochain R L M a) :
    lieDeriv x (γ.domDomCongr (finCongr hab)) =
      (lieDeriv x γ).domDomCongr (finCongr hab) := by
  subst hab; ext u; rfl

/-- Strong-induction helper for `ceDifferential_cupProduct`. -/
private lemma ceDifferential_cupProduct_aux (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)
    (hμ : IsEquivariantPairing L μ) :
    ∀ (n p q : ℕ), p + q = n →
      ∀ (α : cochain R L M₁ p) (β : cochain R L M₂ q),
        ceDifferential R L M₃ (p + q) (cupProduct R L μ p q α β) =
          (cupProduct R L μ (p + 1) q (ceDifferential R L M₁ p α) β).domDomCongr
            (finCongr (by omega)) +
          (-1 : ℤ) ^ p •
            (cupProduct R L μ p (q + 1) α (ceDifferential R L M₂ q β)).domDomCongr
              (finCongr (by omega))
  | 0, 0, 0, _, α, β => by
    apply cochain_ext_interiorProduct
    intro x
    ext v
    have hv : v = Fin.elim0 := Subsingleton.elim _ _
    subst hv
    rw [interiorProduct_ceDifferential_zero, lieDeriv_cupProduct μ hμ 0 0 x α β]
    simp only [map_add, pow_zero, one_smul]
    have h1 := interiorProduct_cupProduct_zero_right μ 0 x (ceDifferential R L M₁ 0 α) β
    have h2 := interiorProduct_cupProduct_zero_left μ 0 x α (ceDifferential R L M₂ 0 β)
    have hrhs1 : interiorProduct x ((cupProduct R L μ 1 0 (ceDifferential R L M₁ 0 α) β).domDomCongr
          (finCongr rfl)) = cupProduct R L μ 0 0 (lieDeriv x α) β := by
      simpa [interiorProduct_ceDifferential_zero] using h1
    have hrhs2 : interiorProduct x ((cupProduct R L μ 0 1 α (ceDifferential R L M₂ 0 β)).domDomCongr
          (finCongr rfl)) = cupProduct R L μ 0 0 α (lieDeriv x β) := by
      simpa [interiorProduct_ceDifferential_zero] using h2
    exact congrFun (congrArg DFunLike.coe (congrArg₂ (· + ·) hrhs1.symm hrhs2.symm)) Fin.elim0
  | 0, _ + 1, _, h, _, _ => by omega
  | 0, 0, _ + 1, h, _, _ => by omega
  | n + 1, 0, q + 1, h, α, β => by
    apply cochain_ext_interiorProduct
    intro x
    have hcartL := interiorProduct_ceDifferential_succ R L M₃ q x
      ((cupProduct R L μ 0 (q + 1) α β).domDomCongr (finCongr (Nat.zero_add (q + 1))))
    have hL : (interiorProduct x (ceDifferential R L M₃ (0 + (q + 1))
          (cupProduct R L μ 0 (q + 1) α β))).domDomCongr (finCongr (Nat.zero_add (q + 1))) =
        (lieDeriv x (cupProduct R L μ 0 (q + 1) α β)).domDomCongr
          (finCongr (Nat.zero_add (q + 1))) -
          ceDifferential R L M₃ q
            ((interiorProduct x (cupProduct R L μ 0 (q + 1) α β)).domDomCongr
              (finCongr (Nat.zero_add q))) := by
      have h1' := interiorProduct_domDomCongr (Nat.zero_add (q + 1)) x
        (ceDifferential R L M₃ (0 + (q + 1)) (cupProduct R L μ 0 (q + 1) α β))
      have h2' := ceDifferential_domDomCongr (Nat.zero_add (q + 1))
        (cupProduct R L μ 0 (q + 1) α β)
      have hlie := lieDeriv_domDomCongr (Nat.zero_add (q + 1)) x (cupProduct R L μ 0 (q + 1) α β)
      rw [← h1', ← h2', ← hlie, ← interiorProduct_domDomCongr (Nat.zero_add q), ← hcartL]
      exact eq_sub_of_add_eq' (by abel)
    have h1 := interiorProduct_cupProduct μ 0 q x (ceDifferential R L M₁ 0 α) β
    have h2 := interiorProduct_cupProduct_zero_left μ (q + 1) x α (ceDifferential R L M₂ (q + 1) β)
    have hι0 := interiorProduct_cupProduct_zero_left μ q x α β
    have hih := ceDifferential_cupProduct_aux μ hμ n 0 q (by omega) α (interiorProduct x β)
    have hd_ι : interiorProduct x (ceDifferential R L M₂ (q + 1) β) =
        lieDeriv x β - ceDifferential R L M₂ q (interiorProduct x β) := by
      rw [← interiorProduct_ceDifferential_succ R L M₂ q x β]; abel
    have hLHS_eq : interiorProduct x (ceDifferential R L M₃ (0 + (q + 1))
          (cupProduct R L μ 0 (q + 1) α β)) =
        lieDeriv x (cupProduct R L μ 0 (q + 1) α β) -
          (ceDifferential R L M₃ q
            ((interiorProduct x (cupProduct R L μ 0 (q + 1) α β)).domDomCongr
              (finCongr (Nat.zero_add q)))).domDomCongr (finCongr (Nat.zero_add (q + 1)).symm) := by
      have := congrArg (fun γ ↦ γ.domDomCongr (finCongr (Nat.zero_add (q + 1)).symm)) hL
      simpa only [domDomCongr_sub, domDomCongr_domDomCongr_finCongr,
        domDomCongr_finCongr_rfl] using this
    rw [hLHS_eq]
    simp only [map_add, pow_zero, one_smul,
      interiorProduct_domDomCongr (by omega : 1 + q = 0 + (q + 1)),
      h1, h2, hι0, ceDifferential_domDomCongr (Nat.zero_add q), hih,
      lieDeriv_cupProduct μ hμ 0 (q + 1) x α β,
      interiorProduct_ceDifferential_zero, hd_ι, map_sub,
      domDomCongr_domDomCongr_finCongr, domDomCongr_finCongr_rfl]
    ext v
    simp only [add_apply, sub_apply, smul_apply, AlternatingMap.domDomCongr_apply,
      Function.comp_def, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
    abel
  | n + 1, p + 1, 0, h, α, β => by
    apply cochain_ext_interiorProduct
    intro x
    have hcartL := interiorProduct_ceDifferential_succ R L M₃ p x (cupProduct R L μ (p + 1) 0 α β)
    have hL : interiorProduct x (ceDifferential R L M₃ (p + 1 + 0)
          (cupProduct R L μ (p + 1) 0 α β)) =
        lieDeriv x (cupProduct R L μ (p + 1) 0 α β) -
          ceDifferential R L M₃ p (interiorProduct x (cupProduct R L μ (p + 1) 0 α β)) := by
      rw [← hcartL]; abel
    have h1 := interiorProduct_cupProduct_zero_right μ (p + 1) x (ceDifferential R L M₁ (p + 1) α) β
    have h2 := interiorProduct_cupProduct μ p 0 x α (ceDifferential R L M₂ 0 β)
    have hι0 := interiorProduct_cupProduct_zero_right μ p x α β
    have hih : ceDifferential R L M₃ p (cupProduct R L μ p 0 (interiorProduct x α) β) =
        (cupProduct R L μ (p + 1) 0 (ceDifferential R L M₁ p (interiorProduct x α)) β).domDomCongr
          (finCongr (by omega)) +
        (-1 : ℤ) ^ p •
          (cupProduct R L μ p (0 + 1) (interiorProduct x α)
            (ceDifferential R L M₂ 0 β)).domDomCongr (finCongr (by omega)) :=
      ceDifferential_cupProduct_aux μ hμ n p 0 (by omega) (interiorProduct x α) β
    have hd_ι : interiorProduct x (ceDifferential R L M₁ (p + 1) α) =
        lieDeriv x α - ceDifferential R L M₁ p (interiorProduct x α) := by
      rw [← interiorProduct_ceDifferential_succ R L M₁ p x α]; abel
    rw [hL, map_add, map_zsmul,
      interiorProduct_domDomCongr (rfl : p + 1 + 0 = p + 1),
      interiorProduct_domDomCongr (rfl : p + 1 = p + 1),
      domDomCongr_finCongr_rfl, domDomCongr_finCongr_rfl,
      h1, h2, hι0, domDomCongr_finCongr_rfl, domDomCongr_finCongr_rfl,
      hih, lieDeriv_cupProduct μ hμ (p + 1) 0 x α β,
      interiorProduct_ceDifferential_zero, hd_ι, map_sub, LinearMap.sub_apply,
      pow_succ, mul_neg_one, neg_smul, smul_add]
    ext v
    simp only [add_apply, sub_apply, neg_apply, smul_apply, AlternatingMap.domDomCongr_apply,
      Function.comp_def, finCongr_apply, Fin.cast_eq_self]
    rcases Nat.even_or_odd p with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hp0 : (-1 : ℤ) ^ (m + m) = 1 := by rw [← two_mul, pow_mul]; norm_num
      simp only [hp0, one_smul, neg_one_smul]; abel
    · have hp0 : (-1 : ℤ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      simp only [hp0, one_smul, neg_one_smul, neg_neg]; abel
  | n + 1, p + 1, q + 1, h, α, β => by
    apply cochain_ext_interiorProduct
    intro x
    have hdeg : p + 1 + (q + 1) = p + q + 2 := by omega
    have hdeg1 : p + 1 + q = p + q + 1 := by omega
    have hcartL := interiorProduct_ceDifferential_succ R L M₃ (p + q + 1) x
      ((cupProduct R L μ (p + 1) (q + 1) α β).domDomCongr (finCongr hdeg))
    have hL : (interiorProduct x (ceDifferential R L M₃ (p + 1 + (q + 1))
          (cupProduct R L μ (p + 1) (q + 1) α β))).domDomCongr (finCongr hdeg) =
        (lieDeriv x (cupProduct R L μ (p + 1) (q + 1) α β)).domDomCongr (finCongr hdeg) -
          ceDifferential R L M₃ (p + q + 1)
            ((interiorProduct x (cupProduct R L μ (p + 1) (q + 1) α β)).domDomCongr
              (finCongr hdeg1)) := by
      rw [← interiorProduct_domDomCongr hdeg, ← ceDifferential_domDomCongr hdeg]
      have hlie := lieDeriv_domDomCongr hdeg x (cupProduct R L μ (p + 1) (q + 1) α β)
      rw [← hlie, ← interiorProduct_domDomCongr hdeg1, ← hcartL]
      exact eq_sub_of_add_eq' (by abel)
    have h1 := interiorProduct_cupProduct μ (p + 1) q x (ceDifferential R L M₁ (p + 1) α) β
    have h2 := interiorProduct_cupProduct μ p (q + 1) x α (ceDifferential R L M₂ (q + 1) β)
    have hι0 := interiorProduct_cupProduct μ p q x α β
    have hih1 := ceDifferential_cupProduct_aux μ hμ n p (q + 1) (by omega) (interiorProduct x α) β
    have hih2 := ceDifferential_cupProduct_aux μ hμ n (p + 1) q (by omega) α (interiorProduct x β)
    have hd_α : interiorProduct x (ceDifferential R L M₁ (p + 1) α) =
        lieDeriv x α - ceDifferential R L M₁ p (interiorProduct x α) := by
      rw [← interiorProduct_ceDifferential_succ R L M₁ p x α]; abel
    have hd_β : interiorProduct x (ceDifferential R L M₂ (q + 1) β) =
        lieDeriv x β - ceDifferential R L M₂ q (interiorProduct x β) := by
      rw [← interiorProduct_ceDifferential_succ R L M₂ q x β]; abel
    have hLHS_eq : interiorProduct x (ceDifferential R L M₃ (p + 1 + (q + 1))
          (cupProduct R L μ (p + 1) (q + 1) α β)) =
        lieDeriv x (cupProduct R L μ (p + 1) (q + 1) α β) -
          (ceDifferential R L M₃ (p + q + 1)
            ((interiorProduct x (cupProduct R L μ (p + 1) (q + 1) α β)).domDomCongr
              (finCongr hdeg1))).domDomCongr (finCongr hdeg.symm) := by
      have := congrArg (fun γ ↦ γ.domDomCongr (finCongr hdeg.symm)) hL
      simpa only [domDomCongr_sub, domDomCongr_domDomCongr_finCongr,
        domDomCongr_finCongr_rfl] using this
    have h1' : interiorProduct x ((cupProduct R L μ (p + 1 + 1) (q + 1)
          (ceDifferential R L M₁ (p + 1) α) β).domDomCongr
            (finCongr (by omega : p + 1 + 1 + (q + 1) = p + 1 + (q + 1) + 1))) =
        (interiorProduct x (cupProduct R L μ (p + 1 + 1) (q + 1)
          (ceDifferential R L M₁ (p + 1) α) β)).domDomCongr
            (finCongr (by omega : p + 1 + 1 + q = p + 1 + (q + 1))) :=
      interiorProduct_domDomCongr (by omega : p + 1 + 1 + q = p + 1 + (q + 1)) x _
    have h2' : interiorProduct x ((cupProduct R L μ (p + 1) (q + 1 + 1) α
          (ceDifferential R L M₂ (q + 1) β)).domDomCongr
            (finCongr (by omega : p + 1 + (q + 1 + 1) = p + 1 + (q + 1) + 1))) =
        (interiorProduct x (cupProduct R L μ (p + 1) (q + 1 + 1) α
          (ceDifferential R L M₂ (q + 1) β))).domDomCongr
            (finCongr (rfl : p + 1 + (q + 1) = p + 1 + (q + 1))) :=
      interiorProduct_domDomCongr (rfl : p + 1 + (q + 1) = p + 1 + (q + 1)) x _
    rw [hLHS_eq, map_add, map_zsmul, h1', h2',
      h1, h2,
      show ceDifferential R L M₃ (p + q + 1)
            ((interiorProduct x (cupProduct R L μ (p + 1) (q + 1) α β)).domDomCongr
              (finCongr hdeg1)) =
          (ceDifferential R L M₃ (p + 1 + q)
            (interiorProduct x (cupProduct R L μ (p + 1) (q + 1) α β))).domDomCongr
            (finCongr (by omega)) from ceDifferential_domDomCongr hdeg1 _,
      hι0, map_add, map_zsmul,
      ceDifferential_domDomCongr (by omega : p + (q + 1) = p + 1 + q),
      ceDifferential_domDomCongr (rfl : p + 1 + q = p + 1 + q),
      hih1, hih2, lieDeriv_cupProduct μ hμ (p + 1) (q + 1) x α β]
    simp only [hd_α, hd_β, map_sub, LinearMap.sub_apply,
      domDomCongr_domDomCongr_finCongr, domDomCongr_finCongr_rfl]
    ext v
    simp only [add_apply, sub_apply, smul_apply, AlternatingMap.domDomCongr_apply,
      Function.comp_def, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
    rcases Nat.even_or_odd p with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hp0 : (-1 : ℤ) ^ (m + m) = 1 := by rw [← two_mul, pow_mul]; norm_num
      have hp1 : (-1 : ℤ) ^ (m + m + 1) = -1 := by rw [pow_succ, hp0]; norm_num
      have hp2 : (-1 : ℤ) ^ (m + m + 1 + 1) = 1 := by rw [pow_succ, hp1]; norm_num
      simp only [hp0, hp1, hp2, one_smul, neg_one_smul, smul_add, smul_neg]
      exact (show ∀ a b c d e f : M₃,
        a + b - ((c + d) + (-e + - -f)) = ((a - c) + e) + (-d + - -(b - f))
        from fun _ _ _ _ _ _ ↦ by abel) _ _ _ _ _ _
    · have hp0 : (-1 : ℤ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      have hp1 : (-1 : ℤ) ^ (2 * m + 1 + 1) = 1 := by rw [pow_succ, hp0]; norm_num
      have hp2 : (-1 : ℤ) ^ (2 * m + 1 + 1 + 1) = -1 := by rw [pow_succ, hp1]; norm_num
      simp only [hp0, hp1, hp2, one_smul, neg_one_smul, smul_add]
      exact (show ∀ a b c d e f : M₃,
        a + b - ((c + -d) + (e + f)) = ((a - c) + -e) + (d + (b - f))
        from fun _ _ _ _ _ _ ↦ by abel) _ _ _ _ _ _

/-- Graded Leibniz rule for the Chevalley–Eilenberg differential:
`d (α ⌣ β) = (d α) ⌣ β + (-1)^p • (α ⌣ d β)`. -/
theorem ceDifferential_cupProduct (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (hμ : IsEquivariantPairing L μ)
    (p q : ℕ) (α : cochain R L M₁ p) (β : cochain R L M₂ q) :
    ceDifferential R L M₃ (p + q) (cupProduct R L μ p q α β) =
      (cupProduct R L μ (p + 1) q (ceDifferential R L M₁ p α) β).domDomCongr
        (finCongr (by omega)) +
      (-1 : ℤ) ^ p •
        (cupProduct R L μ p (q + 1) α (ceDifferential R L M₂ q β)).domDomCongr
          (finCongr (by omega)) :=
  ceDifferential_cupProduct_aux μ hμ (p + q) p q rfl α β

/-- Sign of swapping two contiguous blocks of sizes `p` and `q` in `Fin (p + q)`. -/
private lemma sign_blockSwap (p q : ℕ) :
    Equiv.Perm.sign
      (finSumFinEquiv.symm.trans
        ((Equiv.sumComm (Fin p) (Fin q)).trans
          (finSumFinEquiv.trans (finCongr (Nat.add_comm q p))))) =
      (-1 : ℤˣ) ^ (p * q) := by
  by_cases hpq : p + q = 0
  · have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst hp; subst hq
    have h1 : finSumFinEquiv.symm.trans
        ((Equiv.sumComm (Fin 0) (Fin 0)).trans
          (finSumFinEquiv.trans (finCongr (Nat.add_comm 0 0)))) =
        (1 : Equiv.Perm (Fin 0)) := Equiv.ext fun i ↦ i.elim0
    rw [h1, map_one]; simp
  · have hrot_pow : ∀ (n m : ℕ) (i : Fin n), 0 < n →
        (((finRotate n) ^ m) i).val = (i.val + m) % n := by
      intro n m i hn
      induction m with
      | zero =>
        simp only [pow_zero, Equiv.Perm.coe_one, id_eq, add_zero]
        exact (Nat.mod_eq_of_lt i.isLt).symm
      | succ m ih =>
        cases n with
        | zero => omega
        | succ k =>
          rw [pow_succ', Equiv.Perm.mul_apply, coe_finRotate]
          have hmod : (i.val + (m + 1)) % (k + 1) = ((i.val + m) % (k + 1) + 1) % (k + 1) := by
            rw [← Nat.add_assoc, Nat.mod_add_mod]
          by_cases hlast : (((finRotate (k + 1)) ^ m) i) = Fin.last k
          · rw [ite_eq_left hlast, hmod, ← ih, hlast, Fin.val_last, Nat.mod_self]
          · rw [ite_eq_right hlast, hmod, ← ih]
            have hlt : (((finRotate (k + 1)) ^ m) i).val < k := by
              have h1 := (((finRotate (k + 1)) ^ m) i).isLt
              have h2 : (((finRotate (k + 1)) ^ m) i).val ≠ k := fun heq ↦
                hlast (Fin.ext (by simpa [Fin.val_last] using heq))
              omega
            rw [Nat.mod_eq_of_lt (by omega)]
    have heq :
        finSumFinEquiv.symm.trans
          ((Equiv.sumComm (Fin p) (Fin q)).trans
            (finSumFinEquiv.trans (finCongr (Nat.add_comm q p)))) =
          (finRotate (p + q)) ^ q := by
      ext i
      rw [hrot_pow (p + q) q i (Nat.pos_of_ne_zero hpq)]
      by_cases hi : i.val < p
      · have hsymm : finSumFinEquiv.symm i = Sum.inl ⟨i.val, hi⟩ := by
          apply finSumFinEquiv.injective; ext; simp [finSumFinEquiv_apply_left]
        simp only [Equiv.trans_apply, hsymm, Equiv.sumComm_apply, Sum.swap_inl,
          finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
        rw [Nat.add_comm q i.val, Nat.mod_eq_of_lt (by omega)]
      · have hsymm : finSumFinEquiv.symm i = Sum.inr ⟨i.val - p, by omega⟩ := by
          apply finSumFinEquiv.injective; ext; simp [finSumFinEquiv_apply_right]; omega
        simp only [Equiv.trans_apply, hsymm, Equiv.sumComm_apply, Sum.swap_inr,
          finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
        have : i.val + q = (i.val - p) + (p + q) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [heq, map_pow, sign_finRotate, ← pow_mul]
    have hpar : Even ((p + q - 1) * q + p * q) := by
      have : (p + q - 1) * q + p * q = 2 * (p * q) + q * (q - 1) := by
        cases q with
        | zero => simp
        | succ q' =>
          have : p + (q' + 1) - 1 = p + q' := by omega
          have hsub : q' + 1 - 1 = q' := by omega
          rw [this, hsub]; ring
      rw [this]
      exact (even_two_mul _).add (Nat.even_mul_pred_self q)
    rcases hpar with ⟨k, hk⟩
    have hsq : (-1 : ℤˣ) ^ ((p + q - 1) * q) * (-1 : ℤˣ) ^ (p * q) = 1 := by
      rw [← pow_add, hk, ← two_mul, pow_mul]; simp
    have hinv : ((-1 : ℤˣ) ^ (p * q))⁻¹ = (-1 : ℤˣ) ^ (p * q) := by
      rw [inv_eq_iff_mul_eq_one, ← pow_add, ← two_mul, pow_mul]; simp
    rw [← hinv]
    exact mul_eq_one_iff_eq_inv.mp hsq

/-- Graded-commutativity of the scalar cup product:
`α ⌣ β = (-1)^(p * q) • (β ⌣ α)` (up to `finCongr`). -/
theorem scalarCup_comm (p q : ℕ) (α : cochain R L R p) (β : cochain R L R q) :
    scalarCup R L p q α β =
      (-1 : ℤ) ^ (p * q) •
        (scalarCup R L q p β α).domDomCongr (finCongr (Nat.add_comm q p)) := by
  ext v
  simp only [scalarCup, smul_apply, AlternatingMap.domDomCongr_apply, cupProduct_apply_eq_sum]
  let c : Fin p ⊕ Fin q ≃ Fin q ⊕ Fin p :=
    finSumFinEquiv.trans ((finCongr (Nat.add_comm p q)).trans finSumFinEquiv.symm)
  let s : Fin q ⊕ Fin p ≃ Fin p ⊕ Fin q := Equiv.sumComm (Fin q) (Fin p)
  let mapP : Equiv.Perm (Fin p ⊕ Fin q) → Equiv.Perm (Fin q ⊕ Fin p) :=
    fun τ ↦ s.trans (τ.trans c)
  have hsign : ∀ τ : Equiv.Perm (Fin p ⊕ Fin q),
      Equiv.Perm.sign (mapP τ) = (-1 : ℤˣ) ^ (p * q) * Equiv.Perm.sign τ := fun τ ↦ by
    have h1 : mapP τ = (s.trans c) * (s.symm.permCongr τ) := by
      ext x; simp [mapP, Equiv.permCongr_apply]
    have h2 : Equiv.Perm.sign (s.trans c) = (-1 : ℤˣ) ^ (p * q) := by
      rw [← Equiv.Perm.sign_permCongr (finSumFinEquiv : Fin q ⊕ Fin p ≃ Fin (q + p))]
      have heq : finSumFinEquiv.permCongr (s.trans c) =
          finSumFinEquiv.symm.trans
            ((Equiv.sumComm (Fin q) (Fin p)).trans
              (finSumFinEquiv.trans (finCongr (Nat.add_comm p q)))) := by
        ext i; simp [s, c, Equiv.permCongr_apply]
      rw [heq, sign_blockSwap q p, mul_comm]
    rw [h1, map_mul, h2, Equiv.Perm.sign_permCongr]
  have hrel : ∀ (τ₁ τ₂ : Equiv.Perm (Fin p ⊕ Fin q)),
      Quotient.mk'' (mapP τ₁) =
        (Quotient.mk'' (mapP τ₂) : Equiv.Perm.ModSumCongr (Fin q) (Fin p)) ↔
      Quotient.mk'' τ₁ =
        (Quotient.mk'' τ₂ : Equiv.Perm.ModSumCongr (Fin p) (Fin q)) := fun τ₁ τ₂ ↦ by
    simp only [Quotient.eq'', QuotientGroup.leftRel_apply, MonoidHom.mem_range,
      Equiv.Perm.sumCongrHom_apply]
    constructor
    · rintro ⟨⟨sr, sl⟩, h⟩
      refine ⟨(sl, sr), ?_⟩
      ext x
      have hx := congrArg (fun σ : Equiv.Perm _ ↦ Sum.swap (σ (s.symm x))) h
      change Sum.swap (Sum.map sr sl (s.symm x)) = Sum.swap ((mapP τ₁)⁻¹ (mapP τ₂ (s.symm x))) at hx
      have hl : Sum.swap (Sum.map sr sl (s.symm x)) = Sum.map sl sr x := by
        cases x <;> rfl
      have hr : Sum.swap ((mapP τ₁)⁻¹ (mapP τ₂ (s.symm x))) = (τ₁⁻¹ * τ₂) x := by
        simp [mapP, s]
      exact hl.symm.trans (hx.trans hr)
    · rintro ⟨⟨sl, sr⟩, h⟩
      refine ⟨(sr, sl), ?_⟩
      ext x
      have hx := congrArg (fun σ : Equiv.Perm _ ↦ Sum.swap (σ (s x))) h
      change Sum.swap (Sum.map sl sr (s x)) = Sum.swap ((τ₁⁻¹ * τ₂) (s x)) at hx
      have hl : Sum.swap (Sum.map sl sr (s x)) = Sum.map sr sl x := by
        cases x <;> rfl
      have hr : Sum.swap ((τ₁⁻¹ * τ₂) (s x)) = ((mapP τ₁)⁻¹ * mapP τ₂) x := by
        simp [mapP, s]
      exact hl.symm.trans (hx.trans hr)
  rw [Finset.smul_sum]
  refine Finset.sum_bij
    (fun σ _ ↦ Quotient.liftOn' σ (fun τ ↦ Quotient.mk'' (mapP τ)) fun τ₁ τ₂ H ↦
      (hrel τ₁ τ₂).mpr (Quotient.sound H))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun σ₁ _ σ₂ _ heq ↦ by
      induction σ₁ using Quotient.inductionOn with | _ τ₁
      induction σ₂ using Quotient.inductionOn with | _ τ₂
      exact (hrel τ₁ τ₂).mp heq)
    (fun σ _ ↦ by
      induction σ using Quotient.inductionOn with | _ ρ
      refine ⟨Quotient.mk'' (s.symm.trans (ρ.trans c.symm)), Finset.mem_univ _, ?_⟩
      change Quotient.mk'' (mapP (s.symm.trans (ρ.trans c.symm))) = Quotient.mk'' ρ
      congr 1; ext x; simp [mapP])
    (fun σ _ ↦ by
      induction σ using Quotient.inductionOn with | _ τ
      change cupSummand (LinearMap.mul R R) α β v (Quotient.mk'' τ) =
        (-1 : ℤ) ^ (p * q) •
          cupSummand (LinearMap.mul R R) β α (v ∘ finCongr (Nat.add_comm q p))
            (Quotient.mk'' (mapP τ))
      rw [cupSummand_mk, cupSummand_mk, hsign, mul_smul]
      have hu : ∀ a : R, ((-1 : ℤˣ) ^ (p * q)) • a = ((-1 : ℤ) ^ (p * q)) • a := fun a ↦ by
        simp [Units.smul_def, Units.val_pow_eq_pow_val]
      rw [hu, smul_smul, ← mul_pow, show (-1 : ℤ) * (-1) = 1 by norm_num, one_pow, one_smul]
      congr 1
      simp only [LinearMap.mul_apply', mapP, s, c, Equiv.trans_apply, Equiv.sumComm_apply,
        Function.comp_apply, Equiv.apply_symm_apply]
      rw [mul_comm]
      congr 1)

/-- Subgroup `S_p × S_q × S_r ⊆ S_{((p+q)+r)}` acting on `(Fin p ⊕ Fin q) ⊕ Fin r`. -/
private def H3L (p q r : ℕ) : Subgroup (Equiv.Perm ((Fin p ⊕ Fin q) ⊕ Fin r)) where
  carrier := {ρ | ∃ (sp : Equiv.Perm (Fin p)) (sq : Equiv.Perm (Fin q))
    (sr : Equiv.Perm (Fin r)), ρ = (sp.sumCongr sq).sumCongr sr}
  mul_mem' := by
    rintro _ _ ⟨sp₁, sq₁, sr₁, rfl⟩ ⟨sp₂, sq₂, sr₂, rfl⟩
    exact ⟨sp₁ * sp₂, sq₁ * sq₂, sr₁ * sr₂, by ext x; cases x with
      | inl y => cases y <;> rfl
      | inr z => rfl⟩
  one_mem' := ⟨1, 1, 1, by ext x; cases x with
    | inl y => cases y <;> rfl
    | inr z => rfl⟩
  inv_mem' := by
    rintro _ ⟨sp, sq, sr, rfl⟩
    exact ⟨sp⁻¹, sq⁻¹, sr⁻¹, by ext x; cases x with
      | inl y => cases y <;> rfl
      | inr z => rfl⟩

/-- Subgroup `S_p × S_q × S_r ⊆ S_{(p+(q+r))}` acting on `Fin p ⊕ (Fin q ⊕ Fin r)`. -/
private def H3R (p q r : ℕ) : Subgroup (Equiv.Perm (Fin p ⊕ (Fin q ⊕ Fin r))) where
  carrier := {ρ | ∃ (sp : Equiv.Perm (Fin p)) (sq : Equiv.Perm (Fin q))
    (sr : Equiv.Perm (Fin r)), ρ = sp.sumCongr (sq.sumCongr sr)}
  mul_mem' := by
    rintro _ _ ⟨sp₁, sq₁, sr₁, rfl⟩ ⟨sp₂, sq₂, sr₂, rfl⟩
    exact ⟨sp₁ * sp₂, sq₁ * sq₂, sr₁ * sr₂, by ext x; cases x with
      | inl y => rfl
      | inr z => cases z <;> rfl⟩
  one_mem' := ⟨1, 1, 1, by ext x; cases x with
    | inl y => rfl
    | inr z => cases z <;> rfl⟩
  inv_mem' := by
    rintro _ ⟨sp, sq, sr, rfl⟩
    exact ⟨sp⁻¹, sq⁻¹, sr⁻¹, by ext x; cases x with
      | inl y => rfl
      | inr z => cases z <;> rfl⟩

private lemma permCongr_mul {α β : Type*} (e : α ≃ β) (σ τ : Equiv.Perm α) :
    e.permCongr (σ * τ) = e.permCongr σ * e.permCongr τ := by
  ext x; simp [Equiv.permCongr_apply]

private lemma permCongr_inv {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α) :
    e.permCongr σ⁻¹ = (e.permCongr σ)⁻¹ := by
  ext x
  change e (σ.symm (e.symm x)) = (e.permCongr σ).symm x
  symm; rw [Equiv.symm_apply_eq]; simp [Equiv.permCongr_apply]

private lemma permCongr_symm_cancel {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm β) :
    e.permCongr (e.symm.permCongr σ) = σ := by
  ext x; simp [Equiv.permCongr_apply]

private lemma permCongr_symm_cancel_left {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α) :
    e.symm.permCongr (e.permCongr σ) = σ := by
  ext x; simp [Equiv.permCongr_apply]

/-- Left-associated 3-fold cup summand descending to `Perm / H3L`. -/
private def scalarCupAssocTermL {p q r : ℕ}
    (α : cochain R L R p) (β : cochain R L R q) (γ : cochain R L R r)
    (v : Fin (p + (q + r)) → L) :
    (Equiv.Perm ((Fin p ⊕ Fin q) ⊕ Fin r) ⧸ H3L p q r) → R := fun ρ ↦
  let eL : (Fin p ⊕ Fin q) ⊕ Fin r ≃ Fin (p + q) ⊕ Fin r :=
    finSumFinEquiv.sumCongr (Equiv.refl _)
  Quotient.liftOn' ρ (fun τ ↦ Equiv.Perm.sign τ •
    (α (fun a ↦ v (finCongr (Nat.add_assoc p q r)
          (finSumFinEquiv (eL (τ (Sum.inl (Sum.inl a))))))) *
      β (fun b ↦ v (finCongr (Nat.add_assoc p q r)
          (finSumFinEquiv (eL (τ (Sum.inl (Sum.inr b))))))) *
      γ (fun c ↦ v (finCongr (Nat.add_assoc p q r) (finSumFinEquiv (eL (τ (Sum.inr c))))))))
    fun τ₁ τ₂ H ↦ by
      rw [QuotientGroup.leftRel_apply] at H
      rcases H with ⟨sp, sq, sr, h⟩
      have hτ : τ₂ = τ₁ * ((sp.sumCongr sq).sumCongr sr) := eq_mul_of_inv_mul_eq h
      subst hτ
      simp only [map_mul, Equiv.Perm.sign_sumCongr, mul_smul, Equiv.Perm.coe_mul,
        Function.comp_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr]
      rw [α.map_congr_perm _ sp, β.map_congr_perm _ sq, γ.map_congr_perm _ sr]
      rcases Int.units_eq_one_or (Equiv.Perm.sign sp) with hsp | hsp <;>
        rcases Int.units_eq_one_or (Equiv.Perm.sign sq) with hsq | hsq <;>
        rcases Int.units_eq_one_or (Equiv.Perm.sign sr) with hsr | hsr <;>
        simp [hsp, hsq, hsr, Units.smul_def, zsmul_eq_mul, Function.comp_def]

/-- Right-associated 3-fold cup summand descending to `Perm / H3R`. -/
private def scalarCupAssocTermR {p q r : ℕ}
    (α : cochain R L R p) (β : cochain R L R q) (γ : cochain R L R r)
    (v : Fin (p + (q + r)) → L) :
    (Equiv.Perm (Fin p ⊕ (Fin q ⊕ Fin r)) ⧸ H3R p q r) → R := fun ρ ↦
  let eR : Fin p ⊕ (Fin q ⊕ Fin r) ≃ Fin p ⊕ Fin (q + r) :=
    (Equiv.refl _).sumCongr finSumFinEquiv
  Quotient.liftOn' ρ (fun τ ↦ Equiv.Perm.sign τ •
    (α (fun a ↦ v (finSumFinEquiv (eR (τ (Sum.inl a))))) *
      (β (fun b ↦ v (finSumFinEquiv (eR (τ (Sum.inr (Sum.inl b)))))) *
        γ (fun c ↦ v (finSumFinEquiv (eR (τ (Sum.inr (Sum.inr c)))))))))
    fun τ₁ τ₂ H ↦ by
      rw [QuotientGroup.leftRel_apply] at H
      rcases H with ⟨sp, sq, sr, h⟩
      have hτ : τ₂ = τ₁ * (sp.sumCongr (sq.sumCongr sr)) := eq_mul_of_inv_mul_eq h
      subst hτ
      simp only [map_mul, Equiv.Perm.sign_sumCongr, mul_smul, Equiv.Perm.coe_mul,
        Function.comp_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr]
      rw [α.map_congr_perm _ sp, β.map_congr_perm _ sq, γ.map_congr_perm _ sr]
      rcases Int.units_eq_one_or (Equiv.Perm.sign sp) with hsp | hsp <;>
        rcases Int.units_eq_one_or (Equiv.Perm.sign sq) with hsq | hsq <;>
        rcases Int.units_eq_one_or (Equiv.Perm.sign sr) with hsr | hsr <;>
        simp [hsp, hsq, hsr, Units.smul_def, zsmul_eq_mul, Function.comp_def]

open scoped Classical in
/-- Fiber decomposition of the left-associated cup product sum. -/
private lemma scalarCupAssocLHS {p q r : ℕ}
    (α : cochain R L R p) (β : cochain R L R q) (γ : cochain R L R r)
    (v : Fin (p + (q + r)) → L) :
    ∑ σ₁ : Equiv.Perm.ModSumCongr (Fin (p + q)) (Fin r),
        cupSummand (LinearMap.mul R R) (cupProduct R L (LinearMap.mul R R) p q α β) γ
          (v ∘ finCongr (Nat.add_assoc p q r)) σ₁ =
      ∑ ρ : Equiv.Perm ((Fin p ⊕ Fin q) ⊕ Fin r) ⧸ H3L p q r,
        scalarCupAssocTermL α β γ v ρ := by
  let eL : (Fin p ⊕ Fin q) ⊕ Fin r ≃ Fin (p + q) ⊕ Fin r :=
    finSumFinEquiv.sumCongr (Equiv.refl _)
  let πL : (Equiv.Perm ((Fin p ⊕ Fin q) ⊕ Fin r) ⧸ H3L p q r) →
      Equiv.Perm.ModSumCongr (Fin (p + q)) (Fin r) := fun ρ ↦
    Quotient.liftOn' ρ (fun τ ↦ Quotient.mk'' (eL.permCongr τ)) fun τ₁ τ₂ H ↦ by
      rw [QuotientGroup.leftRel_apply] at H
      rcases H with ⟨sp, sq, sr, h⟩
      apply Quotient.sound
      refine QuotientGroup.leftRel_apply.mpr ⟨(finSumFinEquiv.permCongr (sp.sumCongr sq), sr), ?_⟩
      change (finSumFinEquiv.permCongr (sp.sumCongr sq)).sumCongr sr =
        (eL.permCongr τ₁)⁻¹ * eL.permCongr τ₂
      rw [← permCongr_inv, ← permCongr_mul, h]
      ext x; cases x <;> simp [eL, Equiv.permCongr_apply]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) (g := πL)]
  refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
  induction σ₁ using Quotient.inductionOn with | _ τ₁
  rw [cupSummand_mk, cupProduct_apply_eq_sum, LinearMap.mul_apply', Finset.sum_mul,
    Finset.smul_sum]
  symm
  refine Finset.sum_bij
    (fun σ₂ _ ↦ Quotient.liftOn' σ₂ (fun τ₂ ↦
      Quotient.mk'' ((eL.symm.permCongr τ₁) * (τ₂.sumCongr 1))) fun τ₂ τ₂' H ↦ by
        rw [QuotientGroup.leftRel_apply] at H
        rcases H with ⟨⟨sp, sq⟩, h⟩
        apply Quotient.sound
        refine QuotientGroup.leftRel_apply.mpr ⟨sp, sq, 1, ?_⟩
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
        ext x; cases x with
        | inl y =>
          have hy := congrArg (fun σ : Equiv.Perm _ ↦ σ y) h
          exact (congrArg Sum.inl hy).symm
        | inr z => rfl)
    (fun σ₂ _ ↦ by
      induction σ₂ using Quotient.inductionOn with | _ τ₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, πL, Quotient.liftOn'_mk'']
      apply Quotient.sound
      refine QuotientGroup.leftRel_apply.mpr ⟨(finSumFinEquiv.permCongr τ₂⁻¹, 1), ?_⟩
      change (finSumFinEquiv.permCongr τ₂⁻¹).sumCongr 1 =
        (eL.permCongr (eL.symm.permCongr τ₁ * τ₂.sumCongr 1))⁻¹ * τ₁
      rw [permCongr_mul, permCongr_symm_cancel]
      simp only [mul_inv_rev, mul_assoc]
      rw [← permCongr_inv]
      ext x; cases x <;> simp [eL, Equiv.permCongr_apply, Equiv.Perm.inv_def]
      rfl)
    (fun σ₂ _ σ₂' _ heq ↦ by
      induction σ₂ using Quotient.inductionOn with | _ τ₂
      induction σ₂' using Quotient.inductionOn with | _ τ₂'
      have h' : (eL.symm.permCongr τ₁ * τ₂.sumCongr 1)⁻¹ *
          (eL.symm.permCongr τ₁ * τ₂'.sumCongr 1) ∈ H3L p q r :=
        QuotientGroup.leftRel_apply.mp (Quotient.exact heq)
      rcases h' with ⟨sp, sq, sr, h⟩
      apply Quotient.sound
      refine QuotientGroup.leftRel_apply.mpr ⟨(sp, sq), ?_⟩
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left] at h
      ext x
      have hx := congrArg (fun σ : Equiv.Perm _ ↦ σ (Sum.inl x)) h
      exact Sum.inl.inj hx.symm)
    (fun ρ hρ ↦ by
      induction ρ using Quotient.inductionOn with | _ τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, πL, Quotient.liftOn'_mk''] at hρ
      have hrel : (eL.permCongr τ)⁻¹ * τ₁ ∈
          (Equiv.Perm.sumCongrHom (Fin (p + q)) (Fin r)).range :=
        QuotientGroup.leftRel_apply.mp (Quotient.exact hρ)
      rcases hrel with ⟨⟨sl, sr⟩, h⟩
      let τ₂ : Equiv.Perm (Fin p ⊕ Fin q) := finSumFinEquiv.symm.permCongr sl⁻¹
      refine ⟨Quotient.mk'' τ₂, Finset.mem_univ _, ?_⟩
      apply Quotient.sound
      refine QuotientGroup.leftRel_apply.mpr ⟨1, 1, sr⁻¹, ?_⟩
      have h' : eL.symm.permCongr (sl.sumCongr sr) =
          eL.symm.permCongr ((eL.permCongr τ)⁻¹ * τ₁) := congrArg eL.symm.permCongr h
      rw [permCongr_mul, permCongr_inv, permCongr_symm_cancel_left eL τ] at h'
      change (eL.symm.permCongr τ₁ * τ₂.sumCongr 1)⁻¹ * τ =
        ((1 : Equiv.Perm (Fin p)).sumCongr (1 : Equiv.Perm (Fin q))).sumCongr sr⁻¹
      have h1 : τ⁻¹ * eL.symm.permCongr τ₁ = τ₂⁻¹.sumCongr sr := by
        convert h'.symm using 1
        ext x; cases x with
        | inl y => simp [eL, τ₂, permCongr_inv, Equiv.permCongr_apply]
        | inr z => simp [eL, Equiv.permCongr_apply]
      have h2 : eL.symm.permCongr τ₁ = τ * (τ₂⁻¹.sumCongr sr) :=
        eq_mul_of_inv_mul_eq h1
      rw [h2, mul_assoc, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, mul_inv_rev]
      ext x; cases x with
      | inl y =>
        rw [Equiv.Perm.mul_apply]
        simp [Equiv.Perm.inv_def]
      | inr z =>
        rw [Equiv.Perm.mul_apply]
        change (τ₂.sumCongr (1 : Equiv.Perm (Fin r)))⁻¹
          ((τ₂⁻¹.sumCongr sr)⁻¹ (Sum.inr z)) = Sum.inr (sr⁻¹ z)
        simp [Equiv.Perm.inv_def]; rfl)
    (fun σ₂ _ ↦ by
      induction σ₂ using Quotient.inductionOn with | _ τ₂
      simp only [Quotient.liftOn'_mk'', scalarCupAssocTermL, cupSummand_mk, map_mul,
        Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_one, mul_one,
        LinearMap.mul_apply', Units.smul_def, zsmul_eq_mul, Units.val_mul, Int.cast_mul,
        Function.comp_apply, Equiv.Perm.coe_mul, Equiv.Perm.sumCongr_apply,
        Equiv.Perm.one_apply, Sum.map_inl, Sum.map_inr]
      have hcomp : ∀ x, eL ((eL.symm.permCongr τ₁) x) = τ₁ (eL x) := fun x ↦ by
        simp [Equiv.permCongr_apply]
      simp only [hcomp, eL, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply]
      ring)

open scoped Classical in
/-- Fiber decomposition of the right-associated cup product sum. -/
private lemma scalarCupAssocRHS {p q r : ℕ}
    (α : cochain R L R p) (β : cochain R L R q) (γ : cochain R L R r)
    (v : Fin (p + (q + r)) → L) :
    ∑ σ₁ : Equiv.Perm.ModSumCongr (Fin p) (Fin (q + r)),
        cupSummand (LinearMap.mul R R) α (cupProduct R L (LinearMap.mul R R) q r β γ) v σ₁ =
      ∑ ρ : Equiv.Perm (Fin p ⊕ (Fin q ⊕ Fin r)) ⧸ H3R p q r,
        scalarCupAssocTermR α β γ v ρ := by
  let eR : Fin p ⊕ (Fin q ⊕ Fin r) ≃ Fin p ⊕ Fin (q + r) :=
    (Equiv.refl _).sumCongr finSumFinEquiv
  let πR : (Equiv.Perm (Fin p ⊕ (Fin q ⊕ Fin r)) ⧸ H3R p q r) →
      Equiv.Perm.ModSumCongr (Fin p) (Fin (q + r)) := fun ρ ↦
    Quotient.liftOn' ρ (fun τ ↦ Quotient.mk'' (eR.permCongr τ)) fun τ₁ τ₂ H ↦ by
      rw [QuotientGroup.leftRel_apply] at H
      rcases H with ⟨sp, sq, sr, h⟩
      apply Quotient.sound
      refine QuotientGroup.leftRel_apply.mpr ⟨(sp, finSumFinEquiv.permCongr (sq.sumCongr sr)), ?_⟩
      change sp.sumCongr (finSumFinEquiv.permCongr (sq.sumCongr sr)) =
        (eR.permCongr τ₁)⁻¹ * eR.permCongr τ₂
      rw [← permCongr_inv, ← permCongr_mul, h]
      ext x; cases x <;> simp [eR, Equiv.permCongr_apply]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) (g := πR)]
  refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
  induction σ₁ using Quotient.inductionOn with | _ τ₁
  rw [cupSummand_mk, cupProduct_apply_eq_sum, LinearMap.mul_apply', Finset.mul_sum,
    Finset.smul_sum]
  symm
  refine Finset.sum_bij
    (fun σ₂ _ ↦ Quotient.liftOn' σ₂ (fun τ₂ ↦
      Quotient.mk'' ((eR.symm.permCongr τ₁) * ((1 : Equiv.Perm (Fin p)).sumCongr τ₂)))
      fun τ₂ τ₂' H ↦ by
        rw [QuotientGroup.leftRel_apply] at H
        rcases H with ⟨⟨sq, sr⟩, h⟩
        apply Quotient.sound
        refine QuotientGroup.leftRel_apply.mpr ⟨1, sq, sr, ?_⟩
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
        ext x; cases x with
        | inl a => rfl
        | inr y =>
          have hy := congrArg (fun σ : Equiv.Perm _ ↦ σ y) h
          exact (congrArg Sum.inr hy).symm)
    (fun σ₂ _ ↦ by
      induction σ₂ using Quotient.inductionOn with | _ τ₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, πR, Quotient.liftOn'_mk'']
      apply Quotient.sound
      refine QuotientGroup.leftRel_apply.mpr ⟨(1, finSumFinEquiv.permCongr τ₂⁻¹), ?_⟩
      change (Equiv.Perm.sumCongr (1 : Equiv.Perm (Fin p)) (finSumFinEquiv.permCongr τ₂⁻¹)) =
        (eR.permCongr (eR.symm.permCongr τ₁ *
          Equiv.Perm.sumCongr (1 : Equiv.Perm (Fin p)) τ₂))⁻¹ * τ₁
      rw [permCongr_mul, permCongr_symm_cancel]
      simp only [mul_inv_rev, mul_assoc]
      rw [← permCongr_inv]
      ext x; cases x <;> simp [eR, Equiv.permCongr_apply, Equiv.Perm.inv_def]
      rfl)
    (fun σ₂ _ σ₂' _ heq ↦ by
      induction σ₂ using Quotient.inductionOn with | _ τ₂
      induction σ₂' using Quotient.inductionOn with | _ τ₂'
      have h' : (eR.symm.permCongr τ₁ * Equiv.Perm.sumCongr (1 : Equiv.Perm (Fin p)) τ₂)⁻¹ *
          (eR.symm.permCongr τ₁ * Equiv.Perm.sumCongr (1 : Equiv.Perm (Fin p)) τ₂') ∈ H3R p q r :=
        QuotientGroup.leftRel_apply.mp (Quotient.exact heq)
      rcases h' with ⟨sp, sq, sr, h⟩
      apply Quotient.sound
      refine QuotientGroup.leftRel_apply.mpr ⟨(sq, sr), ?_⟩
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left] at h
      ext x
      have hx := congrArg (fun σ : Equiv.Perm _ ↦ σ (Sum.inr x)) h
      exact Sum.inr.inj hx.symm)
    (fun ρ hρ ↦ by
      induction ρ using Quotient.inductionOn with | _ τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, πR, Quotient.liftOn'_mk''] at hρ
      have hrel : (eR.permCongr τ)⁻¹ * τ₁ ∈
          (Equiv.Perm.sumCongrHom (Fin p) (Fin (q + r))).range :=
        QuotientGroup.leftRel_apply.mp (Quotient.exact hρ)
      rcases hrel with ⟨⟨sp, sr⟩, h⟩
      let τ₂ : Equiv.Perm (Fin q ⊕ Fin r) := finSumFinEquiv.symm.permCongr sr⁻¹
      refine ⟨Quotient.mk'' τ₂, Finset.mem_univ _, ?_⟩
      apply Quotient.sound
      refine QuotientGroup.leftRel_apply.mpr ⟨sp⁻¹, 1, 1, ?_⟩
      have h' : eR.symm.permCongr (sp.sumCongr sr) =
          eR.symm.permCongr ((eR.permCongr τ)⁻¹ * τ₁) := congrArg eR.symm.permCongr h
      rw [permCongr_mul, permCongr_inv, permCongr_symm_cancel_left eR τ] at h'
      change (eR.symm.permCongr τ₁ * Equiv.Perm.sumCongr (1 : Equiv.Perm (Fin p)) τ₂)⁻¹ * τ =
        sp⁻¹.sumCongr ((1 : Equiv.Perm (Fin q)).sumCongr (1 : Equiv.Perm (Fin r)))
      have h1 : τ⁻¹ * eR.symm.permCongr τ₁ = sp.sumCongr τ₂⁻¹ := by
        convert h'.symm using 1
        ext x; cases x with
        | inl a => simp [eR, Equiv.permCongr_apply]
        | inr y => simp [eR, τ₂, permCongr_inv, Equiv.permCongr_apply]
      have h2 : eR.symm.permCongr τ₁ = τ * (sp.sumCongr τ₂⁻¹) :=
        eq_mul_of_inv_mul_eq h1
      rw [h2, mul_assoc, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, mul_inv_rev]
      ext x; cases x with
      | inl a =>
        rw [Equiv.Perm.mul_apply]
        change (Equiv.Perm.sumCongr (1 : Equiv.Perm (Fin p)) τ₂)⁻¹
          ((sp.sumCongr τ₂⁻¹)⁻¹ (Sum.inl a)) = Sum.inl (sp⁻¹ a)
        simp [Equiv.Perm.inv_def]; rfl
      | inr y =>
        rw [Equiv.Perm.mul_apply]
        simp [Equiv.Perm.inv_def])
    (fun σ₂ _ ↦ by
      induction σ₂ using Quotient.inductionOn with | _ τ₂
      simp only [Quotient.liftOn'_mk'', scalarCupAssocTermR, cupSummand_mk, map_mul,
        Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_one, one_mul,
        LinearMap.mul_apply', Units.smul_def, zsmul_eq_mul, Units.val_mul, Int.cast_mul,
        Function.comp_apply, Equiv.Perm.coe_mul, Equiv.Perm.sumCongr_apply,
        Equiv.Perm.one_apply, Sum.map_inl, Sum.map_inr]
      have hcomp : ∀ x, eR ((eR.symm.permCongr τ₁) x) = τ₁ (eR x) := fun x ↦ by
        simp [Equiv.permCongr_apply]
      simp only [hcomp, eR, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply]
      ring)

/-- Associativity of the scalar cup product (up to `finCongr`). -/
theorem scalarCup_assoc (p q r : ℕ)
    (α : cochain R L R p) (β : cochain R L R q) (γ : cochain R L R r) :
    (scalarCup R L (p + q) r (scalarCup R L p q α β) γ).domDomCongr
      (finCongr (Nat.add_assoc p q r)) =
      scalarCup R L p (q + r) α (scalarCup R L q r β γ) := by
  classical
  ext v
  simp only [scalarCup, AlternatingMap.domDomCongr_apply, cupProduct_apply_eq_sum]
  rw [scalarCupAssocLHS α β γ v, scalarCupAssocRHS α β γ v]
  let eL : (Fin p ⊕ Fin q) ⊕ Fin r ≃ Fin (p + q) ⊕ Fin r :=
    finSumFinEquiv.sumCongr (Equiv.refl _)
  let eR : Fin p ⊕ (Fin q ⊕ Fin r) ≃ Fin p ⊕ Fin (q + r) :=
    (Equiv.refl _).sumCongr finSumFinEquiv
  let eAssoc : (Fin p ⊕ Fin q) ⊕ Fin r ≃ Fin p ⊕ (Fin q ⊕ Fin r) :=
    Equiv.sumAssoc (Fin p) (Fin q) (Fin r)
  refine Finset.sum_bij
    (fun ρ _ ↦ Quotient.liftOn' ρ (fun τ ↦ Quotient.mk'' (eAssoc.permCongr τ)) fun τ₁ τ₂ H ↦ by
      rw [QuotientGroup.leftRel_apply] at H
      rcases H with ⟨sp, sq, sr, h⟩
      apply Quotient.sound
      refine QuotientGroup.leftRel_apply.mpr ⟨sp, sq, sr, ?_⟩
      change (eAssoc.permCongr τ₁)⁻¹ * eAssoc.permCongr τ₂ = sp.sumCongr (sq.sumCongr sr)
      rw [← permCongr_inv, ← permCongr_mul, h]
      ext x; cases x with
      | inl a => rfl
      | inr y => cases y <;> rfl)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun ρ₁ _ ρ₂ _ heq ↦ by
      induction ρ₁ using Quotient.inductionOn with | _ τ₁
      induction ρ₂ using Quotient.inductionOn with | _ τ₂
      have h' : (eAssoc.permCongr τ₁)⁻¹ * eAssoc.permCongr τ₂ ∈ H3R p q r :=
        QuotientGroup.leftRel_apply.mp (Quotient.exact heq)
      rcases h' with ⟨sp, sq, sr, h⟩
      apply Quotient.sound
      refine QuotientGroup.leftRel_apply.mpr ⟨sp, sq, sr, ?_⟩
      have h1 := congrArg eAssoc.symm.permCongr h
      rw [permCongr_mul, permCongr_inv, permCongr_symm_cancel_left eAssoc τ₁,
        permCongr_symm_cancel_left eAssoc τ₂] at h1
      change τ₁⁻¹ * τ₂ = (sp.sumCongr sq).sumCongr sr
      convert h1 using 1
      ext x; cases x with
      | inl y => cases y <;> rfl
      | inr c => rfl)
    (fun ρ _ ↦ by
      induction ρ using Quotient.inductionOn with | _ τ
      refine ⟨Quotient.mk'' (eAssoc.symm.permCongr τ), Finset.mem_univ _, ?_⟩
      change Quotient.mk'' (eAssoc.permCongr (eAssoc.symm.permCongr τ)) = Quotient.mk'' τ
      rw [permCongr_symm_cancel])
    (fun ρ _ ↦ by
      induction ρ using Quotient.inductionOn with | _ τ
      simp only [scalarCupAssocTermL, scalarCupAssocTermR, Quotient.liftOn'_mk'',
        Equiv.Perm.sign_permCongr]
      have heq_pos : ∀ x : (Fin p ⊕ Fin q) ⊕ Fin r,
          finCongr (Nat.add_assoc p q r) (finSumFinEquiv (eL x)) =
            finSumFinEquiv (eR (eAssoc x)) := fun x ↦ by
        ext; cases x with
        | inl y => cases y <;> simp [eL, eR, eAssoc, finSumFinEquiv_apply_left,
            finSumFinEquiv_apply_right]
        | inr c => simp [eL, eR, eAssoc, finSumFinEquiv_apply_right]; omega
      dsimp only [eL, eR, eAssoc] at heq_pos
      simp only [Equiv.permCongr_apply, eAssoc, Equiv.sumAssoc_symm_apply_inl,
        Equiv.sumAssoc_symm_apply_inr_inl, Equiv.sumAssoc_symm_apply_inr_inr, heq_pos]
      rw [mul_assoc])

end CupProduct

end LieModule.Cohomology
