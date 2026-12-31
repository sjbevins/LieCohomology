/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.AltFinrank
public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.CohomologyRing
public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.KunnethEngine
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Künneth formula for finite-dimensional Lie algebra cohomology

Proves the Künneth formula for Chevalley–Eilenberg cohomology with trivial scalar coefficients
over an arbitrary field `k`:
`dim_k H^n(L₁ × L₂, k) = ∑_{p=0}^n dim_k H^p(L₁, k) * dim_k H^{n-p}(L₂, k)`.

## Main results

* `LieModule.Cohomology.prodTensorMap`: chain map
  `(C•(L₁, k) ⊗ C•(L₂, k))_m →ₗ[k] C^m(L₁ × L₂, k)`.
* `LieModule.Cohomology.prodTensorMap_comm_d`: chain-map compatibility with `ceDifferential`.
* `LieModule.Cohomology.prodTensorMap_bijective`: bijectivity for finite-dimensional `L₁, L₂`.
* `LieModule.Cohomology.finrank_ceCohomology_prod`: Künneth formula for `H^n(L₁ × L₂, k)`.
-/

@[expose] public section

universe u

namespace LieModule.Cohomology

open scoped TensorProduct

section LieProductKunneth

variable {k : Type u} [Field k]

/-- Pullback along a Lie algebra homomorphism commutes with `ceDifferential` for trivial `k`. -/
private lemma ceDifferential_comp_lieHom {L₁ L₂ : Type u} [LieRing L₁] [LieAlgebra k L₁]
    [LieRing L₂] [LieAlgebra k L₂]
    [LieRingModule L₁ k] [LieModule k L₁ k] [LieModule.IsTrivial L₁ k]
    [LieRingModule L₂ k] [LieModule k L₂ k] [LieModule.IsTrivial L₂ k]
    (f : L₁ →ₗ⁅k⁆ L₂) (p : ℕ) (α : cochain k L₂ k p) :
    ceDifferential k L₁ k p (α.compLinearMap f.toLinearMap) =
      (ceDifferential k L₂ k p α).compLinearMap f.toLinearMap := by
  ext v
  cases p with
  | zero => simp [ceDifferential_zero_apply, trivial_lie_zero]
  | succ m =>
    simp only [ceDifferential_succ_apply_of_isTrivial, AlternatingMap.compLinearMap_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    congr 2; funext j; cases j using Fin.cases with
    | zero => exact f.map_lie (v q.val.1) (v q.val.2)
    | succ l => rfl

/-- Product-Lie-algebra cup map `(α, β) ↦ fst* α ⌣ snd* β`. -/
def prodCupPair {L₁ L₂ : Type u} [LieRing L₁] [LieAlgebra k L₁]
    [LieRing L₂] [LieAlgebra k L₂]
    (p q : ℕ) :
    cochain k L₁ k p →ₗ[k] cochain k L₂ k q →ₗ[k] cochain k (L₁ × L₂) k (p + q) where
  toFun α :=
    { toFun := fun β ↦
        scalarCup k (L₁ × L₂) p q
          (α.compLinearMap (LinearMap.fst k L₁ L₂))
          (β.compLinearMap (LinearMap.snd k L₁ L₂))
      map_add' := fun β₁ β₂ ↦ by
        rw [show (β₁ + β₂).compLinearMap (LinearMap.snd k L₁ L₂) =
          β₁.compLinearMap (LinearMap.snd k L₁ L₂) + β₂.compLinearMap (LinearMap.snd k L₁ L₂)
          from by ext v; rfl, map_add]
      map_smul' := fun r β ↦ by
        rw [show (r • β).compLinearMap (LinearMap.snd k L₁ L₂) =
          r • β.compLinearMap (LinearMap.snd k L₁ L₂) from by ext v; rfl, map_smul]; rfl }
  map_add' α₁ α₂ := by
    ext β v
    have h : (α₁ + α₂).compLinearMap (LinearMap.fst k L₁ L₂) =
        α₁.compLinearMap (LinearMap.fst k L₁ L₂) + α₂.compLinearMap (LinearMap.fst k L₁ L₂) := by
      ext w; rfl
    change scalarCup k (L₁ × L₂) p q ((α₁ + α₂).compLinearMap _) _ v = _
    rw [h, map_add, LinearMap.add_apply, add_apply]
    rfl
  map_smul' r α := by
    ext β v
    have h : (r • α).compLinearMap (LinearMap.fst k L₁ L₂) =
        r • α.compLinearMap (LinearMap.fst k L₁ L₂) := by ext w; rfl
    change scalarCup k (L₁ × L₂) p q ((r • α).compLinearMap _) _ v = _
    rw [h, map_smul, LinearMap.smul_apply, smul_apply]
    rfl

/-- Total-degree chain map `(C•(L₁, k) ⊗ C•(L₂, k))_m →ₗ[k] C^m(L₁ × L₂, k)`. -/
def prodTensorMap {L₁ L₂ : Type u} [LieRing L₁] [LieAlgebra k L₁]
    [LieRing L₂] [LieAlgebra k L₂]
    (m : ℕ) :
    (∀ p : Fin (m + 1), cochain k L₁ k p.val ⊗[k] cochain k L₂ k (m - p.val)) →ₗ[k]
      cochain k (L₁ × L₂) k m where
  toFun t := ∑ p : Fin (m + 1),
    (TensorProduct.lift (prodCupPair p.val (m - p.val)) (t p)).domDomCongr
      (finCongr (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp p.isLt)))
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ext v
    simp only [add_apply, AlternatingMap.domDomCongr_apply, Pi.add_apply, map_add]
  map_smul' r x := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ext v
    simp only [smul_apply, AlternatingMap.domDomCongr_apply, Pi.smul_apply, map_smul]
    rfl

/-- Single-summand chain-map compatibility for `prodTensorMap`. -/
private lemma prodTensorMap_comm_d_single {L₁ L₂ : Type u} [LieRing L₁] [LieAlgebra k L₁]
    [LieRing L₂] [LieAlgebra k L₂]
    [LieRingModule L₁ k] [LieModule k L₁ k] [LieModule.IsTrivial L₁ k]
    [LieRingModule L₂ k] [LieModule k L₂ k] [LieModule.IsTrivial L₂ k]
    [LieRingModule (L₁ × L₂) k] [LieModule k (L₁ × L₂) k] [LieModule.IsTrivial (L₁ × L₂) k]
    (m : ℕ) (p : Fin (m + 1)) (z : cochain k L₁ k p.val ⊗[k] cochain k L₂ k (m - p.val)) :
    ceDifferential k (L₁ × L₂) k m
      ((TensorProduct.lift (prodCupPair p.val (m - p.val)) z).domDomCongr
        (finCongr (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp p.isLt)))) =
    prodTensorMap (m + 1)
      (tensorDiff (ceDifferential k L₁ k) (ceDifferential k L₂ k) m (Pi.single p z)) := by
  let fstH : L₁ × L₂ →ₗ⁅k⁆ L₁ := LieHom.fst k L₁ L₂
  let sndH : L₁ × L₂ →ₗ⁅k⁆ L₂ := LieHom.snd k L₁ L₂
  refine TensorProduct.inductionOn z (fun α β ↦ ?_) (fun x y hx hy ↦ by
      have hp : (Pi.single p (x + y) : ∀ q : Fin (m + 1),
          cochain k L₁ k q.val ⊗[k] cochain k L₂ k (m - q.val)) =
          Pi.single p x + Pi.single p y := by
        funext q; by_cases hq : q = p
        · subst hq
          exact (Pi.single_eq_same (M := fun r : Fin (m + 1) ↦
            cochain k L₁ k r.val ⊗[k] cochain k L₂ k (m - r.val)) q (x + y)).trans (by
            rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_same])
        · simp [hq]
      rw [hp, map_add (tensorDiff _ _ _), map_add (prodTensorMap (m + 1))]
      have hdom : ((TensorProduct.lift (prodCupPair p.val (m - p.val)) (x + y)).domDomCongr
          (finCongr (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp p.isLt)))) =
        (TensorProduct.lift (prodCupPair p.val (m - p.val)) x).domDomCongr
          (finCongr (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp p.isLt))) +
        (TensorProduct.lift (prodCupPair p.val (m - p.val)) y).domDomCongr
          (finCongr (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp p.isLt))) := by
        ext v; simp [AlternatingMap.domDomCongr_apply, map_add]
      rw [hdom, map_add, hx, hy])
  rw [TensorProduct.lift.tmul]
  have hleib := ceDifferential_cupProduct (R := k) (L := L₁ × L₂) (LinearMap.mul k k)
    (mul_isEquivariantPairing k (L₁ × L₂)) p.val (m - p.val)
    (α.compLinearMap fstH.toLinearMap) (β.compLinearMap sndH.toLinearMap)
  have hdf : ceDifferential k (L₁ × L₂) k p.val (α.compLinearMap fstH.toLinearMap) =
      (ceDifferential k L₁ k p.val α).compLinearMap fstH.toLinearMap :=
    ceDifferential_comp_lieHom fstH p.val α
  have hds : ceDifferential k (L₁ × L₂) k (m - p.val) (β.compLinearMap sndH.toLinearMap) =
      (ceDifferential k L₂ k (m - p.val) β).compLinearMap sndH.toLinearMap :=
    ceDifferential_comp_lieHom sndH (m - p.val) β
  rw [hdf, hds] at hleib
  let r₁ : Fin (m + 2) := ⟨p.val + 1, by omega⟩
  let r₂ : Fin (m + 2) := ⟨p.val, by omega⟩
  have hrne : r₁ ≠ r₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [r₁, r₂] at this; omega
  have hrhs : prodTensorMap (m + 1)
        (tensorDiff (ceDifferential k L₁ k) (ceDifferential k L₂ k) m
          (Pi.single p (α ⊗ₜ[k] β))) =
      (prodCupPair (p.val + 1) (m - p.val) (ceDifferential k L₁ k p.val α) β).domDomCongr
        (finCongr (by omega : p.val + 1 + (m - p.val) = m + 1)) +
      (-1 : k) ^ p.val •
        (prodCupPair p.val (m - p.val + 1) α (ceDifferential k L₂ k (m - p.val) β)).domDomCongr
          (finCongr (by omega : p.val + (m - p.val + 1) = m + 1)) := by
    dsimp only [prodTensorMap, LinearMap.coe_mk, AddHom.coe_mk]
    let sp : ∀ q : Fin (m + 1), cochain k L₁ k q.val ⊗[k] cochain k L₂ k (m - q.val) :=
      Pi.single p (α ⊗ₜ[k] β)
    have hterm : ∀ r : Fin (m + 2),
        (TensorProduct.lift (prodCupPair r.val (m + 1 - r.val))
          (tensorDiff (ceDifferential k L₁ k) (ceDifferential k L₂ k) m
            sp r)).domDomCongr
          (finCongr (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp r.isLt))) =
        if r = r₁ then
          (prodCupPair (p.val + 1) (m - p.val) (ceDifferential k L₁ k p.val α) β).domDomCongr
            (finCongr (by omega : p.val + 1 + (m - p.val) = m + 1))
        else if r = r₂ then
          (-1 : k) ^ p.val •
            (prodCupPair p.val (m - p.val + 1) α
              (ceDifferential k L₂ k (m - p.val) β)).domDomCongr
              (finCongr (by omega : p.val + (m - p.val + 1) = m + 1))
        else 0 := fun r ↦ by
      dsimp only [tensorDiff, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases h1 : r = r₁
      · subst h1
        have hpos : 0 < r₁.val := Nat.succ_pos p.val
        have hpi1 : sp ⟨r₁.val - 1, by omega⟩ = α ⊗ₜ[k] β := by
          change sp p = α ⊗ₜ[k] β
          exact Pi.single_eq_same (M := fun q : Fin (m + 1) ↦
            cochain k L₁ k q.val ⊗[k] cochain k L₂ k (m - q.val)) p (α ⊗ₜ[k] β)
        have hpi2 : (if h : r₁.val ≤ m then (-1 : k) ^ r₁.val •
            tcast (k := k) rfl (by omega : m - r₁.val + 1 = m + 1 - r₁.val)
              (TensorProduct.map LinearMap.id (ceDifferential k L₂ k (m - r₁.val))
                (sp ⟨r₁.val, by omega⟩))
            else (0 : cochain k L₁ k r₁.val ⊗[k] cochain k L₂ k (m + 1 - r₁.val))) = 0 := by
          split_ifs with h
          · have hne : (⟨r₁.val, by omega⟩ : Fin (m + 1)) ≠ p := fun he ↦ by
              have := congrArg Fin.val he; dsimp [r₁] at this; omega
            rw [show sp ⟨r₁.val, by omega⟩ = 0 from Pi.single_eq_of_ne hne _,
              map_zero, map_zero, smul_zero]
          · rfl
        rw [ite_eq_left rfl, dite_eq_left hpos, hpi2, add_zero, hpi1]
        ext v
        have hcast : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
            (x : cochain k L₁ k a₁ ⊗[k] cochain k L₂ k b₁)
            (he : a₂ + b₂ = m + 1),
            (TensorProduct.lift (prodCupPair a₂ b₂) (tcast (k := k) ha hb x)).domDomCongr
              (finCongr he) v =
            (TensorProduct.lift (prodCupPair a₁ b₁) x).domDomCongr
              (finCongr (by omega : a₁ + b₁ = m + 1)) v := by
          intro a₁ a₂ b₁ b₂ ha hb x he; subst ha; subst hb; rfl
        exact hcast _ _ _ _
      · by_cases h2 : r = r₂
        · subst h2
          have hle : r₂.val ≤ m := Nat.lt_succ_iff.mp p.isLt
          have hpi1 : (if h : 0 < r₂.val then
              tcast (k := k) (by omega : r₂.val - 1 + 1 = r₂.val)
                (by omega : m - (r₂.val - 1) = m + 1 - r₂.val)
                (TensorProduct.map (ceDifferential k L₁ k (r₂.val - 1)) LinearMap.id
                  (sp ⟨r₂.val - 1, by omega⟩)) else 0) = 0 := by
            split_ifs with h
            · have hne : (⟨r₂.val - 1, by omega⟩ : Fin (m + 1)) ≠ p := fun he ↦ by
                have hval := congrArg (Fin.val (n := m + 1)) he
                change r₂.val - 1 = p.val at hval
                have hr2 : r₂.val = p.val := rfl
                omega
              rw [show sp ⟨r₂.val - 1, by omega⟩ = 0 from Pi.single_eq_of_ne hne _,
                map_zero, map_zero]
            · rfl
          rw [ite_eq_right h1, ite_eq_left rfl, hpi1, zero_add, dite_eq_left hle]
          have hpi2 : sp ⟨r₂.val, by omega⟩ = α ⊗ₜ[k] β := by
            change sp p = α ⊗ₜ[k] β
            exact Pi.single_eq_same (M := fun q : Fin (m + 1) ↦
              cochain k L₁ k q.val ⊗[k] cochain k L₂ k (m - q.val)) p (α ⊗ₜ[k] β)
          rw [hpi2]
          ext v
          simp only [AlternatingMap.domDomCongr_apply, map_smul, smul_apply]
          have hcast : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
              (x : cochain k L₁ k a₁ ⊗[k] cochain k L₂ k b₁)
              (w : Fin (a₂ + b₂) → L₁ × L₂),
              TensorProduct.lift (prodCupPair a₂ b₂) (tcast (k := k) ha hb x) w =
              TensorProduct.lift (prodCupPair a₁ b₁) x (w ∘ finCongr (by omega)) := by
            intro a₁ a₂ b₁ b₂ ha hb x w; subst ha; subst hb; rfl
          congr 1
          exact hcast _ _ _ _
        · rw [ite_eq_right h1, ite_eq_right h2]
          have ht1 : (if h : 0 < r.val then
              tcast (k := k) (by omega : r.val - 1 + 1 = r.val)
                (by omega : m - (r.val - 1) = m + 1 - r.val)
                (TensorProduct.map (ceDifferential k L₁ k (r.val - 1)) LinearMap.id
                  (sp ⟨r.val - 1, by omega⟩)) else 0) = 0 := by
            split_ifs with h
            · have hne : (⟨r.val - 1, by omega⟩ : Fin (m + 1)) ≠ p := fun he ↦ h1 (Fin.ext (by
                have := congrArg Fin.val he; dsimp [r₁] at this ⊢; omega))
              rw [show sp ⟨r.val - 1, by omega⟩ = 0 from Pi.single_eq_of_ne hne _,
                map_zero, map_zero]
            · rfl
          have ht2 : (if h : r.val ≤ m then (-1 : k) ^ r.val •
              tcast (k := k) rfl (by omega : m - r.val + 1 = m + 1 - r.val)
                (TensorProduct.map LinearMap.id (ceDifferential k L₂ k (m - r.val))
                  (sp ⟨r.val, by omega⟩))
              else (0 : cochain k L₁ k r.val ⊗[k] cochain k L₂ k (m + 1 - r.val))) = 0 := by
            split_ifs with h
            · have hne : (⟨r.val, by omega⟩ : Fin (m + 1)) ≠ p := fun he ↦ h2 (Fin.ext (by
                have := congrArg Fin.val he; dsimp [r₂] at this ⊢; exact this))
              rw [show sp ⟨r.val, by omega⟩ = 0 from Pi.single_eq_of_ne hne _,
                map_zero, map_zero, smul_zero]
            · rfl
          rw [ht1, ht2, add_zero, map_zero]; ext v; rfl
    rw [Finset.sum_congr rfl fun r _ ↦ hterm r]
    rw [show (∑ r : Fin (m + 2), _) = ∑ r ∈ ({r₁, r₂} : Finset (Fin (m + 2))), _ from by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      rw [ite_eq_right hr.1, ite_eq_right hr.2]]
    rw [Finset.sum_pair hrne]
    simp [hrne.symm]
  rw [hrhs]
  ext v
  have hdc := ceDifferential_domDomCongr_finCongr k (L₁ × L₂) k
    (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp p.isLt))
    (prodCupPair p.val (m - p.val) α β)
  rw [hdc, AlternatingMap.domDomCongr_apply]
  change ceDifferential k (L₁ × L₂) k (p.val + (m - p.val))
    (cupProduct k (L₁ × L₂) (LinearMap.mul k k) p.val (m - p.val)
      (α.compLinearMap fstH.toLinearMap) (β.compLinearMap sndH.toLinearMap)) _ = _
  rw [hleib]
  simp only [add_apply, AlternatingMap.domDomCongr_apply, smul_apply, zsmul_eq_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, smul_eq_mul]
  congr 1

/-- `prodTensorMap` commutes with the Chevalley–Eilenberg differential. -/
theorem prodTensorMap_comm_d {L₁ L₂ : Type u} [LieRing L₁] [LieAlgebra k L₁]
    [LieRing L₂] [LieAlgebra k L₂]
    [LieRingModule L₁ k] [LieModule k L₁ k] [LieModule.IsTrivial L₁ k]
    [LieRingModule L₂ k] [LieModule k L₂ k] [LieModule.IsTrivial L₂ k]
    [LieRingModule (L₁ × L₂) k] [LieModule k (L₁ × L₂) k] [LieModule.IsTrivial (L₁ × L₂) k]
    (m : ℕ)
    (t : ∀ p : Fin (m + 1), cochain k L₁ k p.val ⊗[k] cochain k L₂ k (m - p.val)) :
    ceDifferential k (L₁ × L₂) k m (prodTensorMap m t) =
      prodTensorMap (m + 1)
        (tensorDiff (ceDifferential k L₁ k) (ceDifferential k L₂ k) m t) := by
  have ht : t = ∑ p : Fin (m + 1), Pi.single p (t p) := by
    funext p; rw [Finset.sum_apply, Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
    · exact (Pi.single_eq_same (M := fun q : Fin (m + 1) ↦
        cochain k L₁ k q.val ⊗[k] cochain k L₂ k (m - q.val)) p (t p)).symm
    · intro q _ hq; exact Pi.single_eq_of_ne hq.symm _
  conv_lhs => rw [ht]
  conv_rhs => rw [ht]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hs : prodTensorMap m (Pi.single p (t p)) =
      (TensorProduct.lift (prodCupPair p.val (m - p.val)) (t p)).domDomCongr
        (finCongr (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp p.isLt))) := by
    dsimp only [prodTensorMap, LinearMap.coe_mk, AddHom.coe_mk]
    refine (Finset.sum_eq_single_of_mem p (Finset.mem_univ p) ?_).trans ?_
    · intro q _ hq; rw [Pi.single_eq_of_ne hq, map_zero]; ext v; rfl
    · rw [Pi.single_eq_same]
  rw [hs, prodTensorMap_comm_d_single m p (t p)]

/-- Bilinear point-evaluation map on `C^p(L₁, k) ⊗ C^q(L₂, k)`. -/
private def prodEvalBilin {L₁ L₂ : Type u} [LieRing L₁] [LieAlgebra k L₁]
    [LieRing L₂] [LieAlgebra k L₂] {p q : ℕ} (u : Fin p → L₁) (w : Fin q → L₂) :
    (cochain k L₁ k p ⊗[k] cochain k L₂ k q) →ₗ[k] k :=
  TensorProduct.lift
    { toFun := fun α ↦
        { toFun := fun β ↦ α u * β w
          map_add' := fun _ _ ↦ mul_add _ _ _
          map_smul' := fun r β ↦ by simp [mul_left_comm] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ add_mul _ _ _
      map_smul' := fun r α ↦ LinearMap.ext fun _ ↦ by simp [mul_assoc] }

/-- Evaluating a single summand of `prodTensorMap` on a block-diagonal tuple isolates `p = p₀`. -/
private lemma prodTensorMap_eval_block {L₁ L₂ : Type u} [LieRing L₁] [LieAlgebra k L₁]
    [LieRing L₂] [LieAlgebra k L₂]
    (m : ℕ) (p₀ : Fin (m + 1)) (u : Fin p₀.val → L₁) (w : Fin (m - p₀.val) → L₂)
    (p : Fin (m + 1)) (z : cochain k L₁ k p.val ⊗[k] cochain k L₂ k (m - p.val)) :
    ((TensorProduct.lift (prodCupPair p.val (m - p.val)) z).domDomCongr
      (finCongr (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp p.isLt))))
      (fun i ↦ if hi : i.val < p₀.val then (u ⟨i.val, hi⟩, 0)
        else (0, w ⟨i.val - p₀.val, by omega⟩)) =
    if hp : p = p₀ then prodEvalBilin u w (hp ▸ z) else 0 := by
  let v : Fin m → L₁ × L₂ := fun i ↦
    if hi : i.val < p₀.val then (u ⟨i.val, hi⟩, 0) else (0, w ⟨i.val - p₀.val, by omega⟩)
  rw [AlternatingMap.domDomCongr_apply]
  by_cases hp : p = p₀
  · subst hp; rw [dite_eq_left rfl]
    refine TensorProduct.inductionOn z (fun α β ↦ ?_) (fun x y hx hy ↦ by
      rw [map_add, add_apply, hx, hy, map_add])
    rw [TensorProduct.lift.tmul]
    change TensorProduct.lift (LinearMap.mul k k)
      (((α.compLinearMap (LinearMap.fst k L₁ L₂)).domCoprod
        (β.compLinearMap (LinearMap.snd k L₁ L₂))).toMultilinearMap
        ((v ∘ finCongr _) ∘ finSumFinEquiv)) = α u * β w
    rw [AlternatingMap.domCoprod_coe, sum_apply, map_sum]
    refine (Finset.sum_eq_single_of_mem (Quotient.mk'' 1) (Finset.mem_univ _) ?_).trans ?_
    · intro σ _ hne
      induction σ using Quotient.inductionOn with | _ τ
      simp only [AlternatingMap.domCoprod.summand_mk'', smul_apply,
        MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
        AlternatingMap.coe_multilinearMap, Function.comp_apply,
        AlternatingMap.compLinearMap_apply]
      have hbad : (∃ a : Fin p.val, ¬(finSumFinEquiv (τ (Sum.inl a))).val < p.val) := by
        by_contra hall; push Not at hall
        have hinj : Function.Injective (fun a : Fin p.val ↦
            (⟨(finSumFinEquiv (τ (Sum.inl a))).val, hall a⟩ : Fin p.val)) :=
          fun a₁ a₂ h ↦ Sum.inl.inj (τ.injective (finSumFinEquiv.injective
            (Fin.ext (congrArg (Fin.val (n := p.val)) h))))
        have hsurj := (Finite.injective_iff_bijective.mp hinj).2
        apply hne; apply Quotient.sound'
        rw [QuotientGroup.leftRel_apply]
        have hL : ∀ a : Fin p.val, ∃ a' : Fin p.val, τ (Sum.inl a) = Sum.inl a' := fun a ↦ by
          have hlt := hall a
          cases hτ : τ (Sum.inl a) with
          | inl a' => exact ⟨a', rfl⟩
          | inr b' =>
            rw [hτ, finSumFinEquiv_apply_right] at hlt; simp at hlt
        have hR : ∀ b : Fin (m - p.val), ∃ b' : Fin (m - p.val),
            τ (Sum.inr b) = Sum.inr b' := fun b ↦ by
          cases hτ : τ (Sum.inr b) with
          | inl a' =>
            obtain ⟨a, ha⟩ := hsurj a'
            have h1 : finSumFinEquiv (τ (Sum.inl a)) = finSumFinEquiv (Sum.inl a') :=
              Fin.ext (congrArg (Fin.val (n := p.val)) ha)
            have h2 : τ (Sum.inl a) = τ (Sum.inr b) :=
              (finSumFinEquiv.injective h1).trans hτ.symm
            exact absurd (τ.injective h2) (by simp)
          | inr b' => exact ⟨b', rfl⟩
        let sl : Equiv.Perm (Fin p.val) := Equiv.ofBijective
          (fun a ↦ Classical.choose (hL a))
          (Finite.injective_iff_bijective.mp fun a₁ a₂ h ↦
            Sum.inl.inj (τ.injective ((Classical.choose_spec (hL a₁)).trans
              ((congrArg Sum.inl h).trans (Classical.choose_spec (hL a₂)).symm))))
        let sr : Equiv.Perm (Fin (m - p.val)) := Equiv.ofBijective
          (fun b ↦ Classical.choose (hR b))
          (Finite.injective_iff_bijective.mp fun b₁ b₂ h ↦
            Sum.inr.inj (τ.injective ((Classical.choose_spec (hR b₁)).trans
              ((congrArg Sum.inr h).trans (Classical.choose_spec (hR b₂)).symm))))
        exact ⟨(sl⁻¹, sr⁻¹), by
          ext z; cases z with
          | inl a =>
            change Sum.inl (sl⁻¹ a) = τ⁻¹ (Sum.inl a)
            apply τ.injective; rw [show τ⁻¹ = τ.symm from rfl, Equiv.apply_symm_apply]
            have := Classical.choose_spec (hL (sl⁻¹ a))
            rw [show Classical.choose (hL (sl⁻¹ a)) = sl (sl⁻¹ a) from rfl,
              show sl (sl⁻¹ a) = a from Equiv.apply_symm_apply sl a] at this
            exact this
          | inr b =>
            change Sum.inr (sr⁻¹ b) = τ⁻¹ (Sum.inr b)
            apply τ.injective; rw [show τ⁻¹ = τ.symm from rfl, Equiv.apply_symm_apply]
            have := Classical.choose_spec (hR (sr⁻¹ b))
            rw [show Classical.choose (hR (sr⁻¹ b)) = sr (sr⁻¹ b) from rfl,
              show sr (sr⁻¹ b) = b from Equiv.apply_symm_apply sr b] at this
            exact this⟩
      obtain ⟨a, ha⟩ := hbad
      have hza : (v (finCongr (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp p.isLt))
          (finSumFinEquiv (τ (Sum.inl a))))).1 = 0 := by
        simp [v, ha]
      rw [Units.smul_def, map_zsmul, TensorProduct.lift.tmul, α.map_coord_zero a hza]
      simp
    · simp only [AlternatingMap.domCoprod.summand_mk'',
        MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
        AlternatingMap.coe_multilinearMap, Function.comp_apply,
        AlternatingMap.compLinearMap_apply, map_one, one_smul, Equiv.Perm.coe_one, id_eq]
      rw [TensorProduct.lift.tmul]
      change α (fun a ↦ (v (finCongr _ (finSumFinEquiv (Sum.inl a)))).1) *
        β (fun b ↦ (v (finCongr _ (finSumFinEquiv (Sum.inr b)))).2) = α u * β w
      congr 1
      · congr 1; funext a; simp [v, finSumFinEquiv_apply_left, a.isLt]
      · congr 1; funext b; simp [v, finSumFinEquiv_apply_right]
  · rw [dite_eq_right hp]
    refine TensorProduct.inductionOn z (fun α β ↦ ?_) (fun x y hx hy ↦ by
      rw [map_add, add_apply, hx, hy, add_zero])
    rw [TensorProduct.lift.tmul]
    change TensorProduct.lift (LinearMap.mul k k)
      (((α.compLinearMap (LinearMap.fst k L₁ L₂)).domCoprod
        (β.compLinearMap (LinearMap.snd k L₁ L₂))).toMultilinearMap
        ((v ∘ finCongr _) ∘ finSumFinEquiv)) = 0
    rw [AlternatingMap.domCoprod_coe, sum_apply, map_sum]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    induction σ using Quotient.inductionOn with | _ τ
    simp only [AlternatingMap.domCoprod.summand_mk'', smul_apply,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
      AlternatingMap.coe_multilinearMap, Function.comp_apply,
      AlternatingMap.compLinearMap_apply]
    have hne : p.val ≠ p₀.val := fun h ↦ hp (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hex : ∃ b : Fin (m - p.val), (finSumFinEquiv (τ (Sum.inr b))).val < p₀.val := by
        by_contra hall; push Not at hall
        have hinj : Function.Injective (fun b : Fin (m - p.val) ↦
            (⟨(finSumFinEquiv (τ (Sum.inr b))).val - p₀.val, by
              have hlt_m : (finSumFinEquiv (τ (Sum.inr b))).val < m := by
                have h1 : (finSumFinEquiv (τ (Sum.inr b))).val < p.val + (m - p.val) :=
                  (finSumFinEquiv (τ (Sum.inr b))).isLt
                have h2 : p.val ≤ m := Nat.lt_succ_iff.mp p.isLt
                omega
              have hge : p₀.val ≤ (finSumFinEquiv (τ (Sum.inr b))).val := hall b
              omega⟩ : Fin (m - p₀.val))) :=
          fun b₁ b₂ h ↦ Sum.inr.inj (τ.injective (finSumFinEquiv.injective (Fin.ext (by
            have hval : (finSumFinEquiv (τ (Sum.inr b₁))).val - p₀.val =
                (finSumFinEquiv (τ (Sum.inr b₂))).val - p₀.val :=
              congrArg (Fin.val (n := m - p₀.val)) h
            have := hall b₁; have := hall b₂; omega))))
        have hcard := Fintype.card_le_of_injective _ hinj
        simp only [Fintype.card_fin] at hcard; omega
      obtain ⟨b, hb⟩ := hex
      have hzb : (v (finCongr (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp p.isLt))
          (finSumFinEquiv (τ (Sum.inr b))))).2 = 0 := by
        simp [v, hb]
      rw [Units.smul_def, map_zsmul, TensorProduct.lift.tmul, β.map_coord_zero b hzb]; simp
    · have hex : ∃ a : Fin p.val, ¬(finSumFinEquiv (τ (Sum.inl a))).val < p₀.val := by
        by_contra hall; push Not at hall
        have hinj : Function.Injective (fun a : Fin p.val ↦
            (⟨(finSumFinEquiv (τ (Sum.inl a))).val, hall a⟩ : Fin p₀.val)) :=
          fun a₁ a₂ h ↦ Sum.inl.inj (τ.injective (finSumFinEquiv.injective
            (Fin.ext (congrArg (Fin.val (n := p₀.val)) h))))
        have hcard := Fintype.card_le_of_injective _ hinj
        simp only [Fintype.card_fin] at hcard; omega
      obtain ⟨a, ha⟩ := hex
      have hza : (v (finCongr (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp p.isLt))
          (finSumFinEquiv (τ (Sum.inl a))))).1 = 0 := by
        simp [v, ha]
      rw [Units.smul_def, map_zsmul, TensorProduct.lift.tmul, α.map_coord_zero a hza]; simp

/-- `prodTensorMap m` is injective for every `m` (evaluated on block-diagonal tuples). -/
theorem prodTensorMap_injective {L₁ L₂ : Type u} [LieRing L₁] [LieAlgebra k L₁]
    [LieRing L₂] [LieAlgebra k L₂] [Module.Finite k L₁] [Module.Finite k L₂]
    (m : ℕ) :
    Function.Injective (prodTensorMap (k := k) (L₁ := L₁) (L₂ := L₂) m) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  funext p₀
  have := finite_cochain (k := k) (L := L₁) p₀.val
  have := finite_cochain (k := k) (L := L₂) (m - p₀.val)
  let b₁ := Module.finBasis k (cochain k L₁ k p₀.val)
  let b₂ := Module.finBasis k (cochain k L₂ k (m - p₀.val))
  let b := b₁.tensorProduct b₂
  let evalBilin (u : Fin p₀.val → L₁) (w : Fin (m - p₀.val) → L₂) :
      (cochain k L₁ k p₀.val ⊗[k] cochain k L₂ k (m - p₀.val)) →ₗ[k] k :=
    prodEvalBilin u w
  have heval_zero : ∀ (u : Fin p₀.val → L₁) (w : Fin (m - p₀.val) → L₂),
      evalBilin u w (t p₀) = 0 := fun u w ↦ by
    let v : Fin m → L₁ × L₂ := fun i ↦
      if hi : i.val < p₀.val then (u ⟨i.val, hi⟩, 0) else (0, w ⟨i.val - p₀.val, by omega⟩)
    have h0' : ∑ p : Fin (m + 1),
        ((TensorProduct.lift (prodCupPair p.val (m - p.val)) (t p)).domDomCongr
          (finCongr (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp p.isLt)))) v = 0 := by
      have h0 : prodTensorMap m t v = 0 := by rw [ht]; rfl
      simpa only [prodTensorMap, LinearMap.coe_mk, AddHom.coe_mk, sum_apply] using h0
    have hsum : (∑ p : Fin (m + 1), if p = p₀ then evalBilin u w (t p₀) else 0) =
        evalBilin u w (t p₀) := by simp
    calc evalBilin u w (t p₀)
        = ∑ p : Fin (m + 1), if p = p₀ then evalBilin u w (t p₀) else 0 := hsum.symm
      _ = ∑ p : Fin (m + 1),
            ((TensorProduct.lift (prodCupPair p.val (m - p.val)) (t p)).domDomCongr
              (finCongr (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp p.isLt)))) v :=
          Finset.sum_congr rfl fun p _ ↦ by
            have hb := prodTensorMap_eval_block m p₀ u w p (t p)
            by_cases hp : p = p₀
            · subst hp; simpa [evalBilin, v] using hb.symm
            · simpa [hp, v] using hb.symm
      _ = 0 := h0'
  -- Expand `t p₀` in `b₁.tensorProduct b₂` and kill coefficients via linear independence.
  have hrep : t p₀ = ∑ ij, b.repr (t p₀) ij • (b₁ ij.1 ⊗ₜ[k] b₂ ij.2) := by
    conv_lhs => rw [← b.sum_repr (t p₀)]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    congr 1; exact Module.Basis.tensorProduct_apply b₁ b₂ ij.1 ij.2
  have hcoeff : ∀ i j, b.repr (t p₀) (i, j) = 0 := by
    have hlin1 : ∀ w : Fin (m - p₀.val) → L₂,
        ∑ i, (∑ j, b.repr (t p₀) (i, j) * b₂ j w) • b₁ i = 0 := fun w ↦ by
      ext u
      have hu := heval_zero u w
      rw [hrep, map_sum] at hu
      simp only [map_smul, evalBilin, prodEvalBilin, TensorProduct.lift.tmul, LinearMap.coe_mk,
        AddHom.coe_mk, smul_eq_mul, Fintype.sum_prod_type] at hu
      rw [sum_apply, zero_apply, ← hu]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hlin2 : ∀ i, ∑ j, b.repr (t p₀) (i, j) • b₂ j = 0 := fun i ↦ by
      ext w
      have hi := (Fintype.linearIndependent_iff.mp b₁.linearIndependent) _ (hlin1 w) i
      simpa [smul_eq_mul] using hi
    intro i j
    exact (Fintype.linearIndependent_iff.mp b₂.linearIndependent) _ (hlin2 i) j
  rw [hrep]
  exact Finset.sum_eq_zero fun ij _ ↦ by rw [hcoeff ij.1 ij.2, zero_smul]

/-- `prodTensorMap m` is bijective for finite-dimensional Lie algebras `L₁, L₂`. -/
theorem prodTensorMap_bijective {L₁ L₂ : Type u} [LieRing L₁] [LieAlgebra k L₁]
    [LieRing L₂] [LieAlgebra k L₂] [Module.Finite k L₁] [Module.Finite k L₂]
    (m : ℕ) :
    Function.Bijective (prodTensorMap (k := k) (L₁ := L₁) (L₂ := L₂) m) := by
  have hinj := prodTensorMap_injective (k := k) (L₁ := L₁) (L₂ := L₂) m
  have hco : ∀ {L : Type u} [LieRing L] [LieAlgebra k L] [Module.Finite k L] (p : ℕ),
      Module.finrank k (L [⋀^Fin p]→ₗ[k] k) = Nat.choose (Module.finrank k L) p :=
    fun {L} _ _ _ p ↦ by
      let e : L ≃ₗ[k] (Fin (Module.finrank k L) → k) := (Module.finBasis k L).equivFun
      let ec : (L [⋀^Fin p]→ₗ[k] k) ≃ₗ[k]
          ((Fin (Module.finrank k L) → k) [⋀^Fin p]→ₗ[k] k) :=
        { toFun := fun α ↦ α.compLinearMap e.symm.toLinearMap
          invFun := fun β ↦ β.compLinearMap e.toLinearMap
          left_inv := fun α ↦ by ext v; simp
          right_inv := fun β ↦ by ext v; simp
          map_add' := fun _ _ ↦ by ext v; rfl
          map_smul' := fun _ _ ↦ by ext v; rfl }
      rw [ec.finrank_eq, finrank_alternating_eq_choose]
  have : ∀ i : Fin (m + 1),
      Module.Finite k (cochain k L₁ k i.val ⊗[k] cochain k L₂ k (m - i.val)) :=
    fun i ↦ by
      have := finite_cochain (k := k) (L := L₁) i.val
      have := finite_cochain (k := k) (L := L₂) (m - i.val)
      exact Module.Finite.of_basis
        ((Module.finBasis k (cochain k L₁ k i.val)).tensorProduct
          (Module.finBasis k (cochain k L₂ k (m - i.val))))
  have hfin : Module.finrank k
      (∀ p : Fin (m + 1), cochain k L₁ k p.val ⊗[k] cochain k L₂ k (m - p.val)) =
      Module.finrank k (cochain k (L₁ × L₂) k m) := by
    rw [Module.finrank_pi_fintype k]
    change ∑ p : Fin (m + 1), Module.finrank k
        (cochain k L₁ k p.val ⊗[k] cochain k L₂ k (m - p.val)) =
      Module.finrank k ((L₁ × L₂) [⋀^Fin m]→ₗ[k] k)
    rw [hco m, Module.finrank_prod]
    calc ∑ p : Fin (m + 1),
          Module.finrank k (cochain k L₁ k p.val ⊗[k] cochain k L₂ k (m - p.val))
        = ∑ p : Fin (m + 1),
            Nat.choose (Module.finrank k L₁) p.val *
              Nat.choose (Module.finrank k L₂) (m - p.val) :=
          Finset.sum_congr rfl fun p _ ↦ by
            rw [Module.finrank_tensorProduct]
            exact congrArg₂ (· * ·) (hco p.val) (hco (m - p.val))
      _ = ∑ i ∈ Finset.range (m + 1),
            Nat.choose (Module.finrank k L₁) i *
              Nat.choose (Module.finrank k L₂) (m - i) :=
          Fin.sum_univ_eq_sum_range (fun i ↦
            Nat.choose (Module.finrank k L₁) i * Nat.choose (Module.finrank k L₂) (m - i)) (m + 1)
      _ = Nat.choose (Module.finrank k L₁ + Module.finrank k L₂) m := by
          rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j ↦ Nat.choose (Module.finrank k L₁) i * Nat.choose (Module.finrank k L₂) j)]
  have := finite_cochain (k := k) (L := L₁ × L₂) m
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- General Künneth formula for Chevalley–Eilenberg cohomology of a product of finite-dimensional
Lie algebras over an arbitrary field `k`. -/
theorem finrank_ceCohomology_prod {L₁ L₂ : Type u} [LieRing L₁] [LieAlgebra k L₁]
    [LieRing L₂] [LieAlgebra k L₂] [Module.Finite k L₁] [Module.Finite k L₂]
    [LieRingModule L₁ k] [LieModule k L₁ k] [LieModule.IsTrivial L₁ k]
    [LieRingModule L₂ k] [LieModule k L₂ k] [LieModule.IsTrivial L₂ k]
    [LieRingModule (L₁ × L₂) k] [LieModule k (L₁ × L₂) k] [LieModule.IsTrivial (L₁ × L₂) k]
    (n : ℕ) :
    Module.finrank k (ceCohomology k (L₁ × L₂) k n) =
      ∑ p : Fin (n + 1),
        Module.finrank k (ceCohomology k L₁ k p.val) *
          Module.finrank k (ceCohomology k L₂ k (n - p.val)) := by
  let C₁ (p : ℕ) := cochain k L₁ k p
  let C₂ (q : ℕ) := cochain k L₂ k q
  let d₁ (p : ℕ) := ceDifferential k L₁ k p
  let d₂ (q : ℕ) := ceDifferential k L₂ k q
  let dT := tensorDiff d₁ d₂
  let e (m : ℕ) := LinearEquiv.ofBijective (prodTensorMap (k := k) (L₁ := L₁) (L₂ := L₂) m)
    (prodTensorMap_bijective m)
  have hcomm : ∀ m x, ceDifferential k (L₁ × L₂) k m (e m x) = e (m + 1) (dT m x) :=
    prodTensorMap_comm_d
  let hker_eq : LinearMap.ker (dT n) ≃ₗ[k] ceCocycles k (L₁ × L₂) k n :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨e n x, by
        change ceDifferential k (L₁ × L₂) k n (e n x) = 0
        rw [hcomm n x, hx, map_zero]⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨(e n).symm y, (e (n + 1)).injective (by
        rw [map_zero, ← hcomm n, (e n).apply_symm_apply]; exact hy)⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext ((e n).symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext ((e n).apply_symm_apply y)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  have hker_val : ∀ x : LinearMap.ker (dT n), (hker_eq x).val = e n x.val := fun ⟨_, _⟩ ↦ rfl
  let BT : ∀ m, Submodule k (∀ p : Fin (m + 1), C₁ p.val ⊗[k] C₂ (m - p.val)) :=
    fun | 0 => ⊥ | m + 1 => LinearMap.range (dT m)
  have hmem_cob : ∀ x : LinearMap.ker (dT n),
      x ∈ (BT n).comap (LinearMap.ker (dT n)).subtype ↔
        hker_eq x ∈ (ceCoboundaries k (L₁ × L₂) k n).comap
          (ceCocycles k (L₁ × L₂) k n).subtype := fun ⟨x, hx⟩ ↦ by
    cases n with
    | zero =>
      simp only [Submodule.mem_comap, Submodule.coe_subtype, BT, ceCoboundaries, Submodule.mem_bot,
        hker_val]
      exact (e 0).map_eq_zero_iff.symm
    | succ m =>
      simp only [Submodule.mem_comap, Submodule.coe_subtype, BT, ceCoboundaries,
        LinearMap.mem_range, hker_val]
      constructor
      · rintro ⟨w, hw⟩; refine ⟨e m w, ?_⟩
        rw [hcomm m w, hw]
      · rintro ⟨y, hy⟩; refine ⟨(e m).symm y, (e (m + 1)).injective ?_⟩
        rw [← hcomm m, (e m).apply_symm_apply]; exact hy
  let hq : (LinearMap.ker (dT n) ⧸ (BT n).comap (LinearMap.ker (dT n)).subtype) ≃ₗ[k]
      ceCohomologyQuot k (L₁ × L₂) k n :=
    { toFun := Submodule.liftQ _ ((Submodule.mkQ _).comp hker_eq.toLinearMap) fun x hx ↦
        (Submodule.Quotient.mk_eq_zero _).mpr ((hmem_cob x).mp hx)
      invFun := Submodule.liftQ _ ((Submodule.mkQ _).comp hker_eq.symm.toLinearMap) fun y hy ↦
        (Submodule.Quotient.mk_eq_zero _).mpr ((hmem_cob (hker_eq.symm y)).mpr (by simpa using hy))
      left_inv := fun q ↦ by
        induction q using Quotient.inductionOn with | _ x
        change Submodule.Quotient.mk (hker_eq.symm (hker_eq x)) = Submodule.Quotient.mk x
        rw [hker_eq.symm_apply_apply]
      right_inv := fun q ↦ by
        induction q using Quotient.inductionOn with | _ y
        change Submodule.Quotient.mk (hker_eq (hker_eq.symm y)) = Submodule.Quotient.mk y
        rw [hker_eq.apply_symm_apply]
      map_add' := fun a b ↦ by
        induction a using Quotient.inductionOn
        induction b using Quotient.inductionOn
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_add]; congr 1; exact map_add hker_eq _ _
      map_smul' := fun r a ↦ by
        induction a using Quotient.inductionOn
        change Submodule.Quotient.mk _ = r • Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_smul]; congr 1; exact map_smul hker_eq _ _ }
  rw [(ceCohomologyEquivQuotient k (L₁ × L₂) k n).finrank_eq, hq.symm.finrank_eq]
  have : ∀ p : ℕ, Module.Finite k (C₁ p) := fun p ↦ finite_cochain (k := k) (L := L₁) p
  have : ∀ q : ℕ, Module.Finite k (C₂ q) := fun q ↦ finite_cochain (k := k) (L := L₂) q
  have hk := kunneth_finrank C₁ C₂ d₁ (ceDifferential_comp_ceDifferential k L₁ k)
    d₂ (ceDifferential_comp_ceDifferential k L₂ k) n
  refine hk.trans (Finset.sum_congr rfl fun p _ ↦ ?_)
  exact congrArg₂ (· * ·)
    (ceCohomologyEquivQuotient k L₁ k p.val).symm.finrank_eq
    (ceCohomologyEquivQuotient k L₂ k (n - p.val)).symm.finrank_eq

end LieProductKunneth

end LieModule.Cohomology
