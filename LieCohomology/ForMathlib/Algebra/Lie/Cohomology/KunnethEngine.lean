/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Finite-dimensional Künneth engine for cochain complexes

Proves the algebraic Künneth dimension formula for the tensor product of two `ℕ`-indexed cochain
complexes of finite-dimensional vector spaces over an arbitrary field `k`:

* `LieModule.Cohomology.tcast`
* `LieModule.Cohomology.tensorDiff`
* `LieModule.Cohomology.kunneth_finrank`
-/

@[expose] public section

universe u

namespace LieModule.Cohomology

open scoped TensorProduct

section KunnethEngine

variable {k : Type u} [Field k]

/-- Transport a tensor product across equalities of degree indices. -/
def tcast {C₁ C₂ : ℕ → Type u} [∀ p, AddCommGroup (C₁ p)] [∀ p, Module k (C₁ p)]
    [∀ p, AddCommGroup (C₂ p)] [∀ p, Module k (C₂ p)]
    {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) :
    C₁ p₁ ⊗[k] C₂ q₁ ≃ₗ[k] C₁ p₂ ⊗[k] C₂ q₂ := by
  subst hp; subst hq; exact LinearEquiv.refl k _

private lemma tcast_trans {C₁ C₂ : ℕ → Type u} [∀ p, AddCommGroup (C₁ p)] [∀ p, Module k (C₁ p)]
    [∀ p, AddCommGroup (C₂ p)] [∀ p, Module k (C₂ p)]
    {p₁ p₂ p₃ q₁ q₂ q₃ : ℕ} (hp₁ : p₁ = p₂) (hp₂ : p₂ = p₃) (hq₁ : q₁ = q₂) (hq₂ : q₂ = q₃)
    (x : C₁ p₁ ⊗[k] C₂ q₁) :
    tcast (k := k) hp₂ hq₂ (tcast (k := k) hp₁ hq₁ x) =
      tcast (k := k) (hp₁.trans hp₂) (hq₁.trans hq₂) x := by
  subst hp₁; subst hp₂; subst hq₁; subst hq₂; rfl

private lemma tcast_map_left {C₁ C₂ : ℕ → Type u} [∀ p, AddCommGroup (C₁ p)] [∀ p, Module k (C₁ p)]
    [∀ p, AddCommGroup (C₂ p)] [∀ p, Module k (C₂ p)]
    (f : ∀ p, C₁ p →ₗ[k] C₁ (p + 1)) {p₁ p₂ q₁ q₂ : ℕ}
    (hp : p₁ = p₂) (hq : q₁ = q₂) (x : C₁ p₁ ⊗[k] C₂ q₁) :
    tcast (k := k) (congrArg (· + 1) hp) hq (TensorProduct.map (f p₁) LinearMap.id x) =
      TensorProduct.map (f p₂) LinearMap.id (tcast (k := k) hp hq x) := by
  subst hp; subst hq; rfl

private lemma tcast_map_right {C₁ C₂ : ℕ → Type u} [∀ p, AddCommGroup (C₁ p)] [∀ p, Module k (C₁ p)]
    [∀ p, AddCommGroup (C₂ p)] [∀ p, Module k (C₂ p)]
    (d₂ : ∀ q, C₂ q →ₗ[k] C₂ (q + 1)) {p q₁ q₂ : ℕ} (hq : q₁ = q₂) (x : C₁ p ⊗[k] C₂ q₁) :
    tcast (k := k) rfl (congrArg (· + 1) hq) (TensorProduct.map LinearMap.id (d₂ q₁) x) =
      TensorProduct.map LinearMap.id (d₂ q₂) (tcast (k := k) rfl hq x) := by
  subst hq; rfl

private lemma tcast_map_s2 {C₁ C₂ : ℕ → Type u} [∀ p, AddCommGroup (C₁ p)] [∀ p, Module k (C₁ p)]
    [∀ p, AddCommGroup (C₂ p)] [∀ p, Module k (C₂ p)]
    {p : ℕ} (f : C₁ p →ₗ[k] C₁ p) (s₂ : ∀ q, C₂ (q + 1) →ₗ[k] C₂ q) {q₁ q₂ : ℕ}
    (hq : q₁ = q₂) (x : C₁ p ⊗[k] C₂ (q₁ + 1)) :
    tcast (k := k) rfl hq (TensorProduct.map f (s₂ q₁) x) =
      TensorProduct.map f (s₂ q₂) (tcast (k := k) rfl (congrArg (· + 1) hq) x) := by
  subst hq; rfl

private lemma tcast_map_s1 {C₁ C₂ : ℕ → Type u} [∀ p, AddCommGroup (C₁ p)] [∀ p, Module k (C₁ p)]
    [∀ p, AddCommGroup (C₂ p)] [∀ p, Module k (C₂ p)]
    {p : ℕ} (s₁ : C₁ (p + 1) →ₗ[k] C₁ p) {q₁ q₂ : ℕ} (hq : q₁ = q₂) (x : C₁ (p + 1) ⊗[k] C₂ q₁) :
    tcast (k := k) rfl hq (TensorProduct.map s₁ LinearMap.id x) =
      TensorProduct.map s₁ LinearMap.id (tcast (k := k) rfl hq x) := by
  subst hq; rfl

private lemma tmap_tmap {M₁ M₂ M₃ N₁ N₂ N₃ : Type u}
    [AddCommGroup M₁] [Module k M₁] [AddCommGroup M₂] [Module k M₂]
    [AddCommGroup M₃] [Module k M₃] [AddCommGroup N₁] [Module k N₁]
    [AddCommGroup N₂] [Module k N₂] [AddCommGroup N₃] [Module k N₃]
    (f₁ : M₂ →ₗ[k] M₃) (g₁ : N₂ →ₗ[k] N₃) (f₂ : M₁ →ₗ[k] M₂) (g₂ : N₁ →ₗ[k] N₂)
    (x : M₁ ⊗[k] N₁) :
    TensorProduct.map f₁ g₁ (TensorProduct.map f₂ g₂ x) =
      TensorProduct.map (f₁.comp f₂) (g₁.comp g₂) x :=
  LinearMap.congr_fun (TensorProduct.map_comp f₁ g₁ f₂ g₂).symm x

/-- Existence of a linear deformation retraction `(ι, π, s)` realizing each homology of a
cochain complex over a field `k` as a direct summand. -/
private lemma exists_deformation_retract
    (C : ℕ → Type u) [∀ p, AddCommGroup (C p)] [∀ p, Module k (C p)]
    (d : ∀ p, C p →ₗ[k] C (p + 1)) (hd : ∀ p, (d (p + 1)).comp (d p) = 0) :
    let B : ∀ p, Submodule k (C p) := fun | 0 => ⊥ | q + 1 => LinearMap.range (d q)
    let H (p : ℕ) := LinearMap.ker (d p) ⧸ (B p).comap (LinearMap.ker (d p)).subtype
    ∃ (ι : ∀ p, H p →ₗ[k] C p) (π : ∀ p, C p →ₗ[k] H p) (s : ∀ p, C (p + 1) →ₗ[k] C p),
      (∀ p, (d p).comp (ι p) = 0) ∧
      (∀ p, (π (p + 1)).comp (d p) = 0) ∧
      (∀ p, (π p).comp (ι p) = LinearMap.id) ∧
      (∀ x : C 0, s 0 (d 0 x) = x - ι 0 (π 0 x)) ∧
      (∀ p (x : C (p + 1)), d p (s p x) + s (p + 1) (d (p + 1) x) =
        x - ι (p + 1) (π (p + 1) x)) := by
  intro B H
  have hBZ : ∀ p, B p ≤ LinearMap.ker (d p) := fun p ↦ by
    cases p with
    | zero => exact bot_le
    | succ q => rintro _ ⟨x, rfl⟩; exact LinearMap.congr_fun (hd q) x
  choose W hW using fun p ↦ Submodule.exists_isCompl ((B p).comap (LinearMap.ker (d p)).subtype)
  choose L hL using fun p ↦ Submodule.exists_isCompl (LinearMap.ker (d p))
  let qEquiv (p : ℕ) : W p ≃ₗ[k] H p :=
    (((B p).comap (LinearMap.ker (d p)).subtype).quotientEquivOfIsCompl (W p) (hW p)).symm
  let ι (p : ℕ) : H p →ₗ[k] C p :=
    (LinearMap.ker (d p)).subtype.comp ((W p).subtype.comp (qEquiv p).symm.toLinearMap)
  let π (p : ℕ) : C p →ₗ[k] H p :=
    ((B p).comap (LinearMap.ker (d p)).subtype).mkQ.comp
      ((LinearMap.ker (d p)).projectionOnto (L p) (hL p))
  let dEquiv (p : ℕ) : L p ≃ₗ[k] B (p + 1) :=
    LinearEquiv.ofBijective
      (LinearMap.codRestrict (B (p + 1)) ((d p).comp (L p).subtype) fun l ↦ ⟨l.val, rfl⟩)
      ⟨by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        rintro ⟨l, hl⟩ h0
        have hmem : l ∈ LinearMap.ker (d p) ⊓ L p := ⟨congrArg Subtype.val h0, hl⟩
        rw [(hL p).inf_eq_bot] at hmem; exact Subtype.ext hmem,
       by
        rintro ⟨_, x, rfl⟩
        obtain ⟨z, hz, l, hl, hzl⟩ := Submodule.mem_sup.mp
          ((hL p).sup_eq_top ▸ trivial : x ∈ LinearMap.ker (d p) ⊔ L p)
        refine ⟨⟨l, hl⟩, Subtype.ext ?_⟩
        change d p l = d p x; rw [← hzl, map_add, hz, zero_add]⟩
  have hBWL : ∀ p, IsCompl (B (p + 1))
      ((W (p + 1)).map (LinearMap.ker (d (p + 1))).subtype ⊔ L (p + 1)) := fun p ↦ by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxB hxWL
      obtain ⟨w', hw', l, hl, hwl⟩ := Submodule.mem_sup.mp hxWL
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hw'
      have hlZ : l ∈ LinearMap.ker (d (p + 1)) := by
        simpa [← hwl] using sub_mem (hBZ (p + 1) hxB) w.property
      have hl0 : l = 0 := by
        have hm : l ∈ LinearMap.ker (d (p + 1)) ⊓ L (p + 1) := ⟨hlZ, hl⟩
        rwa [(hL (p + 1)).inf_eq_bot] at hm
      subst hl0; simp only [add_zero] at hwl
      have hwB : w ∈ (B (p + 1)).comap (LinearMap.ker (d (p + 1))).subtype := by
        change w.val ∈ B (p + 1)
        have hwx : w.val = x := by simpa using hwl
        rwa [hwx]
      have hw0 : w = 0 := by
        have hm : w ∈ (B (p + 1)).comap (LinearMap.ker (d (p + 1))).subtype ⊓ W (p + 1) :=
          ⟨hwB, hw⟩
        rwa [(hW (p + 1)).inf_eq_bot] at hm
      rw [← hwl, hw0]; rfl
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      obtain ⟨z, hz, l, hl, rfl⟩ := Submodule.mem_sup.mp
        ((hL (p + 1)).sup_eq_top ▸ trivial : x ∈ LinearMap.ker (d (p + 1)) ⊔ L (p + 1))
      obtain ⟨b, hb, w, hw, hbw⟩ := Submodule.mem_sup.mp
        ((hW (p + 1)).sup_eq_top ▸ trivial :
          (⟨z, hz⟩ : LinearMap.ker (d (p + 1))) ∈
            (B (p + 1)).comap (LinearMap.ker (d (p + 1))).subtype ⊔ W (p + 1))
      have hval : z = b.val + w.val := congrArg Subtype.val hbw.symm
      rw [show z + l = b.val + (w.val + l) by rw [hval, add_assoc]]
      exact Submodule.add_mem_sup hb (Submodule.add_mem_sup (Submodule.mem_map_of_mem hw) hl)
  let s (p : ℕ) : C (p + 1) →ₗ[k] C p :=
    (L p).subtype.comp ((dEquiv p).symm.toLinearMap.comp
      ((B (p + 1)).projectionOnto _ (hBWL p)))
  refine ⟨ι, π, s, ?_, ?_, ?_, ?_, ?_⟩
  · intro p; apply LinearMap.ext; intro h; exact ((qEquiv p).symm h).val.property
  · intro p; apply LinearMap.ext; intro x
    have hdx : d p x ∈ LinearMap.ker (d (p + 1)) := LinearMap.congr_fun (hd p) x
    change Submodule.Quotient.mk ((LinearMap.ker (d (p + 1))).projectionOnto (L (p + 1))
      (hL (p + 1)) (d p x)) = 0
    rw [Submodule.projectionOnto_apply_of_mem_left (hL (p + 1)) hdx]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
  · intro p; apply LinearMap.ext; intro h
    change Submodule.Quotient.mk ((LinearMap.ker (d p)).projectionOnto (L p) (hL p)
      ((qEquiv p).symm h).val.val) = h
    rw [Submodule.projectionOnto_apply_left (hL p) ((qEquiv p).symm h).val]
    exact (qEquiv p).apply_symm_apply h
  · intro x
    obtain ⟨z, hz, l, hl, rfl⟩ := Submodule.mem_sup.mp
      ((hL 0).sup_eq_top ▸ trivial : x ∈ LinearMap.ker (d 0) ⊔ L 0)
    have hdl : d 0 (z + l) = d 0 l := by
      have hz0 : d 0 z = 0 := hz
      exact (map_add (d 0) z l).trans ((congrArg (· + d 0 l) hz0).trans (zero_add _))
    have hs : s 0 (d 0 l) = l := by
      change ((dEquiv 0).symm ((B 1).projectionOnto _ (hBWL 0) (d 0 l))).val = l
      rw [Submodule.projectionOnto_apply_of_mem_left (hBWL 0) ⟨l, rfl⟩]
      exact congrArg Subtype.val ((dEquiv 0).symm_apply_apply ⟨l, hl⟩)
    have hιπ : ι 0 (π 0 (z + l)) = z := by
      have hπz : π 0 (z + l) = Submodule.Quotient.mk ⟨z, hz⟩ := by
        change Submodule.Quotient.mk ((LinearMap.ker (d 0)).projectionOnto (L 0) (hL 0)
          (z + l)) = _
        rw [map_add, Submodule.projectionOnto_apply_of_mem_left (hL 0) hz,
          Submodule.projectionOnto_apply_of_mem_right (hL 0) hl, add_zero]
      rw [hπz]
      obtain ⟨b, hb, w, hw, hbw⟩ := Submodule.mem_sup.mp
        ((hW 0).sup_eq_top ▸ trivial :
          (⟨z, hz⟩ : LinearMap.ker (d 0)) ∈
            (B 0).comap (LinearMap.ker (d 0)).subtype ⊔ W 0)
      have hb0 : b = 0 := Subtype.ext (by simpa [B] using hb)
      subst hb0; simp only [zero_add] at hbw
      have hq : (qEquiv 0).symm (Submodule.Quotient.mk ⟨z, hz⟩) = ⟨w, hw⟩ :=
        (qEquiv 0).symm_apply_eq.mpr (by
          change Submodule.Quotient.mk ⟨z, hz⟩ = Submodule.Quotient.mk w; rw [hbw])
      change ((qEquiv 0).symm (Submodule.Quotient.mk ⟨z, hz⟩)).val.val = z
      rw [hq]; exact congrArg Subtype.val hbw
    rw [hdl, hs, hιπ]; abel
  · intro p x
    obtain ⟨z, hz, l, hl, rfl⟩ := Submodule.mem_sup.mp
      ((hL (p + 1)).sup_eq_top ▸ trivial : x ∈ LinearMap.ker (d (p + 1)) ⊔ L (p + 1))
    obtain ⟨b, hb, w, hw, hbw⟩ := Submodule.mem_sup.mp
      ((hW (p + 1)).sup_eq_top ▸ trivial :
        (⟨z, hz⟩ : LinearMap.ker (d (p + 1))) ∈
          (B (p + 1)).comap (LinearMap.ker (d (p + 1))).subtype ⊔ W (p + 1))
    have hx_eq : z + l = b.val + (w.val + l) := by
      rw [show z = b.val + w.val from congrArg Subtype.val hbw.symm, add_assoc]
    rw [hx_eq]
    have hds_b : d p (s p b.val) = b.val := by
      change d p ((dEquiv p).symm ((B (p + 1)).projectionOnto _ (hBWL p) b.val)).val = b.val
      have hb' : b.val ∈ B (p + 1) := hb
      rw [Submodule.projectionOnto_apply_of_mem_left (hBWL p) hb']
      exact congrArg Subtype.val ((dEquiv p).apply_symm_apply ⟨b.val, hb'⟩)
    have hs_wl : s p (w.val + l) = 0 := by
      have hmem : w.val + l ∈ (W (p + 1)).map (LinearMap.ker (d (p + 1))).subtype ⊔ L (p + 1) :=
        Submodule.add_mem_sup (Submodule.mem_map_of_mem hw) hl
      change ((dEquiv p).symm ((B (p + 1)).projectionOnto _ (hBWL p) (w.val + l))).val = 0
      rw [Submodule.projectionOnto_apply_of_mem_right (hBWL p) hmem, map_zero]; rfl
    have hsd_l : s (p + 1) (d (p + 1) l) = l := by
      change ((dEquiv (p + 1)).symm ((B (p + 2)).projectionOnto _ (hBWL (p + 1))
        (d (p + 1) l))).val = l
      rw [Submodule.projectionOnto_apply_of_mem_left (hBWL (p + 1)) ⟨l, rfl⟩]
      exact congrArg Subtype.val ((dEquiv (p + 1)).symm_apply_apply ⟨l, hl⟩)
    have hιπ : ι (p + 1) (π (p + 1) (b.val + (w.val + l))) = w.val := by
      have hπv : π (p + 1) (b.val + (w.val + l)) = Submodule.Quotient.mk w := by
        change Submodule.Quotient.mk ((LinearMap.ker (d (p + 1))).projectionOnto (L (p + 1))
          (hL (p + 1)) (b.val + (w.val + l))) = _
        rw [map_add, map_add, Submodule.projectionOnto_apply_left (hL (p + 1)) b,
          Submodule.projectionOnto_apply_left (hL (p + 1)) w,
          Submodule.projectionOnto_apply_of_mem_right (hL (p + 1)) hl, add_zero,
          Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero _).mpr hb, zero_add]
      rw [hπv]
      change ((qEquiv (p + 1)).symm (qEquiv (p + 1) ⟨w, hw⟩)).val.val = w.val
      rw [(qEquiv (p + 1)).symm_apply_apply]
    have hdb : d (p + 1) b.val = 0 := b.property
    have hdw : d (p + 1) w.val = 0 := w.property
    have hds_wl : d p (s p (w.val + l)) = 0 := by rw [hs_wl, map_zero]
    rw [map_add (s p), map_add (d p) (s p b.val) (s p (w.val + l)), hds_b, hds_wl, add_zero,
      map_add (d (p + 1)) b.val (w.val + l), map_add (d (p + 1)) w.val l,
      hdb, hdw, zero_add, zero_add, hsd_l, hιπ]; abel

/-- Differential of the tensor product of two `ℕ`-indexed cochain complexes. -/
def tensorDiff {C₁ C₂ : ℕ → Type u}
    [∀ p, AddCommGroup (C₁ p)] [∀ p, Module k (C₁ p)]
    [∀ p, AddCommGroup (C₂ p)] [∀ p, Module k (C₂ p)]
    (d₁ : ∀ p, C₁ p →ₗ[k] C₁ (p + 1)) (d₂ : ∀ p, C₂ p →ₗ[k] C₂ (p + 1)) (m : ℕ) :
    (∀ p : Fin (m + 1), C₁ p.val ⊗[k] C₂ (m - p.val)) →ₗ[k]
    (∀ p : Fin (m + 2), C₁ p.val ⊗[k] C₂ (m + 1 - p.val)) where
  toFun t r :=
    (if h : 0 < r.val then
      tcast (k := k) (by omega : r.val - 1 + 1 = r.val)
        (by omega : m - (r.val - 1) = m + 1 - r.val)
        (TensorProduct.map (d₁ (r.val - 1)) LinearMap.id (t ⟨r.val - 1, by omega⟩))
     else 0) +
    (if h : r.val ≤ m then
      (-1 : k) ^ r.val •
        tcast (k := k) rfl (by omega : m - r.val + 1 = m + 1 - r.val)
          (TensorProduct.map LinearMap.id (d₂ (m - r.val)) (t ⟨r.val, by omega⟩))
     else 0)
  map_add' x y := by
    funext r; simp only [Pi.add_apply]
    by_cases h1 : 0 < r.val <;> by_cases h2 : r.val ≤ m <;>
      simp only [h1, h2, ↓reduceDIte, map_add, smul_add, add_zero, zero_add]
    exact add_add_add_comm _ _ _ _
  map_smul' c x := by
    funext r; simp only [Pi.smul_apply, RingHom.id_apply]
    by_cases h1 : 0 < r.val <;> by_cases h2 : r.val ≤ m <;>
      simp only [h1, h2, ↓reduceDIte, map_smul, smul_add, smul_zero, add_zero, zero_add,
        smul_comm ((-1 : k) ^ r.val) c]

private def tget {C₁ C₂ : ℕ → Type u}
    [∀ p, AddCommGroup (C₁ p)] [∀ p, Module k (C₁ p)]
    [∀ p, AddCommGroup (C₂ p)] [∀ p, Module k (C₂ p)]
    {m : ℕ} (t : ∀ p : Fin (m + 1), C₁ p.val ⊗[k] C₂ (m - p.val))
    (p q : ℕ) (h : p + q = m) : C₁ p ⊗[k] C₂ q :=
  tcast (k := k) rfl (by omega : m - p = q) (t ⟨p, by omega⟩)

private def tensorHomotopy {C₁ C₂ : ℕ → Type u}
    [∀ p, AddCommGroup (C₁ p)] [∀ p, Module k (C₁ p)]
    [∀ p, AddCommGroup (C₂ p)] [∀ p, Module k (C₂ p)]
    (P₁ : ∀ p, C₁ p →ₗ[k] C₁ p)
    (s₁ : ∀ p, C₁ (p + 1) →ₗ[k] C₁ p) (s₂ : ∀ q, C₂ (q + 1) →ₗ[k] C₂ q) (m : ℕ) :
    (∀ p : Fin (m + 2), C₁ p.val ⊗[k] C₂ (m + 1 - p.val)) →ₗ[k]
    (∀ p : Fin (m + 1), C₁ p.val ⊗[k] C₂ (m - p.val)) where
  toFun t r :=
    tcast (k := k) rfl (by omega : m + 1 - (r.val + 1) = m - r.val)
      (TensorProduct.map (s₁ r.val) LinearMap.id (t ⟨r.val + 1, by omega⟩)) +
    (-1 : k) ^ r.val •
      TensorProduct.map (P₁ r.val) (s₂ (m - r.val))
        (tcast (k := k) rfl (by omega : m + 1 - r.val = m - r.val + 1)
          (t ⟨r.val, by omega⟩))
  map_add' x y := by
    funext r; simp only [Pi.add_apply, map_add, smul_add]; exact add_add_add_comm _ _ _ _
  map_smul' c x := by
    funext r; simp only [Pi.smul_apply, RingHom.id_apply, map_smul, smul_add,
      smul_comm ((-1 : k) ^ r.val) c]

private lemma tget_dT_zero_succ {C₁ C₂ : ℕ → Type u}
    [∀ p, AddCommGroup (C₁ p)] [∀ p, Module k (C₁ p)]
    [∀ p, AddCommGroup (C₂ p)] [∀ p, Module k (C₂ p)]
    (d₁ : ∀ p, C₁ p →ₗ[k] C₁ (p + 1)) (d₂ : ∀ q, C₂ q →ₗ[k] C₂ (q + 1))
    {m q : ℕ} (t : ∀ p : Fin (m + 1), C₁ p.val ⊗[k] C₂ (m - p.val)) (h : 0 + (q + 1) = m + 1) :
    tget (tensorDiff d₁ d₂ m t) 0 (q + 1) h =
      TensorProduct.map LinearMap.id (d₂ q) (tget t 0 q (by omega)) := by
  dsimp only [tget, tensorDiff, LinearMap.coe_mk, AddHom.coe_mk]
  have hm : 0 ≤ m := Nat.zero_le m
  simp only [Nat.lt_irrefl, ↓reduceDIte, zero_add, hm, pow_zero, one_smul, tcast_trans]
  exact tcast_map_right d₂ (by omega : m - 0 = q) (t ⟨0, by omega⟩)

private lemma tget_dT_succ_zero {C₁ C₂ : ℕ → Type u}
    [∀ p, AddCommGroup (C₁ p)] [∀ p, Module k (C₁ p)]
    [∀ p, AddCommGroup (C₂ p)] [∀ p, Module k (C₂ p)]
    (d₁ : ∀ p, C₁ p →ₗ[k] C₁ (p + 1)) (d₂ : ∀ q, C₂ q →ₗ[k] C₂ (q + 1))
    {m p : ℕ} (t : ∀ r : Fin (m + 1), C₁ r.val ⊗[k] C₂ (m - r.val)) (h : (p + 1) + 0 = m + 1) :
    tget (tensorDiff d₁ d₂ m t) (p + 1) 0 h =
      TensorProduct.map (d₁ p) LinearMap.id (tget t p 0 (by omega)) := by
  dsimp only [tget, tensorDiff, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Nat.succ_pos p, show ¬(p + 1 ≤ m) by omega, ↓reduceDIte, add_zero, tcast_trans]
  exact tcast_map_left d₁ rfl (by omega : m - p = 0) (t ⟨p, by omega⟩)

private lemma tget_dT_succ_succ {C₁ C₂ : ℕ → Type u}
    [∀ p, AddCommGroup (C₁ p)] [∀ p, Module k (C₁ p)]
    [∀ p, AddCommGroup (C₂ p)] [∀ p, Module k (C₂ p)]
    (d₁ : ∀ p, C₁ p →ₗ[k] C₁ (p + 1)) (d₂ : ∀ q, C₂ q →ₗ[k] C₂ (q + 1))
    {m p q : ℕ} (t : ∀ r : Fin (m + 1), C₁ r.val ⊗[k] C₂ (m - r.val))
    (h : (p + 1) + (q + 1) = m + 1) :
    tget (tensorDiff d₁ d₂ m t) (p + 1) (q + 1) h =
      TensorProduct.map (d₁ p) LinearMap.id (tget t p (q + 1) (by omega)) +
      (-1 : k) ^ (p + 1) •
        TensorProduct.map LinearMap.id (d₂ q) (tget t (p + 1) q (by omega)) := by
  dsimp only [tget, tensorDiff, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Nat.succ_pos p, show p + 1 ≤ m by omega, ↓reduceDIte, map_add, map_smul, tcast_trans]
  congr 1
  · exact tcast_map_left d₁ rfl (by omega : m - p = q + 1) (t ⟨p, by omega⟩)
  · congr 1
    exact tcast_map_right d₂ (by omega : m - (p + 1) = q) (t ⟨p + 1, by omega⟩)

private lemma tget_sT {C₁ C₂ : ℕ → Type u}
    [∀ p, AddCommGroup (C₁ p)] [∀ p, Module k (C₁ p)]
    [∀ p, AddCommGroup (C₂ p)] [∀ p, Module k (C₂ p)]
    (P₁ : ∀ p, C₁ p →ₗ[k] C₁ p)
    (s₁ : ∀ p, C₁ (p + 1) →ₗ[k] C₁ p) (s₂ : ∀ q, C₂ (q + 1) →ₗ[k] C₂ q)
    {m p q : ℕ} (t : ∀ r : Fin (m + 2), C₁ r.val ⊗[k] C₂ (m + 1 - r.val)) (h : p + q = m) :
    tget (tensorHomotopy P₁ s₁ s₂ m t) p q h =
      TensorProduct.map (s₁ p) LinearMap.id (tget t (p + 1) q (by omega)) +
      (-1 : k) ^ p • TensorProduct.map (P₁ p) (s₂ q) (tget t p (q + 1) (by omega)) := by
  dsimp only [tget, tensorHomotopy, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [map_add, map_smul, tcast_trans]
  congr 1
  · exact tcast_map_s1 (s₁ p) (by omega : m + 1 - (p + 1) = q) (t ⟨p + 1, by omega⟩)
  · congr 1
    rw [tcast_map_s2 (P₁ p) s₂ (by omega : m - p = q), tcast_trans]

private lemma tensorComplex_homotopy {C₁ C₂ : ℕ → Type u}
    [∀ p, AddCommGroup (C₁ p)] [∀ p, Module k (C₁ p)]
    [∀ p, AddCommGroup (C₂ p)] [∀ p, Module k (C₂ p)]
    (d₁ : ∀ p, C₁ p →ₗ[k] C₁ (p + 1)) (d₂ : ∀ q, C₂ q →ₗ[k] C₂ (q + 1))
    (P₁ : ∀ p, C₁ p →ₗ[k] C₁ p) (P₂ : ∀ q, C₂ q →ₗ[k] C₂ q)
    (s₁ : ∀ p, C₁ (p + 1) →ₗ[k] C₁ p) (s₂ : ∀ q, C₂ (q + 1) →ₗ[k] C₂ q)
    (hkillL : ∀ p, (d₁ p).comp (P₁ p) = 0)
    (hkillR : ∀ p, (P₁ (p + 1)).comp (d₁ p) = 0)
    (hs₁0 : ∀ x : C₁ 0, s₁ 0 (d₁ 0 x) = x - P₁ 0 x)
    (hs₁ : ∀ p (x : C₁ (p + 1)), d₁ p (s₁ p x) + s₁ (p + 1) (d₁ (p + 1) x) = x - P₁ (p + 1) x)
    (hs₂0 : ∀ y : C₂ 0, s₂ 0 (d₂ 0 y) = y - P₂ 0 y)
    (hs₂ : ∀ q (y : C₂ (q + 1)), d₂ q (s₂ q y) + s₂ (q + 1) (d₂ (q + 1) y) = y - P₂ (q + 1) y)
    {m p q : ℕ} (t : ∀ r : Fin (m + 2), C₁ r.val ⊗[k] C₂ (m + 1 - r.val)) (h : p + q = m + 1) :
    tget (tensorDiff d₁ d₂ m (tensorHomotopy P₁ s₁ s₂ m t)) p q h +
      tget (tensorHomotopy P₁ s₁ s₂ (m + 1) (tensorDiff d₁ d₂ (m + 1) t)) p q h =
      tget t p q h - TensorProduct.map (P₁ p) (P₂ q) (tget t p q h) := by
  have hsq : ∀ n : ℕ, (-1 : k) ^ n * (-1 : k) ^ n = 1 := fun n ↦ by
    rw [← mul_pow]; norm_num
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q =>
      rw [tget_dT_zero_succ d₁ d₂ _ h, tget_sT P₁ s₁ s₂ t (by omega : 0 + q = m),
        tget_sT P₁ s₁ s₂ _ h, tget_dT_succ_succ d₁ d₂ t (by omega : 1 + (q + 1) = m + 2),
        tget_dT_zero_succ d₁ d₂ t (by omega : 0 + (q + 2) = m + 2)]
      simp only [map_add, map_neg, pow_zero, one_smul, zero_add, pow_one, neg_one_smul,
        tmap_tmap, LinearMap.comp_id, LinearMap.id_comp]
      rw [show ∀ {M : Type u} [AddCommGroup M] (a b c d : M),
          a + b + (c + -a + d) = c + (b + d) from fun _ _ _ _ ↦ by abel]
      refine TensorProduct.inductionOn (tget t 0 (q + 1) h) (fun x y ↦ ?_) (fun _ _ hx hy ↦ by
        simp only [map_add]
        rw [show ∀ {M : Type u} [AddCommGroup M] (u₁ u₂ v₁ v₂ w₁ w₂ : M),
            u₁ + u₂ + (v₁ + v₂ + (w₁ + w₂)) =
              (u₁ + (v₁ + w₁)) + (u₂ + (v₂ + w₂)) from fun _ _ _ _ _ _ ↦ by abel]
        rw [hx, hy]; abel)
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply, hs₁0 x,
        TensorProduct.sub_tmul, ← TensorProduct.tmul_add, hs₂ q y, TensorProduct.tmul_sub]
      abel
  | succ p =>
    cases q with
    | zero =>
      rw [tget_dT_succ_zero d₁ d₂ _ h, tget_sT P₁ s₁ s₂ t (by omega : p + 0 = m),
        tget_sT P₁ s₁ s₂ _ h, tget_dT_succ_zero d₁ d₂ t (by omega : (p + 2) + 0 = m + 2),
        tget_dT_succ_succ d₁ d₂ t (by omega : (p + 1) + 1 = m + 2)]
      simp only [map_add, map_smul, smul_smul, hsq, one_smul, tmap_tmap, hkillL, hkillR,
        TensorProduct.map_zero_left, LinearMap.zero_apply, smul_zero, add_zero, zero_add,
        LinearMap.comp_id]
      refine TensorProduct.inductionOn (tget t (p + 1) 0 h) (fun x y ↦ ?_) (fun _ _ hx hy ↦ by
        simp only [map_add]
        have hadd := congrArg₂ (· + ·) hx hy
        rw [sub_add_sub_comm] at hadd
        rw [← hadd]; abel)
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply, hs₂0 y,
        TensorProduct.tmul_sub, ← add_assoc, ← TensorProduct.add_tmul, hs₁ p x,
        TensorProduct.sub_tmul]
      abel
    | succ q =>
      rw [tget_dT_succ_succ d₁ d₂ _ h, tget_sT P₁ s₁ s₂ t (by omega : p + (q + 1) = m),
        tget_sT P₁ s₁ s₂ t (by omega : (p + 1) + q = m), tget_sT P₁ s₁ s₂ _ h,
        tget_dT_succ_succ d₁ d₂ t (by omega : (p + 2) + (q + 1) = m + 2),
        tget_dT_succ_succ d₁ d₂ t (by omega : (p + 1) + (q + 2) = m + 2)]
      simp only [map_add, map_smul, smul_add, smul_smul, hsq, one_smul, tmap_tmap, hkillL, hkillR,
        TensorProduct.map_zero_left, LinearMap.zero_apply, smul_zero, add_zero, zero_add,
        LinearMap.comp_id, LinearMap.id_comp]
      rw [show (-1 : k) ^ (p + 2) = -(-1 : k) ^ (p + 1) by rw [pow_succ]; ring, neg_smul]
      rw [show ∀ {M : Type u} [AddCommGroup M] (a b c d e : M),
          a + (b + c) + (d + -b + e) = (a + d) + (c + e) from fun _ _ _ _ _ ↦ by abel]
      refine TensorProduct.inductionOn (tget t (p + 1) (q + 1) h) (fun x y ↦ ?_)
        (fun _ _ hx hy ↦ by
          simp only [map_add]
          have hadd := congrArg₂ (· + ·) hx hy
          rw [sub_add_sub_comm] at hadd
          rw [← hadd]; abel)
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply,
        ← TensorProduct.add_tmul, ← TensorProduct.tmul_add, hs₁ p x, hs₂ q y,
        TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel

/-- General finite-dimensional Künneth formula over a field `k`. -/
theorem kunneth_finrank
    (C₁ C₂ : ℕ → Type u)
    [∀ p, AddCommGroup (C₁ p)] [∀ p, Module k (C₁ p)] [∀ p, Module.Finite k (C₁ p)]
    [∀ p, AddCommGroup (C₂ p)] [∀ p, Module k (C₂ p)] [∀ p, Module.Finite k (C₂ p)]
    (d₁ : ∀ p, C₁ p →ₗ[k] C₁ (p + 1)) (hd₁ : ∀ p, (d₁ (p + 1)).comp (d₁ p) = 0)
    (d₂ : ∀ p, C₂ p →ₗ[k] C₂ (p + 1)) (hd₂ : ∀ p, (d₂ (p + 1)).comp (d₂ p) = 0) (n : ℕ) :
    let B₁ : ∀ p, Submodule k (C₁ p) := fun | 0 => ⊥ | q + 1 => LinearMap.range (d₁ q)
    let B₂ : ∀ p, Submodule k (C₂ p) := fun | 0 => ⊥ | q + 1 => LinearMap.range (d₂ q)
    let H₁ (p : ℕ) := LinearMap.ker (d₁ p) ⧸ (B₁ p).comap (LinearMap.ker (d₁ p)).subtype
    let H₂ (p : ℕ) := LinearMap.ker (d₂ p) ⧸ (B₂ p).comap (LinearMap.ker (d₂ p)).subtype
    let dT := tensorDiff d₁ d₂
    let BT : ∀ m, Submodule k (∀ p : Fin (m + 1), C₁ p.val ⊗[k] C₂ (m - p.val)) :=
      fun | 0 => ⊥ | m + 1 => LinearMap.range (dT m)
    Module.finrank k (LinearMap.ker (dT n) ⧸ (BT n).comap (LinearMap.ker (dT n)).subtype) =
      ∑ p : Fin (n + 1), Module.finrank k (H₁ p.val) * Module.finrank k (H₂ (n - p.val)) := by
  intro B₁ B₂ H₁ H₂ dT BT
  obtain ⟨ι₁, π₁, s₁, hι₁, hπ₁, hπι₁, hs₁0, hs₁⟩ := exists_deformation_retract C₁ d₁ hd₁
  obtain ⟨ι₂, π₂, s₂, hι₂, hπ₂, hπι₂, hs₂0, hs₂⟩ := exists_deformation_retract C₂ d₂ hd₂
  let HT (m : ℕ) := ∀ p : Fin (m + 1), H₁ p.val ⊗[k] H₂ (m - p.val)
  let T (m : ℕ) := ∀ p : Fin (m + 1), C₁ p.val ⊗[k] C₂ (m - p.val)
  let ιT (m : ℕ) : HT m →ₗ[k] T m :=
    { toFun := fun h p ↦ TensorProduct.map (ι₁ p.val) (ι₂ (m - p.val)) (h p)
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun r h ↦ funext fun p ↦
        (TensorProduct.map (ι₁ p.val) (ι₂ (m - p.val))).map_smul r (h p) }
  let πT (m : ℕ) : T m →ₗ[k] HT m :=
    { toFun := fun t p ↦ TensorProduct.map (π₁ p.val) (π₂ (m - p.val)) (t p)
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun r t ↦ funext fun p ↦
        (TensorProduct.map (π₁ p.val) (π₂ (m - p.val))).map_smul r (t p) }
  let sT := tensorHomotopy (fun p ↦ (ι₁ p).comp (π₁ p)) s₁ s₂
  have hπT_ιT : ∀ m, (πT m).comp (ιT m) = LinearMap.id := fun m ↦ by
    apply LinearMap.ext; intro h; funext p
    have hc := LinearMap.congr_fun
      (TensorProduct.map_comp (π₁ p.val) (π₂ (m - p.val)) (ι₁ p.val) (ι₂ (m - p.val))).symm (h p)
    change TensorProduct.map (π₁ p.val) (π₂ (m - p.val))
      (TensorProduct.map (ι₁ p.val) (ι₂ (m - p.val)) (h p)) = h p
    refine hc.trans ?_
    rw [hπι₁, hπι₂, TensorProduct.map_id]; rfl
  have hdT_ιT : ∀ m, (dT m).comp (ιT m) = 0 := fun m ↦ by
    apply LinearMap.ext; intro h; funext r
    dsimp only [dT, ιT, tensorDiff, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.zero_apply, Pi.zero_apply]
    have h1 : (if h1 : 0 < r.val then
        tcast (k := k) (by omega : r.val - 1 + 1 = r.val)
          (by omega : m - (r.val - 1) = m + 1 - r.val)
          (TensorProduct.map (d₁ (r.val - 1)) LinearMap.id
            (TensorProduct.map (ι₁ (r.val - 1)) (ι₂ (m - (r.val - 1)))
              (h ⟨r.val - 1, by omega⟩))) else 0) = 0 := by
      split_ifs with h1
      · have hc : TensorProduct.map (d₁ (r.val - 1)) LinearMap.id
            (TensorProduct.map (ι₁ (r.val - 1)) (ι₂ (m - (r.val - 1)))
              (h ⟨r.val - 1, by omega⟩)) =
            TensorProduct.map ((d₁ (r.val - 1)).comp (ι₁ (r.val - 1)))
              (LinearMap.id.comp (ι₂ (m - (r.val - 1)))) (h ⟨r.val - 1, by omega⟩) :=
          LinearMap.congr_fun
            (TensorProduct.map_comp (d₁ (r.val - 1)) LinearMap.id
              (ι₁ (r.val - 1)) (ι₂ (m - (r.val - 1)))).symm (h ⟨r.val - 1, by omega⟩)
        rw [hc, hι₁, LinearMap.id_comp, TensorProduct.map_zero_left]
        exact map_zero _
      · rfl
    have h2 : (if h2 : r.val ≤ m then
        (-1 : k) ^ r.val • tcast (k := k) rfl (by omega : m - r.val + 1 = m + 1 - r.val)
          (TensorProduct.map LinearMap.id (d₂ (m - r.val))
            (TensorProduct.map (ι₁ r.val) (ι₂ (m - r.val)) (h ⟨r.val, by omega⟩))) else 0) = 0 := by
      split_ifs with h2
      · have hc : TensorProduct.map LinearMap.id (d₂ (m - r.val))
            (TensorProduct.map (ι₁ r.val) (ι₂ (m - r.val)) (h ⟨r.val, by omega⟩)) =
            TensorProduct.map (LinearMap.id.comp (ι₁ r.val))
              ((d₂ (m - r.val)).comp (ι₂ (m - r.val))) (h ⟨r.val, by omega⟩) :=
          LinearMap.congr_fun
            (TensorProduct.map_comp LinearMap.id (d₂ (m - r.val))
              (ι₁ r.val) (ι₂ (m - r.val))).symm (h ⟨r.val, by omega⟩)
        rw [hc, LinearMap.id_comp, hι₂, TensorProduct.map_zero_right]
        change (-1 : k) ^ r.val • (tcast (k := k) rfl _ (0 : C₁ r.val ⊗[k] C₂ (m - r.val + 1))) = 0
        rw [map_zero, smul_zero]
      · rfl
    rw [h1, h2, add_zero]
  have hπT_dT : ∀ m, (πT (m + 1)).comp (dT m) = 0 := fun m ↦ by
    apply LinearMap.ext; intro t; funext r
    rcases r with ⟨rv, hrv⟩
    change TensorProduct.map (π₁ rv) (π₂ (m + 1 - rv)) (dT m t ⟨rv, hrv⟩) = 0
    cases rv with
    | zero =>
      have hg := tget_dT_zero_succ d₁ d₂ t (by omega : 0 + (m + 1) = m + 1)
      change TensorProduct.map (π₁ 0) (π₂ (m + 1)) (tget (dT m t) 0 (m + 1) (by omega)) = 0
      rw [hg, tmap_tmap, LinearMap.comp_id, hπ₂, TensorProduct.map_zero_right, LinearMap.zero_apply]
    | succ p =>
      by_cases hle : p + 1 ≤ m
      · obtain ⟨q', hq'⟩ : ∃ q', m - p = q' + 1 := ⟨m - p - 1, by omega⟩
        have hgoal : ∀ (r : ℕ) (hr : r = m - p) (hr' : (p + 1) + r = m + 1),
            TensorProduct.map (π₁ (p + 1)) (π₂ r) (tget (dT m t) (p + 1) r hr') = 0 := by
          intro r hr hr'; have hrq : r = q' + 1 := hr.trans hq'; subst hrq
          rw [tget_dT_succ_succ d₁ d₂ t hr', map_add, map_smul,
            tmap_tmap, hπ₁, TensorProduct.map_zero_left, LinearMap.zero_apply,
            tmap_tmap, LinearMap.comp_id, hπ₂, TensorProduct.map_zero_right,
            LinearMap.zero_apply, smul_zero, add_zero]
        exact hgoal (m + 1 - (p + 1)) (Nat.succ_sub_succ m p) (by omega)
      · have hp_eq : p = m := by omega
        subst p
        have hgoal : ∀ (r : ℕ) (hr : r = 0) (hr' : (m + 1) + r = m + 1),
            TensorProduct.map (π₁ (m + 1)) (π₂ r) (tget (dT m t) (m + 1) r hr') = 0 := by
          intro r hr hr'; subst hr
          rw [tget_dT_succ_zero d₁ d₂ t hr', tmap_tmap, hπ₁,
            TensorProduct.map_zero_left, LinearMap.zero_apply]
        exact hgoal (m + 1 - (m + 1)) (Nat.sub_self _) (by omega)
  have hhom : ∀ (t : T n), dT n t = 0 →
      (match n with | 0 => 0 | m + 1 => dT m (sT m t)) = t - ιT n (πT n t) := by
    intro t ht
    cases n with
    | zero =>
      funext r
      have hr : r = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp r.isLt)
      subst hr
      have ht0 : TensorProduct.map (d₁ 0) LinearMap.id (t ⟨0, Nat.zero_lt_succ 0⟩) = 0 := by
        simpa [dT, tensorDiff] using congrFun ht ⟨1, by omega⟩
      have ht1 : TensorProduct.map LinearMap.id (d₂ 0) (t ⟨0, Nat.zero_lt_succ 0⟩) = 0 := by
        simpa [dT, tensorDiff] using congrFun ht ⟨0, by omega⟩
      have hcalc : t ⟨0, Nat.zero_lt_succ 0⟩ -
          TensorProduct.map ((ι₁ 0).comp (π₁ 0)) ((ι₂ 0).comp (π₂ 0))
            (t ⟨0, Nat.zero_lt_succ 0⟩) =
          TensorProduct.map (s₁ 0) LinearMap.id
            (TensorProduct.map (d₁ 0) LinearMap.id (t ⟨0, Nat.zero_lt_succ 0⟩)) +
          TensorProduct.map ((ι₁ 0).comp (π₁ 0)) (s₂ 0)
            (TensorProduct.map LinearMap.id (d₂ 0) (t ⟨0, Nat.zero_lt_succ 0⟩)) := by
        rw [tmap_tmap, tmap_tmap, LinearMap.comp_id, LinearMap.comp_id]
        refine TensorProduct.inductionOn (t ⟨0, Nat.zero_lt_succ 0⟩) (fun x y ↦ ?_)
          (fun _ _ hx hy ↦ by
            simp only [map_add]; apply sub_eq_zero.mp
            rw [← sub_eq_zero.mpr (congrArg₂ (· + ·) hx hy)]; abel)
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply,
          hs₁0 x, hs₂0 y, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
        abel
      rw [ht0, ht1, map_zero, map_zero, add_zero] at hcalc
      change 0 = t ⟨0, Nat.zero_lt_succ 0⟩ -
        TensorProduct.map (ι₁ 0) (ι₂ 0) (TensorProduct.map (π₁ 0) (π₂ 0)
          (t ⟨0, Nat.zero_lt_succ 0⟩))
      rw [tmap_tmap]; exact hcalc.symm
    | succ m =>
      funext r
      have hstep := tensorComplex_homotopy d₁ d₂
        (fun p ↦ (ι₁ p).comp (π₁ p)) (fun q ↦ (ι₂ q).comp (π₂ q)) s₁ s₂
        (fun p ↦ by rw [← LinearMap.comp_assoc, hι₁, LinearMap.zero_comp])
        (fun p ↦ by rw [LinearMap.comp_assoc, hπ₁, LinearMap.comp_zero])
        hs₁0 hs₁ hs₂0 hs₂ t (by omega : r.val + (m + 1 - r.val) = m + 1)
      have ht0 : tensorDiff d₁ d₂ (m + 1) t = 0 := ht
      rw [ht0, map_zero] at hstep
      change dT m (sT m t) r = t r - TensorProduct.map (ι₁ r.val) (ι₂ (m + 1 - r.val))
        (TensorProduct.map (π₁ r.val) (π₂ (m + 1 - r.val)) (t r))
      rw [tmap_tmap]; exact (add_zero _).symm.trans hstep
  have hfin : Module.finrank k
      (LinearMap.ker (dT n) ⧸ (BT n).comap (LinearMap.ker (dT n)).subtype) =
      Module.finrank k (HT n) := by
    let f : HT n →ₗ[k] LinearMap.ker (dT n) ⧸ (BT n).comap (LinearMap.ker (dT n)).subtype :=
      ((BT n).comap (LinearMap.ker (dT n)).subtype).mkQ.comp
        (LinearMap.codRestrict (LinearMap.ker (dT n)) (ιT n) fun h ↦
          LinearMap.congr_fun (hdT_ιT n) h)
    refine (LinearEquiv.ofBijective f ⟨?_, ?_⟩).symm.finrank_eq
    · rw [injective_iff_map_eq_zero]
      intro h hh
      change Submodule.Quotient.mk
          (⟨ιT n h, LinearMap.congr_fun (hdT_ιT n) h⟩ : LinearMap.ker (dT n)) = 0 at hh
      have hmem : ιT n h ∈ BT n :=
        (Submodule.Quotient.mk_eq_zero ((BT n).comap (LinearMap.ker (dT n)).subtype)).mp hh
      have hzero : πT n (ιT n h) = 0 := by
        cases n with
        | zero => change ιT 0 h = 0 at hmem; rw [hmem, map_zero]
        | succ m => obtain ⟨w, hw⟩ := hmem; rw [← hw]; exact LinearMap.congr_fun (hπT_dT m) w
      have hpi := LinearMap.congr_fun (hπT_ιT n) h
      rwa [show πT n (ιT n h) = h from hpi] at hzero
    · intro q
      obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      refine ⟨πT n z, ?_⟩
      change Submodule.Quotient.mk
          (⟨ιT n (πT n z), LinearMap.congr_fun (hdT_ιT n) (πT n z)⟩ : LinearMap.ker (dT n)) =
        Submodule.Quotient.mk (⟨z, hz⟩ : LinearMap.ker (dT n))
      rw [eq_comm, Submodule.Quotient.eq]
      change z - ιT n (πT n z) ∈ BT n
      rw [← hhom z hz]
      cases n with
      | zero => exact Submodule.zero_mem ⊥
      | succ m => exact ⟨sT m z, rfl⟩
  rw [hfin]
  have : ∀ p, Module.Finite k (H₁ p) := fun _ ↦ inferInstance
  have : ∀ p, Module.Finite k (H₂ p) := fun _ ↦ inferInstance
  have : ∀ i : Fin (n + 1), Module.Finite k (H₁ i.val ⊗[k] H₂ (n - i.val)) := fun i ↦
    Module.Finite.of_basis
      ((Module.finBasis k (H₁ i.val)).tensorProduct (Module.finBasis k (H₂ (n - i.val))))
  calc Module.finrank k (HT n)
      = ∑ p : Fin (n + 1), Module.finrank k (H₁ p.val ⊗[k] H₂ (n - p.val)) :=
        Module.finrank_pi_fintype k
    _ = ∑ p : Fin (n + 1), Module.finrank k (H₁ p.val) * Module.finrank k (H₂ (n - p.val)) :=
        Finset.sum_congr rfl fun p _ ↦ Module.finrank_tensorProduct

end KunnethEngine

end LieModule.Cohomology
