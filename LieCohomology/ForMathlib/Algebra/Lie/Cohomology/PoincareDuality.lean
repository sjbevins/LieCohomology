/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.AltFinrank
public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.CohomologyRing
public import Mathlib.Algebra.Lie.Engel
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Trace

/-!
# Poincaré duality for unimodular Lie algebras

For a finite-dimensional Lie algebra `L` of dimension `d` over any field `k`, we prove:

* `LieModule.Cohomology.IsUnimodular`: `∀ x : L, LinearMap.trace k L (LieAlgebra.ad k L x) = 0`.
* `LieModule.Cohomology.isUnimodular_of_isNilpotent`: every finite-dimensional nilpotent Lie
  algebra is unimodular (characteristic-free via `LinearMap.isNilpotent_trace_of_isNilpotent`).
* `LieModule.Cohomology.finrank_ceCohomology_top_eq_one_iff_isUnimodular`:
  `finrank k H^d(L, k) = 1 ↔ IsUnimodular k L`.
* `LieModule.Cohomology.ceCohomology_poincare_duality`: under `IsUnimodular k L`,
  `finrank k H^p(L, k) = finrank k H^{d - p}(L, k)` for all `p ≤ d`.

The duality proof uses the scalar cup pairing `scalarCup`, the graded Leibniz rule
`ceDifferential_cupProduct`, and Cartan's magic formula, working uniformly over every field `k`
(including characteristic `2`).
-/

@[expose] public section

universe u

namespace LieModule.Cohomology

section Unimodular

/-- A Lie algebra `L` over a field `k` is unimodular if `tr(ad x) = 0` for all `x ∈ L`. -/
def IsUnimodular (k : Type u) [Field k] (L : Type u) [LieRing L] [LieAlgebra k L] : Prop :=
  ∀ x : L, LinearMap.trace k L (LieAlgebra.ad k L x) = 0

/-- Every finite-dimensional nilpotent Lie algebra over a field is unimodular. -/
theorem isUnimodular_of_isNilpotent (k : Type u) [Field k] (L : Type u)
    [LieRing L] [LieAlgebra k L] [Module.Finite k L] [LieRing.IsNilpotent L] :
    IsUnimodular k L := by
  intro x
  have had : _root_.IsNilpotent (LieAlgebra.ad k L x) :=
    (LieAlgebra.isNilpotent_iff_forall (R := k) (L := L)).mp inferInstance x
  exact (LinearMap.isNilpotent_trace_of_isNilpotent had).eq_zero

/-- Dimension of scalar `p`-cochains on a finite-dimensional Lie algebra. -/
theorem finrank_cochain_eq_choose (k : Type u) [Field k] (L : Type u)
    [LieRing L] [LieAlgebra k L] [Module.Finite k L] (p : ℕ) :
    Module.finrank k (cochain k L k p) = Nat.choose (Module.finrank k L) p := by
  let e : L ≃ₗ[k] (Fin (Module.finrank k L) → k) := (Module.finBasis k L).equivFun
  let ec : ((Fin (Module.finrank k L) → k) [⋀^Fin p]→ₗ[k] k) ≃ₗ[k] cochain k L k p :=
    { toFun := fun β ↦ β.compLinearMap e.toLinearMap
      invFun := fun α ↦ α.compLinearMap e.symm.toLinearMap
      left_inv := fun β ↦ by ext v; simp
      right_inv := fun α ↦ by ext v; simp
      map_add' := fun _ _ ↦ by ext v; rfl
      map_smul' := fun _ _ ↦ by ext v; rfl }
  rw [← ec.finrank_eq, finrank_alternating_eq_choose]

/-- Alternating-rank dimension formula for scalar Chevalley–Eilenberg cohomology. -/
theorem finrank_ceCohomology_eq_sub (k : Type u) [Field k] (L : Type u)
    [LieRing L] [LieAlgebra k L] [Module.Finite k L]
    [LieRingModule L k] [LieModule k L k] (p : ℕ) :
    Module.finrank k (ceCohomology k L k p) =
      Nat.choose (Module.finrank k L) p -
        Module.finrank k (LinearMap.range (ceDifferential k L k p)) -
        match p with
        | 0 => 0
        | q + 1 => Module.finrank k (LinearMap.range (ceDifferential k L k q)) := by
  have : ∀ q, Module.Finite k (cochain k L k q) := fun q ↦ finite_cochain (k := k) (L := L) q
  rw [(ceCohomologyEquivQuotient k L k p).finrank_eq]
  have hrn := LinearMap.finrank_range_add_finrank_ker (ceDifferential k L k p)
  rw [finrank_cochain_eq_choose k L p] at hrn
  cases p with
  | zero =>
    have hbot : (ceCoboundaries k L k 0).comap (ceCocycles k L k 0).subtype = ⊥ := by
      ext ⟨x, _⟩; simp [ceCoboundaries]
    have hquot : ceCohomologyQuot k L k 0 ≃ₗ[k] ceCocycles k L k 0 :=
      Submodule.quotEquivOfEqBot _ hbot
    rw [hquot.finrank_eq]
    change Module.finrank k (LinearMap.ker (ceDifferential k L k 0)) =
      (Module.finrank k L).choose 0 -
        Module.finrank k (LinearMap.range (ceDifferential k L k 0)) - 0
    omega
  | succ q =>
    have hsub : LinearMap.range (ceDifferential k L k q) ≤
        LinearMap.ker (ceDifferential k L k (q + 1)) := by
      rintro _ ⟨x, rfl⟩
      exact LinearMap.congr_fun (ceDifferential_comp_ceDifferential k L k q) x
    have hq := Submodule.finrank_quotient_add_finrank
      (M := ceCocycles k L k (q + 1))
      ((ceCoboundaries k L k (q + 1)).comap (ceCocycles k L k (q + 1)).subtype)
    have hmap : ((ceCoboundaries k L k (q + 1)).comap (ceCocycles k L k (q + 1)).subtype).map
        (ceCocycles k L k (q + 1)).subtype =
        LinearMap.range (ceDifferential k L k q) := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, ceCoboundaries]
      exact inf_eq_right.mpr hsub
    have hcomap : Module.finrank k
        ((ceCoboundaries k L k (q + 1)).comap (ceCocycles k L k (q + 1)).subtype) =
        Module.finrank k (LinearMap.range (ceDifferential k L k q)) := by
      rw [← hmap]
      exact (Submodule.equivMapOfInjective _ Subtype.val_injective _).finrank_eq
    change Module.finrank k (ceCohomologyQuot k L k (q + 1)) + _ = _ at hq
    rw [hcomap] at hq
    change Module.finrank k (LinearMap.range (ceDifferential k L k (q + 1))) +
        Module.finrank k (ceCocycles k L k (q + 1)) = _ at hrn
    change Module.finrank k (ceCohomologyQuot k L k (q + 1)) =
      (Module.finrank k L).choose (q + 1) -
        Module.finrank k (LinearMap.range (ceDifferential k L k (q + 1))) -
        Module.finrank k (LinearMap.range (ceDifferential k L k q))
    omega

/-- For trivial scalar coefficients, `dim H^0(L, k) = 1`. -/
theorem finrank_ceCohomology_zero_eq_one (k : Type u) [Field k] (L : Type u)
    [LieRing L] [LieAlgebra k L] [Module.Finite k L]
    [LieRingModule L k] [LieModule k L k] [LieModule.IsTrivial L k] :
    Module.finrank k (ceCohomology k L k 0) = 1 := by
  have hd0 : ceDifferential k L k 0 = 0 := by
    ext α v; simp [ceDifferential_zero_apply, trivial_lie_zero]
  rw [finrank_ceCohomology_eq_sub k L 0, hd0, LinearMap.range_zero, finrank_bot]
  simp

/-- Scalar cohomology vanishes in degrees strictly above `dim L`. -/
theorem finrank_ceCohomology_eq_zero_of_lt (k : Type u) [Field k] (L : Type u)
    [LieRing L] [LieAlgebra k L] [Module.Finite k L]
    [LieRingModule L k] [LieModule k L k]
    {p : ℕ} (hp : Module.finrank k L < p) :
    Module.finrank k (ceCohomology k L k p) = 0 := by
  rw [finrank_ceCohomology_eq_sub k L p, Nat.choose_eq_zero_of_lt hp]
  simp

/-- In top degree `d = dim L`, the Lie derivative acts as multiplication by `-tr(ad x)`. -/
theorem lieDeriv_top_eq_neg_trace (k : Type u) [Field k] (L : Type u)
    [LieRing L] [LieAlgebra k L] [Module.Finite k L]
    [LieRingModule L k] [LieModule k L k] [LieModule.IsTrivial L k]
    (x : L) (ω : cochain k L k (Module.finrank k L)) :
    lieDeriv (R := k) (L := L) (M := k) x ω =
      -(LinearMap.trace k L (LieAlgebra.ad k L x)) • ω := by
  let b := Module.finBasis k L
  have : Module.Finite k (cochain k L k (Module.finrank k L)) := finite_cochain _
  have hval : (lieDeriv (R := k) (L := L) (M := k) x ω) b =
      (-(LinearMap.trace k L (LieAlgebra.ad k L x)) • ω) b := by
    rw [lieDeriv_apply, trivial_lie_zero, zero_sub, smul_apply, smul_eq_mul, neg_mul]
    congr 1
    rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
    have hterm : ∀ i : Fin (Module.finrank k L),
        ω (Function.update b i ⁅x, b i⁆) =
          (LinearMap.toMatrix b b (LieAlgebra.ad k L x) i i) * ω b := fun i ↦ by
      have hexp : ⁅x, b i⁆ = ∑ j, b.repr ⁅x, b i⁆ j • b j := (b.sum_repr ⁅x, b i⁆).symm
      rw [hexp, ω.map_update_sum, Finset.sum_eq_single i]
      · rw [ω.map_update_smul, Function.update_eq_self, smul_eq_mul]
        congr 1
        rw [LinearMap.toMatrix_apply, LieAlgebra.ad_apply]
      · intro j _ hji
        rw [ω.map_update_smul,
          ω.map_eq_zero_of_eq _ (i := i) (j := j) (by
            rw [Function.update_self, Function.update_of_ne hji]) hji.symm, smul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [hterm, ← Finset.sum_mul]
    rfl
  let ω₀ : cochain k L k (Module.finrank k L) :=
    Matrix.detRowAlternating.compLinearMap b.equivFun.toLinearMap
  have hω₀ : ω₀ b = 1 := by
    change Matrix.det (fun i j ↦ b.equivFun (b i) j) = 1
    have hmat : (fun i j : Fin (Module.finrank k L) ↦ b.equivFun (b i) j) =
        (1 : Matrix _ _ k) := by
      ext i j; simp [Module.Basis.equivFun_self, Matrix.one_apply]
    rw [hmat, Matrix.det_one]
  have hscale : ∀ α : cochain k L k (Module.finrank k L), α = α b • ω₀ := fun α ↦ by
    have hdim : Module.finrank k (cochain k L k (Module.finrank k L)) = 1 := by
      rw [finrank_cochain_eq_choose k L _, Nat.choose_self]
    have hne : ω₀ ≠ 0 := fun h ↦ by
      have := congrArg (fun f : cochain k L k (Module.finrank k L) ↦ f b) h
      rw [hω₀] at this; exact one_ne_zero this
    have htop : Submodule.span k {ω₀} = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hne, hdim])
    have hmem : α ∈ Submodule.span k {ω₀} := htop ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hcb : c = α b := by
      have := congrArg (fun f : cochain k L k (Module.finrank k L) ↦ f b) hc
      simpa [hω₀] using this
    exact hc.symm.trans (congrArg (· • ω₀) hcb)
  calc lieDeriv (R := k) (L := L) (M := k) x ω
      = (lieDeriv (R := k) (L := L) (M := k) x ω) b • ω₀ := hscale _
    _ = (-(LinearMap.trace k L (LieAlgebra.ad k L x)) • ω) b • ω₀ := by rw [hval]
    _ = -(LinearMap.trace k L (LieAlgebra.ad k L x)) • (ω b • ω₀) := by
        rw [smul_apply, smul_eq_mul, mul_smul]
    _ = -(LinearMap.trace k L (LieAlgebra.ad k L x)) • ω := by rw [← hscale ω]

/-- Elementary `p`-cochain dual to the ordered `p`-tuple of basis vectors indexed by `S`. -/
private noncomputable def stdBasisCochain {k : Type u} [Field k] {L : Type u}
    [LieRing L] [LieAlgebra k L] {d : ℕ} (b : Module.Basis (Fin d) k L)
    {p : ℕ} (S : { s : Finset (Fin d) // s.card = p }) : cochain k L k p :=
  Matrix.detRowAlternating.compLinearMap
    { toFun := fun v j ↦ b.repr v (S.val.orderEmbOfFin S.property j)
      map_add' := fun _ _ ↦ by funext j; simp
      map_smul' := fun _ _ ↦ by funext j; simp }

private lemma stdBasisCochain_apply_orderEmb {k : Type u} [Field k] {L : Type u}
    [LieRing L] [LieAlgebra k L] {d : ℕ} (b : Module.Basis (Fin d) k L)
    {p : ℕ} (S T : { s : Finset (Fin d) // s.card = p }) :
    stdBasisCochain b S (b ∘ T.val.orderEmbOfFin T.property) = if S = T then 1 else 0 := by
  change Matrix.det (fun i j : Fin p ↦
    b.repr (b (T.val.orderEmbOfFin T.property i)) (S.val.orderEmbOfFin S.property j)) = _
  by_cases hST : S = T
  · subst hST; rw [ite_eq_left rfl]
    have hmat : (fun i j : Fin p ↦
        b.repr (b (S.val.orderEmbOfFin S.property i)) (S.val.orderEmbOfFin S.property j)) =
        (1 : Matrix _ _ k) := by
      ext i j; simp [Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply,
        (S.val.orderEmbOfFin S.property).injective.eq_iff, eq_comm]
    rw [hmat, Matrix.det_one]
  · rw [ite_eq_right hST]
    have hnot : ¬S.val ⊆ T.val := fun hsub ↦
      hST (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [S.property, T.property])))
    obtain ⟨x, hxS, hxT⟩ := Finset.not_subset.mp hnot
    obtain ⟨j, hj⟩ := (Finset.range_orderEmbOfFin S.val S.property ▸ hxS :
      x ∈ Set.range (S.val.orderEmbOfFin S.property))
    refine Matrix.det_eq_zero_of_column_eq_zero j fun i ↦ ?_
    simp only [Module.Basis.repr_self, Finsupp.single_apply]
    refine ite_eq_right fun heq ↦ hxT ?_
    rw [← hj, heq]; exact Finset.orderEmbOfFin_mem T.val T.property i

private lemma stdBasisCochain_apply_basis_eq_zero_of_ne {k : Type u} [Field k] {L : Type u}
    [LieRing L] [LieAlgebra k L] {d : ℕ} (b : Module.Basis (Fin d) k L)
    {p : ℕ} (S : { s : Finset (Fin d) // s.card = p }) (f : Fin p → Fin d)
    (hne : Finset.univ.image f ≠ S.val) :
    stdBasisCochain b S (b ∘ f) = 0 := by
  by_cases hinj : Function.Injective f
  · let T : { s : Finset (Fin d) // s.card = p } :=
      ⟨Finset.univ.image f, by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]⟩
    have hTS : S ≠ T := fun h ↦ hne (congrArg Subtype.val h).symm
    have hrange : ∀ i, f i ∈ Set.range (T.val.orderEmbOfFin T.property) := fun i ↦ by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)
    choose g hg using hrange
    let σ : Equiv.Perm (Fin p) := Equiv.ofBijective g
      (Finite.injective_iff_bijective.mp fun i j hij ↦
        hinj (by rw [← hg i, ← hg j, hij]))
    have hcomp : b ∘ f = (b ∘ T.val.orderEmbOfFin T.property) ∘ σ := by
      funext i; simp [σ, hg]
    rw [hcomp, (stdBasisCochain b S).map_perm, stdBasisCochain_apply_orderEmb, ite_eq_right hTS,
      smul_zero]
  · unfold Function.Injective at hinj; push Not at hinj
    obtain ⟨i, j, hij, hne'⟩ := hinj
    exact (stdBasisCochain b S).map_eq_zero_of_eq _ (i := i) (j := j) (by simp [hij]) hne'

/-- In top degree `d = m + 1`, `d_m = 0` iff `L` is unimodular. -/
theorem ceDifferential_top_eq_zero_iff_isUnimodular (k : Type u) [Field k] (L : Type u)
    [LieRing L] [LieAlgebra k L] [Module.Finite k L]
    [LieRingModule L k] [LieModule k L k] [LieModule.IsTrivial L k]
    {m : ℕ} (hm : Module.finrank k L = m + 1) :
    ceDifferential k L k m = 0 ↔ IsUnimodular k L := by
  let b := (Module.finBasis k L).reindex (finCongr hm)
  let ω₀ : cochain k L k (m + 1) :=
    Matrix.detRowAlternating.compLinearMap b.equivFun.toLinearMap
  have hω₀_b : ω₀ b = 1 := by
    change Matrix.det (fun i j ↦ b.equivFun (b i) j) = 1
    have hmat : (fun i j : Fin (m + 1) ↦ b.equivFun (b i) j) = (1 : Matrix _ _ k) := by
      ext i j; simp [Module.Basis.equivFun_self, Matrix.one_apply]
    rw [hmat, Matrix.det_one]
  have hω₀_ne : ω₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun f : cochain k L k (m + 1) ↦ f b) h
    rw [hω₀_b] at this; exact one_ne_zero this
  let Φ : L →ₗ[k] cochain k L k m :=
    { toFun := fun x ↦ interiorProduct x ω₀
      map_add' := fun x y ↦ by ext v; exact ω₀.map_vecCons_add v x y
      map_smul' := fun r x ↦ by ext v; exact ω₀.map_vecCons_smul v r x }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply b.repr.injective; ext i
    rw [map_zero, zero_apply]
    have hval := congrArg (fun f : cochain k L k m ↦ f (b ∘ i.succAbove)) hx
    change ω₀ (Matrix.vecCons x (b ∘ i.succAbove)) = 0 at hval
    have hexp : x = ∑ j, b.repr x j • b j := (b.sum_repr x).symm
    rw [hexp] at hval
    have hlin : ω₀ (Matrix.vecCons (∑ j, b.repr x j • b j) (b ∘ i.succAbove)) =
        ∑ j, b.repr x j * ω₀ (Matrix.vecCons (b j) (b ∘ i.succAbove)) := by
      have hupd : ∀ z, Function.update (Matrix.vecCons (0 : L) (b ∘ i.succAbove)) 0 z =
          Matrix.vecCons z (b ∘ i.succAbove) := fun z ↦ by
        funext t; cases t using Fin.cases <;> simp
      rw [← hupd, ω₀.map_update_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ω₀.map_update_smul, hupd, smul_eq_mul]
    rw [hlin, Finset.sum_eq_single i] at hval
    · have hmv : ω₀ (Matrix.vecCons (b i) (b ∘ i.succAbove)) = (-1 : ℤ) ^ i.val • ω₀ b := by
        have heq : b = fun t : Fin (m + 1) ↦
            if t.val < 0 then Matrix.vecCons (b i) (b ∘ i.succAbove) t
            else if ht : t.val < 0 + i.val then
              Matrix.vecCons (b i) (b ∘ i.succAbove) ⟨t.val + 1, by omega⟩
            else if t.val = 0 + i.val then
              Matrix.vecCons (b i) (b ∘ i.succAbove) ⟨0, by omega⟩
            else Matrix.vecCons (b i) (b ∘ i.succAbove) t := by
          funext t; simp only [Nat.not_lt_zero, zero_add, ↓reduceIte]
          by_cases ht : t.val < i.val
          · rw [dite_eq_left ht]
            change b t = Matrix.vecCons (b i) (b ∘ i.succAbove) (⟨t.val, by omega⟩ : Fin m).succ
            simp [Fin.succAbove_of_castSucc_lt i ⟨t.val, by omega⟩ (Fin.lt_def.mpr ht)]
          · rw [dite_eq_right ht]
            by_cases hte : t.val = i.val
            · rw [ite_eq_left hte]; exact congrArg b (Fin.ext hte)
            · rw [ite_eq_right hte]
              have ht0 : t = (⟨t.val - 1, by omega⟩ : Fin m).succ := by ext; simp; omega
              rw [ht0]; simp only [Matrix.cons_val_succ, Function.comp_apply]
              congr 1; rw [Fin.succAbove_of_le_castSucc i ⟨t.val - 1, by omega⟩ (by
                simp only [Fin.le_def, Fin.val_castSucc]; omega)]
        have hmv' := alternating_moveRight ω₀ (Matrix.vecCons (b i) (b ∘ i.succAbove)) 0 i.val
          (by omega)
        rw [← heq] at hmv'
        have hmul := congrArg (fun z : k ↦ (-1 : ℤ) ^ i.val • z) hmv'
        simp only [smul_smul, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _),
          one_smul] at hmul
        exact hmul.symm
      rw [hmv, hω₀_b] at hval
      have hunit : ((-1 : ℤ) ^ i.val • (1 : k)) ≠ 0 := by
        rw [zsmul_eq_mul, mul_one]; push_cast; exact pow_ne_zero _ (by norm_num)
      exact (mul_eq_zero.mp hval).resolve_right hunit
    · intro j _ hji
      obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hji
      rw [ω₀.map_eq_zero_of_eq _ (i := 0) (j := j'.succ) (by simp [hj']) (Fin.succ_ne_zero j').symm,
        mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have : Module.Finite k (cochain k L k m) := finite_cochain _
  have hΦ_surj : Function.Surjective Φ := by
    have hdim_eq : Module.finrank k L = Module.finrank k (cochain k L k m) := by
      rw [finrank_cochain_eq_choose k L m, hm, Nat.choose_succ_self_right]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hΦ_inj
  have hd_top : ∀ x : L, ceDifferential k L k m (Φ x) =
      -(LinearMap.trace k L (LieAlgebra.ad k L x)) • ω₀ := fun x ↦ by
    have hcart := interiorProduct_ceDifferential_succ k L k m x ω₀
    have hdω : ceDifferential k L k (m + 1) ω₀ = 0 := by
      have : Module.Finite k (cochain k L k (m + 2)) := finite_cochain _
      have hdim0 : Module.finrank k (cochain k L k (m + 2)) = 0 := by
        rw [finrank_cochain_eq_choose k L (m + 2), hm, Nat.choose_eq_zero_of_lt (by omega)]
      have : Subsingleton (cochain k L k (m + 2)) :=
        Module.finrank_zero_iff.mp hdim0
      exact Subsingleton.elim _ _
    rw [hdω, map_zero, zero_add] at hcart
    rw [show Φ x = interiorProduct x ω₀ from rfl, hcart]
    have hlie := lieDeriv_top_eq_neg_trace k L x (ω₀.domDomCongr (finCongr hm.symm))
    ext v
    rw [lieDeriv_apply, trivial_lie_zero, zero_sub, smul_apply, smul_eq_mul, neg_mul]
    congr 1
    have hv := congrArg (fun f : cochain k L k (Module.finrank k L) ↦
      f (v ∘ finCongr hm)) hlie
    rw [lieDeriv_apply, trivial_lie_zero, zero_sub, smul_apply, smul_eq_mul, neg_mul] at hv
    have hv' := neg_injective hv
    have hsum_eq :
        ∑ i : Fin (Module.finrank k L),
          (ω₀.domDomCongr (finCongr hm.symm)) (Function.update (v ∘ finCongr hm) i
            ⁅x, (v ∘ finCongr hm) i⁆) =
        ∑ i : Fin (m + 1), ω₀ (Function.update v i ⁅x, v i⁆) := by
      refine Fintype.sum_equiv (finCongr hm) _ _ fun i ↦ ?_
      change ω₀ (fun j : Fin (m + 1) ↦
        Function.update (v ∘ finCongr hm) i ⁅x, v (finCongr hm i)⁆ (finCongr hm.symm j)) = _
      congr 1; funext j
      by_cases hj : j = finCongr hm i
      · subst hj; simp
      · have hne : finCongr hm.symm j ≠ i := fun h ↦ hj (by
          simpa using congrArg (finCongr hm) h)
        rw [Function.update_of_ne hne, Function.update_of_ne hj]
        exact congrArg v (by simp)
    rw [hsum_eq] at hv'
    exact hv'
  constructor
  · intro hd0 x
    have h := hd_top x
    rw [hd0, LinearMap.zero_apply] at h
    exact neg_eq_zero.mp ((smul_eq_zero.mp h.symm).resolve_right hω₀_ne)
  · intro hu
    apply LinearMap.ext; intro α
    obtain ⟨x, rfl⟩ := hΦ_surj α
    rw [hd_top x, hu x, neg_zero, zero_smul]; rfl

/-- Top cohomology `H^d(L, k)` is 1-dimensional iff `L` is unimodular. -/
theorem finrank_ceCohomology_top_eq_one_iff_isUnimodular (k : Type u) [Field k] (L : Type u)
    [LieRing L] [LieAlgebra k L] [Module.Finite k L]
    [LieRingModule L k] [LieModule k L k] [LieModule.IsTrivial L k] :
    Module.finrank k (ceCohomology k L k (Module.finrank k L)) = 1 ↔ IsUnimodular k L := by
  cases hd : Module.finrank k L with
  | zero =>
    rw [finrank_ceCohomology_zero_eq_one k L]
    have : Subsingleton L := Module.finrank_zero_iff.mp hd
    exact ⟨fun _ x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero], fun _ ↦ rfl⟩
  | succ m =>
    have : Module.Finite k (cochain k L k (m + 1)) := finite_cochain _
    have : Module.Finite k (cochain k L k (m + 2)) := finite_cochain _
    have hd_out : ceDifferential k L k (m + 1) = 0 := by
      have : Subsingleton (cochain k L k (m + 2)) :=
        Module.finrank_zero_iff.mp (by
          rw [finrank_cochain_eq_choose k L (m + 2), hd, Nat.choose_eq_zero_of_lt (by omega)])
      exact LinearMap.ext fun α ↦ Subsingleton.elim _ _
    rw [finrank_ceCohomology_eq_sub k L (m + 1), hd, Nat.choose_self, hd_out,
      LinearMap.range_zero, finrank_bot, Nat.sub_zero]
    rw [← ceDifferential_top_eq_zero_iff_isUnimodular k L hd, ← LinearMap.range_eq_bot,
      ← Submodule.finrank_eq_zero]
    have hle : Module.finrank k (LinearMap.range (ceDifferential k L k m)) ≤ 1 := by
      calc Module.finrank k (LinearMap.range (ceDifferential k L k m))
          ≤ Module.finrank k (cochain k L k (m + 1)) := Submodule.finrank_le _
        _ = 1 := by rw [finrank_cochain_eq_choose k L (m + 1), hd, Nat.choose_self]
    change (1 - Module.finrank k (LinearMap.range (ceDifferential k L k m)) = 1) ↔
      Module.finrank k (LinearMap.range (ceDifferential k L k m)) = 0
    omega

/-- Bilinear cup-product pairing `C^p(L, k) →ₗ[k] Dual k (C^{d - p}(L, k))` induced by a basis
`b : Basis (Fin d) k L`. -/
private noncomputable def cupPairing {k : Type u} [Field k] {L : Type u}
    [LieRing L] [LieAlgebra k L] {d : ℕ} (b : Module.Basis (Fin d) k L)
    {p : ℕ} (hp : p ≤ d) :
    cochain k L k p →ₗ[k] Module.Dual k (cochain k L k (d - p)) where
  toFun α :=
    { toFun := fun β ↦ (scalarCup k L p (d - p) α β) (b ∘ finCongr (Nat.add_sub_cancel' hp))
      map_add' := fun β₁ β₂ ↦ by simp [map_add]
      map_smul' := fun r β ↦ by simp [map_smul] }
  map_add' α₁ α₂ := by ext β; simp [map_add]
  map_smul' r α := by ext β; simp [map_smul]

/-- Evaluation of `cupPairing` against the complementary elementary cochain. -/
private lemma cupPairing_compl_stdBasis {k : Type u} [Field k] {L : Type u}
    [LieRing L] [LieAlgebra k L] {d : ℕ} (b : Module.Basis (Fin d) k L)
    {p : ℕ} (hp : p ≤ d) (α : cochain k L k p)
    (S : { s : Finset (Fin d) // s.card = p }) :
    ∃ sgn : ℤˣ, cupPairing b hp α (stdBasisCochain b
      ⟨S.valᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.property]⟩) =
        sgn • α (b ∘ S.val.orderEmbOfFin S.property) := by
  classical
  let Sc : { s : Finset (Fin d) // s.card = d - p } :=
    ⟨S.valᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.property]⟩
  let f : Fin p ⊕ Fin (d - p) → Fin d :=
    Sum.elim (S.val.orderEmbOfFin S.property) (Sc.val.orderEmbOfFin Sc.property)
  have hf_inj : Function.Injective f := by
    rintro (a | a) (c | c) h
    · exact congrArg Sum.inl ((S.val.orderEmbOfFin S.property).injective h)
    · exfalso
      have h1 : S.val.orderEmbOfFin S.property a ∈ S.val :=
        Finset.orderEmbOfFin_mem S.val S.property a
      have h2 : Sc.val.orderEmbOfFin Sc.property c ∈ S.valᶜ :=
        Finset.orderEmbOfFin_mem Sc.val Sc.property c
      have heq : S.val.orderEmbOfFin S.property a = Sc.val.orderEmbOfFin Sc.property c := h
      exact (Finset.mem_compl.mp h2) (heq ▸ h1)
    · exfalso
      have h1 : Sc.val.orderEmbOfFin Sc.property a ∈ S.valᶜ :=
        Finset.orderEmbOfFin_mem Sc.val Sc.property a
      have h2 : S.val.orderEmbOfFin S.property c ∈ S.val :=
        Finset.orderEmbOfFin_mem S.val S.property c
      have heq : S.val.orderEmbOfFin S.property c = Sc.val.orderEmbOfFin Sc.property a := h.symm
      exact (Finset.mem_compl.mp h1) (heq ▸ h2)
    · exact congrArg Sum.inr ((Sc.val.orderEmbOfFin Sc.property).injective h)
  have hbij : Function.Bijective f := by
    have hcard : Fintype.card (Fin p ⊕ Fin (d - p)) = Fintype.card (Fin d) := by
      simp [Nat.add_sub_cancel' hp]
    exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩
  let g : Fin p ⊕ Fin (d - p) ≃ Fin d := Equiv.ofBijective f hbij
  let e : Fin p ⊕ Fin (d - p) ≃ Fin d :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hp))
  let τ₀ : Equiv.Perm (Fin p ⊕ Fin (d - p)) := g.trans e.symm
  refine ⟨Equiv.Perm.sign τ₀, ?_⟩
  change (TensorProduct.lift (LinearMap.mul k k))
    ((α.domCoprod (stdBasisCochain b Sc)) (b ∘ e)) = _
  rw [AlternatingMap.domCoprod_apply, sum_apply, map_sum]
  let σ₀ : Equiv.Perm.ModSumCongr (Fin p) (Fin (d - p)) := Quotient.mk'' τ₀
  have hval_eval : ∀ τ : Equiv.Perm (Fin p ⊕ Fin (d - p)),
      TensorProduct.lift (LinearMap.mul k k)
        (AlternatingMap.domCoprod.summand α (stdBasisCochain b Sc) (Quotient.mk'' τ) (b ∘ e)) =
      Equiv.Perm.sign τ •
        (α (fun a ↦ b (e (τ (Sum.inl a)))) *
         stdBasisCochain b Sc (fun c ↦ b (e (τ (Sum.inr c))))) := fun τ ↦ by
    simp only [AlternatingMap.domCoprod.summand_mk'', smul_apply,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
      AlternatingMap.coe_multilinearMap, Function.comp_apply, Units.smul_def]
    rw [map_zsmul, TensorProduct.lift.tmul, LinearMap.mul_apply']
  rw [Finset.sum_eq_single σ₀]
  · rw [hval_eval τ₀]
    have hL : (fun a : Fin p ↦ b (e (τ₀ (Sum.inl a)))) = b ∘ S.val.orderEmbOfFin S.property :=
      funext fun a ↦ congrArg b (by simp [τ₀, g, f])
    have hR : (fun c : Fin (d - p) ↦ b (e (τ₀ (Sum.inr c)))) =
        b ∘ Sc.val.orderEmbOfFin Sc.property :=
      funext fun c ↦ congrArg b (by simp [τ₀, g, f])
    rw [hL, hR, stdBasisCochain_apply_orderEmb, ite_eq_left rfl, mul_one]
  · intro σ _ hσne
    induction σ using Quotient.inductionOn with | _ τ
    rw [hval_eval τ]
    by_cases hSc : Finset.univ.image (fun c : Fin (d - p) ↦ e (τ (Sum.inr c))) = Sc.val
    · exfalso; apply hσne
      have hmemR : ∀ c : Fin (d - p), (τ₀⁻¹ * τ) (Sum.inr c) ∈ Set.range Sum.inr := fun c ↦ by
        have h1 : e (τ (Sum.inr c)) ∈ Sc.val := by
          rw [← hSc]; exact Finset.mem_image_of_mem _ (Finset.mem_univ c)
        obtain ⟨c', hc'⟩ := (Finset.range_orderEmbOfFin Sc.val Sc.property ▸ h1 :
          e (τ (Sum.inr c)) ∈ Set.range (Sc.val.orderEmbOfFin Sc.property))
        refine ⟨c', ?_⟩
        apply g.injective
        have hge : ∀ x, g (τ₀⁻¹ x) = e x := fun x ↦ by
          change g (g.symm (e x)) = e x; exact g.apply_symm_apply (e x)
        change Sc.val.orderEmbOfFin Sc.property c' = g (τ₀⁻¹ (τ (Sum.inr c)))
        rw [hge, hc']
      have hmemL : ∀ a : Fin p, (τ₀⁻¹ * τ) (Sum.inl a) ∈ Set.range Sum.inl := fun a ↦ by
        cases h : (τ₀⁻¹ * τ) (Sum.inl a) with
        | inl a' => exact ⟨a', rfl⟩
        | inr c' =>
          exfalso
          have h1 : e (τ (Sum.inl a)) ∈ Sc.val := by
            have hge : g (τ₀⁻¹ (τ (Sum.inl a))) = e (τ (Sum.inl a)) := by
              change g (g.symm (e (τ (Sum.inl a)))) = e (τ (Sum.inl a)); simp
            rw [← hge, show τ₀⁻¹ (τ (Sum.inl a)) = Sum.inr c' from h]
            exact Finset.orderEmbOfFin_mem Sc.val Sc.property c'
          rw [← hSc] at h1
          obtain ⟨c, _, hc⟩ := Finset.mem_image.mp h1
          have := τ.injective (e.injective hc)
          cases this
      choose fL hfL using hmemL
      choose fR hfR using hmemR
      have hfL_inj : Function.Injective fL := fun a₁ a₂ h ↦ by
        have h' : (τ₀⁻¹ * τ) (Sum.inl a₁) = (τ₀⁻¹ * τ) (Sum.inl a₂) := by
          rw [← hfL a₁, ← hfL a₂, h]
        exact Sum.inl.inj ((τ₀⁻¹ * τ).injective h')
      have hfR_inj : Function.Injective fR := fun c₁ c₂ h ↦ by
        have h' : (τ₀⁻¹ * τ) (Sum.inr c₁) = (τ₀⁻¹ * τ) (Sum.inr c₂) := by
          rw [← hfR c₁, ← hfR c₂, h]
        exact Sum.inr.inj ((τ₀⁻¹ * τ).injective h')
      let sp : Equiv.Perm (Fin p) :=
        Equiv.ofBijective fL (Finite.injective_iff_bijective.mp hfL_inj)
      let sq : Equiv.Perm (Fin (d - p)) :=
        Equiv.ofBijective fR (Finite.injective_iff_bijective.mp hfR_inj)
      apply Quotient.sound
      exact QuotientGroup.leftRel_apply.mpr (by
        have hmul : τ₀⁻¹ * τ = sp.sumCongr sq := Equiv.ext fun x ↦ by
          cases x with
          | inl a => exact (hfL a).symm
          | inr c => exact (hfR c).symm
        have hinv : τ⁻¹ * τ₀ = sp⁻¹.sumCongr sq⁻¹ := by
          calc τ⁻¹ * τ₀ = (τ₀⁻¹ * τ)⁻¹ := by rw [mul_inv_rev, inv_inv]
            _ = (sp.sumCongr sq)⁻¹ := by rw [hmul]
            _ = sp⁻¹.sumCongr sq⁻¹ := by
              ext x; cases x <;> simp [Equiv.Perm.inv_def]
        exact ⟨(sp⁻¹, sq⁻¹), hinv.symm⟩)
    · have hz := stdBasisCochain_apply_basis_eq_zero_of_ne b Sc
        (fun c ↦ e (τ (Sum.inr c))) hSc
      change Equiv.Perm.sign τ • (_ * stdBasisCochain b Sc (b ∘ fun c ↦ e (τ (Sum.inr c)))) = 0
      rw [hz, mul_zero, smul_zero]
  · intro h; exact absurd (Finset.mem_univ σ₀) h

/-- The cup pairing is a linear isomorphism for finite-dimensional `L`. -/
private noncomputable def cupPairingEquiv {k : Type u} [Field k] {L : Type u}
    [LieRing L] [LieAlgebra k L] [Module.Finite k L]
    {d : ℕ} (b : Module.Basis (Fin d) k L) {p : ℕ} (hp : p ≤ d) :
    cochain k L k p ≃ₗ[k] Module.Dual k (cochain k L k (d - p)) := by
  have : Module.Finite k (cochain k L k p) := finite_cochain _
  have : Module.Finite k (cochain k L k (d - p)) := finite_cochain _
  have hdim : Module.finrank k (cochain k L k p) =
      Module.finrank k (Module.Dual k (cochain k L k (d - p))) := by
    rw [Subspace.dual_finrank_eq, finrank_cochain_eq_choose k L p,
      finrank_cochain_eq_choose k L (d - p),
      show Module.finrank k L = d from (Module.finrank_eq_card_basis b).trans (Fintype.card_fin d),
      Nat.choose_symm hp]
  refine LinearEquiv.ofBijective (cupPairing b hp)
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp ?_ |>
      fun h ↦ ⟨?_, h⟩)
  all_goals
    rw [injective_iff_map_eq_zero]
    intro α hα
    ext v
    have hstep : ∀ (m : ℕ) (w : Fin p → Fin d),
        α (b ∘ w) = 0 := fun _ w ↦ by
      by_cases hinj : Function.Injective w
      · let S : { s : Finset (Fin d) // s.card = p } :=
          ⟨Finset.univ.image w, by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]⟩
        obtain ⟨sgn, hsgn⟩ := cupPairing_compl_stdBasis b hp α S
        rw [hα, LinearMap.zero_apply] at hsgn
        have hS0 : α (b ∘ S.val.orderEmbOfFin S.property) = 0 := by
          have := congrArg (fun z : k ↦ sgn⁻¹ • z) hsgn.symm
          simpa [smul_smul] using this
        have hrange : ∀ i, w i ∈ Set.range (S.val.orderEmbOfFin S.property) := fun i ↦ by
          rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem w (Finset.mem_univ i)
        choose g hg using hrange
        let σ : Equiv.Perm (Fin p) := Equiv.ofBijective g
          (Finite.injective_iff_bijective.mp fun i j hij ↦
            hinj (by rw [← hg i, ← hg j, hij]))
        have hcomp : b ∘ w = (b ∘ S.val.orderEmbOfFin S.property) ∘ σ := by
          funext i; simp [σ, hg]
        rw [hcomp, α.map_perm, hS0, smul_zero]
      · unfold Function.Injective at hinj; push Not at hinj
        obtain ⟨i, j, hij, hne⟩ := hinj
        exact α.map_eq_zero_of_eq _ (i := i) (j := j) (by simp [hij]) hne
    have hlin : ∀ (m : ℕ) (u : Fin p → L),
        (∀ i : Fin p, m ≤ i.val → ∃ j : Fin d, u i = b j) → α u = 0 := by
      intro m; induction m with
      | zero =>
        intro u hu
        choose w hw using fun i : Fin p ↦ hu i (Nat.zero_le _)
        rw [show u = b ∘ w from funext hw]
        exact hstep 0 w
      | succ m ih =>
        intro u hu
        by_cases hm : m < p
        · let idx : Fin p := ⟨m, hm⟩
          have hdecomp : u idx = ∑ j : Fin d, b.repr (u idx) j • b j :=
            (b.sum_repr (u idx)).symm
          conv_lhs => rw [(Function.update_eq_self idx u).symm, hdecomp]
          rw [α.map_update_sum]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [α.map_update_smul, ih _ fun i hi ↦ ?_, smul_zero]
          by_cases he : i = idx
          · subst he; exact ⟨j, by simp⟩
          · rw [Function.update_of_ne he]
            exact hu i (by have : i.val ≠ m := fun h ↦ he (Fin.ext h); omega)
        · exact ih u fun i hi ↦ hu i (by omega)
    exact hlin p v fun i hi ↦ by have := i.isLt; omega

/-- Poincaré duality for finite-dimensional unimodular Lie algebras over any field `k`:
`dim_k H^p(L, k) = dim_k H^{d - p}(L, k)` where `d = dim_k L`. -/
theorem ceCohomology_poincare_duality (k : Type u) [Field k] (L : Type u)
    [LieRing L] [LieAlgebra k L] [Module.Finite k L]
    [LieRingModule L k] [LieModule k L k] [LieModule.IsTrivial L k]
    (hu : IsUnimodular k L) (p : ℕ) (hp : p ≤ Module.finrank k L) :
    Module.finrank k (ceCohomology k L k p) =
      Module.finrank k (ceCohomology k L k (Module.finrank k L - p)) := by
  let d := Module.finrank k L
  let b := Module.finBasis k L
  have : ∀ q, Module.Finite k (cochain k L k q) := fun q ↦ finite_cochain _
  have hrk : ∀ q : ℕ, q < d →
      Module.finrank k (LinearMap.range (ceDifferential k L k q)) =
        Module.finrank k (LinearMap.range (ceDifferential k L k (d - 1 - q))) := fun q hq ↦ by
    obtain ⟨m, hm⟩ : ∃ m, d = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hd_top : ceDifferential k L k m = 0 :=
      (ceDifferential_top_eq_zero_iff_isUnimodular k L hm).mpr hu
    let r := d - 1 - q
    have hr1 : d - (q + 1) = r := by omega
    have hr2 : d - q = r + 1 := by omega
    let castR : cochain k L k (d - (q + 1)) ≃ₗ[k] cochain k L k r :=
      { toFun := fun γ ↦ γ.domDomCongr (finCongr hr1)
        invFun := fun γ ↦ γ.domDomCongr (finCongr hr1.symm)
        left_inv := fun γ ↦ by ext v; exact congrArg γ (funext fun i ↦ congrArg v rfl)
        right_inv := fun γ ↦ by ext v; exact congrArg γ (funext fun i ↦ congrArg v rfl)
        map_add' := fun _ _ ↦ by ext v; rfl
        map_smul' := fun _ _ ↦ by ext v; rfl }
    let castR' : cochain k L k (d - q) ≃ₗ[k] cochain k L k (r + 1) :=
      { toFun := fun γ ↦ γ.domDomCongr (finCongr hr2)
        invFun := fun γ ↦ γ.domDomCongr (finCongr hr2.symm)
        left_inv := fun γ ↦ by ext v; exact congrArg γ (funext fun i ↦ congrArg v rfl)
        right_inv := fun γ ↦ by ext v; exact congrArg γ (funext fun i ↦ congrArg v rfl)
        map_add' := fun _ _ ↦ by ext v; rfl
        map_smul' := fun _ _ ↦ by ext v; rfl }
    let pairQ : cochain k L k q →ₗ[k] Module.Dual k (cochain k L k (r + 1)) :=
      castR'.symm.toLinearMap.dualMap.comp (cupPairing b (by omega : q ≤ d))
    let pairQ1 : cochain k L k (q + 1) →ₗ[k] Module.Dual k (cochain k L k r) :=
      castR.symm.toLinearMap.dualMap.comp (cupPairing b (by omega : q + 1 ≤ d))
    have hcomm :
        pairQ1.comp (ceDifferential k L k q) =
          (-(-1 : ℤ) ^ q) • (ceDifferential k L k r).dualMap.comp pairQ := by
      refine LinearMap.ext fun α ↦ LinearMap.ext fun β ↦ ?_
      have heq_p : q + r = m := by omega
      have hleib := ceDifferential_cupProduct (LinearMap.mul k k)
        (fun x a c ↦ by simp [trivial_lie_zero]) q r α β
      have hzero : ceDifferential k L k (q + r) (scalarCup k L q r α β) = 0 := by
        have h1 : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (γ : cochain k L k n₁),
            ceDifferential k L k n₁ γ = 0 ↔
              ceDifferential k L k n₂ (γ.domDomCongr (finCongr h)) = 0 := fun h γ ↦ by
          subst h; rfl
        rw [h1 heq_p, hd_top]; rfl
      rw [show cupProduct k L (LinearMap.mul k k) q r α β =
        scalarCup k L q r α β from rfl] at hleib
      rw [hzero] at hleib
      have hsum0 := congrArg (fun f : cochain k L k (q + r + 1) ↦
        f (b ∘ finCongr (by omega : q + r + 1 = d))) hleib.symm
      change (scalarCup k L (q + 1) r (ceDifferential k L k q α) β)
          (b ∘ finCongr (by omega)) +
        (-1 : ℤ) ^ q • (scalarCup k L q (r + 1) α
          (ceDifferential k L k r β)) (b ∘ finCongr (by omega)) = 0 at hsum0
      have hval := eq_neg_of_add_eq_zero_left hsum0
      change (scalarCup k L (q + 1) (d - (q + 1)) (ceDifferential k L k q α)
          (β.domDomCongr (finCongr hr1.symm))) (b ∘ finCongr (by omega)) =
        (-(-1 : ℤ) ^ q) • (scalarCup k L q (d - q) α
          ((ceDifferential k L k r β).domDomCongr (finCongr hr2.symm)))
          (b ∘ finCongr (by omega))
      have hL : (scalarCup k L (q + 1) (d - (q + 1)) (ceDifferential k L k q α)
          (β.domDomCongr (finCongr hr1.symm))) (b ∘ finCongr (by omega)) =
          (scalarCup k L (q + 1) r (ceDifferential k L k q α) β)
            (b ∘ finCongr (by omega)) := by
        have hcast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (γ : cochain k L k n₂)
            (h1 : q + 1 + n₁ = d) (h2 : q + 1 + n₂ = d),
            (scalarCup k L (q + 1) n₁ (ceDifferential k L k q α)
              (γ.domDomCongr (finCongr h.symm))) (b ∘ finCongr h1) =
            (scalarCup k L (q + 1) n₂ (ceDifferential k L k q α) γ)
              (b ∘ finCongr h2) := fun h γ h1 h2 ↦ by subst h; rfl
        exact hcast hr1 β _ _
      have hR : (scalarCup k L q (d - q) α
          ((ceDifferential k L k r β).domDomCongr (finCongr hr2.symm)))
          (b ∘ finCongr (by omega)) =
          (scalarCup k L q (r + 1) α (ceDifferential k L k r β))
            (b ∘ finCongr (by omega)) := by
        have hcast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (γ : cochain k L k n₂)
            (h1 : q + n₁ = d) (h2 : q + n₂ = d),
            (scalarCup k L q n₁ α (γ.domDomCongr (finCongr h.symm))) (b ∘ finCongr h1) =
            (scalarCup k L q n₂ α γ) (b ∘ finCongr h2) := fun h γ h1 h2 ↦ by subst h; rfl
        exact hcast hr2 (ceDifferential k L k r β) _ _
      rw [hL, hR, hval, neg_zsmul]
    have hpQ_bij : Function.Bijective pairQ := by
      have h1 : Function.Bijective (cupPairing b (by omega : q ≤ d)) :=
        (cupPairingEquiv b (by omega : q ≤ d)).bijective
      have h2 : Function.Bijective castR'.symm.toLinearMap.dualMap :=
        LinearEquiv.bijective (LinearEquiv.dualMap castR'.symm)
      exact h2.comp h1
    have hpQ1_inj : Function.Injective pairQ1 := by
      have h1 : Function.Injective (cupPairing b (by omega : q + 1 ≤ d)) :=
        (cupPairingEquiv b (by omega : q + 1 ≤ d)).injective
      have h2 : Function.Injective castR.symm.toLinearMap.dualMap :=
        LinearEquiv.injective (LinearEquiv.dualMap castR.symm)
      exact h2.comp h1
    have hL_rk : Module.finrank k (LinearMap.range (pairQ1.comp (ceDifferential k L k q))) =
        Module.finrank k (LinearMap.range (ceDifferential k L k q)) := by
      rw [LinearMap.range_comp]
      exact (Submodule.equivMapOfInjective _ hpQ1_inj _).symm.finrank_eq
    have hR_rk : Module.finrank k (LinearMap.range
        ((-(-1 : ℤ) ^ q) • (ceDifferential k L k r).dualMap.comp pairQ)) =
        Module.finrank k (LinearMap.range (ceDifferential k L k r)) := by
      have hunit : IsUnit ((-(-1 : ℤ) ^ q : ℤ) : k) := by
        push_cast; exact (isUnit_one.neg.pow q).neg
      have hsmul_r : LinearMap.range
          ((-(-1 : ℤ) ^ q) • (ceDifferential k L k r).dualMap.comp pairQ) =
          LinearMap.range ((ceDifferential k L k r).dualMap.comp pairQ) := by
        ext y; simp only [LinearMap.mem_range, LinearMap.smul_apply]
        constructor
        · rintro ⟨x, hx⟩
          exact ⟨(-(-1 : ℤ) ^ q) • x, by rw [map_zsmul, hx]⟩
        · rintro ⟨x, hx⟩
          obtain ⟨u, hu'⟩ := hunit
          refine ⟨(u⁻¹ : k) • x, ?_⟩
          rw [map_smul, hx, ← Int.cast_smul_eq_zsmul k, ← hu', smul_smul,
            mul_inv_cancel₀ u.ne_zero, one_smul]
      rw [hsmul_r, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hpQ_bij.2),
        LinearMap.finrank_range_dualMap_eq_finrank_range]
    rw [← hL_rk, hcomm, hR_rk]
  have hrk_d : Module.finrank k (LinearMap.range (ceDifferential k L k d)) = 0 := by
    have : Module.Finite k (cochain k L k (d + 1)) := finite_cochain _
    have : Subsingleton (cochain k L k (d + 1)) :=
      Module.finrank_zero_iff.mp (by
        rw [finrank_cochain_eq_choose k L (d + 1), Nat.choose_eq_zero_of_lt (by omega)])
    have h0 : ceDifferential k L k d = 0 := LinearMap.ext fun _ ↦ Subsingleton.elim _ _
    rw [h0, LinearMap.range_zero, finrank_bot]
  rw [finrank_ceCohomology_eq_sub k L p, finrank_ceCohomology_eq_sub k L (d - p),
    Nat.choose_symm hp]
  by_cases hp0 : p = 0
  · subst hp0; simp only [Nat.sub_zero, hrk_d]
    cases hd0 : d with
    | zero =>
      have : Module.finrank k (LinearMap.range (ceDifferential k L k 0)) = 0 := hd0 ▸ hrk_d
      rw [this]
    | succ m =>
      have h0 := hrk 0 (by omega)
      rw [hd0, show m + 1 - 1 - 0 = m by omega] at h0
      rw [h0]
  · by_cases hpd : p = d
    · subst hpd; simp only [Nat.sub_self, hrk_d]
      cases hd0 : d with
      | zero => exact absurd hd0 hp0
      | succ m =>
        have hm := hrk m (by omega)
        rw [hd0, show m + 1 - 1 - m = 0 by omega] at hm
        dsimp only
        rw [hm, Nat.sub_self, Nat.sub_zero, Nat.sub_zero]
    · have hp_lt : p < d := lt_of_le_of_ne hp hpd
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp0
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (show d - (q + 1) ≠ 0 by omega)
      rw [hr]
      have hA := hrk (q + 1) hp_lt
      have hB := hrk q (by omega)
      rw [show d - 1 - (q + 1) = r by omega] at hA
      rw [show d - 1 - q = r + 1 by omega] at hB
      dsimp only
      rw [hA, hB, Nat.sub_sub, Nat.sub_sub, add_comm]

end Unimodular

end LieModule.Cohomology
