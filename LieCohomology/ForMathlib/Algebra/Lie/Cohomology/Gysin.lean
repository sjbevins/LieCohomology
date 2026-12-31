/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.Dixmier
public import Mathlib.Algebra.Lie.Extension
public import Mathlib.Algebra.Lie.Quotient

/-!
# The Gysin exact sequence for a 1-dimensional central Lie ideal

For a 1-dimensional central ideal `I = R · z ⊆ LieAlgebra.center R L` acting trivially on `M`,
Cartan's magic formula gives `ι_z ∘ d = - d ∘ ι_z`, yielding a short exact sequence of cochain
complexes

`0 → C•(L ⧸ I, M) → C•(L, M) → C•(L ⧸ I, M)[-1] → 0`

whose connecting map `H^{p-1}(L ⧸ I, M) → H^{p+1}(L ⧸ I, M)` is (up to sign) cup product with
the extension 2-cocycle from `LieAlgebra.Extension.twoCocycleOf`.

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

namespace CentralLineSplitting

variable {I : LieIdeal R L} (s : CentralLineSplitting I)

/-- Linear section `(L ⧸ I) →ₗ[R] L` sending `mkQ x ↦ x - s.ψ x • s.z`. -/
def sec : (L ⧸ I) →ₗ[R] L :=
  I.toSubmodule.liftQ (LinearMap.id - s.ψ.smulRight s.z) fun x hx ↦ by
    rw [s.ideal_eq_span, Submodule.mem_span_singleton] at hx
    rcases hx with ⟨r, rfl⟩
    simp [LinearMap.mem_ker, s.ψ_z]

@[simp]
lemma sec_mkQ (x : L) : s.sec (I.mkQ x) = x - s.ψ x • s.z := rfl

lemma z_mem_ideal : s.z ∈ I := by
  rw [← LieSubmodule.mem_toSubmodule, s.ideal_eq_span]
  exact Submodule.subset_span (Set.mem_singleton_self s.z)

lemma mkQ_z : I.mkQ s.z = 0 :=
  (LieIdeal.mkQ_eq_zero I).mpr s.z_mem_ideal

lemma mkQ_sec (q : L ⧸ I) : I.mkQ (s.sec q) = q := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I.toSubmodule q
  change I.mkQ (x - s.ψ x • s.z) = I.mkQ x
  simp [map_sub, map_smul, s.mkQ_z]

@[simp]
lemma ψ_sec (q : L ⧸ I) : s.ψ (s.sec q) = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I.toSubmodule q
  change s.ψ (x - s.ψ x • s.z) = 0
  simp [map_sub, map_smul, s.ψ_z]

lemma decomp (x : L) : s.sec (I.mkQ x) + s.ψ x • s.z = x := by
  change (x - s.ψ x • s.z) + s.ψ x • s.z = x
  exact sub_add_cancel x (s.ψ x • s.z)

lemma sec_lie (q₁ q₂ : L ⧸ I) :
    s.sec ⁅q₁, q₂⁆ =
      ⁅s.sec q₁, s.sec q₂⁆ - s.ψ ⁅s.sec q₁, s.sec q₂⁆ • s.z := by
  have h : I.mkQ ⁅s.sec q₁, s.sec q₂⁆ = ⁅q₁, q₂⁆ := by
    rw [LieHom.map_lie, s.mkQ_sec, s.mkQ_sec]
  rw [← h, s.sec_mkQ]

end CentralLineSplitting

/-- When `z` is central and acts trivially on `M`, `ι_z` anticommutes with `d`. -/
lemma interiorProduct_ceDifferential_of_central {n : ℕ} {z : L}
    (hz : z ∈ LieAlgebra.center R L) (hact : ∀ m : M, ⁅z, m⁆ = 0)
    (α : cochain R L M (n + 1)) :
    interiorProduct z (ceDifferential R L M (n + 1) α) =
      - ceDifferential R L M n (interiorProduct z α) := by
  have hL : lieDeriv z α = 0 := by
    ext v
    simp only [lieDeriv_apply, hact, zero_apply]
    have hzero : ∀ i : Fin (n + 1), α (Function.update v i ⁅z, v i⁆) = 0 := fun i ↦ by
      have hzi : ⁅z, v i⁆ = 0 := by
        rw [LieModule.mem_maxTrivSubmodule] at hz
        rw [← lie_skew, hz (v i), neg_zero]
      rw [hzi]
      exact α.map_update_zero v i
    simp [hzero]
  have hcart := interiorProduct_ceDifferential_succ R L M n z α
  rw [hL] at hcart
  exact eq_neg_of_add_eq_zero_left hcart

omit [LieRingModule L M] [LieModule R L M] in
/-- Wedge product `ψ ∧ - : C^n(L ⧸ I, M) →ₗ[R] C^{n+1}(L, M)` for a central line
splitting. -/
def wedgePsi {I : LieIdeal R L} (s : CentralLineSplitting I) (n : ℕ) :
    cochain R (L ⧸ I) M n →ₗ[R] cochain R L M (n + 1) where
  toFun β :=
    { toFun := fun v ↦
        ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • s.ψ (v i) • β (I.mkQ ∘ i.removeNth v)
      map_update_add' := @fun inst v k x y ↦ by
        have hinst : inst = instDecidableEqFin (n + 1) := Subsingleton.elim _ _
        subst hinst
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hik : i = k
        · subst i
          have hrm : ∀ z : L, k.removeNth (Function.update v k z) = k.removeNth v := fun z ↦ by
            funext t; exact Function.update_of_ne (k.succAbove_ne t) z v
          simp only [Function.update_self, hrm, map_add, add_smul, smul_add]
        · obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq (Ne.symm hik)
          have hrm : ∀ z : L,
              I.mkQ ∘ i.removeNth (Function.update v k z) =
                Function.update (I.mkQ ∘ i.removeNth v) k' (I.mkQ z) := fun z ↦ by
            funext t
            change I.mkQ (Function.update v k z (i.succAbove t)) = _
            by_cases ht : t = k'
            · subst t; rw [hk', Function.update_self, Function.update_self]
            · rw [Function.update_of_ne (hk' ▸ i.succAbove_right_injective.ne ht),
                Function.update_of_ne ht]; rfl
          rw [Function.update_of_ne hik, Function.update_of_ne hik, Function.update_of_ne hik,
            hrm (x + y), hrm x, hrm y, map_add, β.map_update_add, smul_add, smul_add]
      map_update_smul' := @fun inst v k r x ↦ by
        have hinst : inst = instDecidableEqFin (n + 1) := Subsingleton.elim _ _
        subst hinst
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hik : i = k
        · subst i
          have hrm : ∀ z : L, k.removeNth (Function.update v k z) = k.removeNth v := fun z ↦ by
            funext t; exact Function.update_of_ne (k.succAbove_ne t) z v
          simp only [Function.update_self, hrm, map_smul, RingHom.id_apply, smul_assoc,
            smul_comm ((-1 : ℤ) ^ k.val)]
        · obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq (Ne.symm hik)
          have hrm : ∀ z : L,
              I.mkQ ∘ i.removeNth (Function.update v k z) =
                Function.update (I.mkQ ∘ i.removeNth v) k' (I.mkQ z) := fun z ↦ by
            funext t
            change I.mkQ (Function.update v k z (i.succAbove t)) = _
            by_cases ht : t = k'
            · subst t; rw [hk', Function.update_self, Function.update_self]
            · rw [Function.update_of_ne (hk' ▸ i.succAbove_right_injective.ne ht),
                Function.update_of_ne ht]; rfl
          rw [Function.update_of_ne hik, Function.update_of_ne hik,
            hrm (r • x), hrm x, map_smul, β.map_update_smul, RingHom.id_apply,
            smul_comm (s.ψ (v i)) r, smul_comm ((-1 : ℤ) ^ i.val) r]
      map_eq_zero_of_eq' := fun v a b hv hab ↦ by
        -- Reuse the exact cancellation structure via `Fin.removeNth` and `alternating_moveRight`.
        have hzero : ∀ i : Fin (n + 1), i ≠ a → i ≠ b →
            β (I.mkQ ∘ i.removeNth v) = 0 := fun i hia hib ↦ by
          obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq hia.symm
          obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq hib.symm
          exact β.map_eq_zero_of_eq _ (by
            change I.mkQ (v (i.succAbove a')) = I.mkQ (v (i.succAbove b'))
            rw [ha', hb', hv]) (fun h ↦ hab (by rw [← ha', ← hb', h]))
        have hrm_pair : ∀ (x y : Fin (n + 1)), x < y → v x = v y →
            β (I.mkQ ∘ x.removeNth v) =
              (-1 : ℤ) ^ (y.val - x.val - 1) • β (I.mkQ ∘ y.removeNth v) :=
          fun _ _ hxy hveq ↦
            alternating_removeNth_pair (β.compLinearMap I.mkQ.toLinearMap) v hxy hveq
        calc ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • s.ψ (v i) • β (I.mkQ ∘ i.removeNth v)
            = ∑ i ∈ ({a, b} : Finset (Fin (n + 1))),
                (-1 : ℤ) ^ i.val • s.ψ (v i) • β (I.mkQ ∘ i.removeNth v) := by
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
              simp [hzero i hi.1 hi.2]
          _ = (-1 : ℤ) ^ a.val • s.ψ (v a) • β (I.mkQ ∘ a.removeNth v) +
              (-1 : ℤ) ^ b.val • s.ψ (v b) • β (I.mkQ ∘ b.removeNth v) :=
              Finset.sum_pair hab
          _ = 0 := by
              rcases lt_or_gt_of_ne hab with hlt | hgt
              · rw [hrm_pair a b hlt hv, hv, smul_comm (s.ψ (v b)), smul_smul]
                have hpow : (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ (b.val - a.val - 1) =
                    -((-1 : ℤ) ^ b.val) := by
                  rw [← pow_add]
                  have he : a.val + (b.val - a.val - 1) + 1 = b.val := by omega
                  calc (-1 : ℤ) ^ (a.val + (b.val - a.val - 1))
                      = -((-1 : ℤ) ^ (a.val + (b.val - a.val - 1) + 1)) := by
                        rw [pow_succ]; ring
                    _ = -((-1 : ℤ) ^ b.val) := by rw [he]
                rw [hpow, neg_smul, neg_add_cancel]
              · rw [hrm_pair b a hgt hv.symm, ← hv, smul_comm (s.ψ (v a)), smul_smul]
                have hpow : (-1 : ℤ) ^ b.val * (-1 : ℤ) ^ (a.val - b.val - 1) =
                    -((-1 : ℤ) ^ a.val) := by
                  rw [← pow_add]
                  have he : b.val + (a.val - b.val - 1) + 1 = a.val := by omega
                  calc (-1 : ℤ) ^ (b.val + (a.val - b.val - 1))
                      = -((-1 : ℤ) ^ (b.val + (a.val - b.val - 1) + 1)) := by
                        rw [pow_succ]; ring
                    _ = -((-1 : ℤ) ^ a.val) := by rw [he]
                rw [hpow, neg_smul, add_neg_cancel] }
  map_add' β₁ β₂ := by
    ext v
    change ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • s.ψ (v i) • (β₁ _ + β₂ _) =
      (∑ i : Fin (n + 1), _) + ∑ i : Fin (n + 1), _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_add, smul_add]
  map_smul' r β := by
    ext v
    change ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • s.ψ (v i) • (r • β _) =
      r • ∑ i : Fin (n + 1), _
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_comm (s.ψ (v i)) r, smul_comm ((-1 : ℤ) ^ i.val) r]

omit [LieRingModule L M] [LieModule R L M] in
lemma interiorProduct_z_wedgePsi {I : LieIdeal R L} (s : CentralLineSplitting I) {n : ℕ}
    (β : cochain R (L ⧸ I) M n) :
    interiorProduct s.z (wedgePsi M s n β) = β.compLinearMap I.mkQ.toLinearMap := by
  ext v
  simp only [interiorProduct_apply, wedgePsi, LinearMap.coe_mk, AddHom.coe_mk,
    AlternatingMap.coe_mk, MultilinearMap.coe_mk, AlternatingMap.compLinearMap_apply]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, s.ψ_z,
    Fin.removeNth_zero]
  have htail : ∀ k : Fin n,
      β (I.mkQ ∘ k.succ.removeNth (Matrix.vecCons s.z v)) = 0 := fun k ↦ by
    refine β.map_coord_zero ⟨0, k.pos⟩ ?_
    change I.mkQ (Matrix.vecCons s.z v (k.succ.succAbove ⟨0, k.pos⟩)) = 0
    rw [Fin.succAbove_of_castSucc_lt k.succ ⟨0, k.pos⟩ (by
      change (0 : ℕ) < k.val + 1; omega)]
    exact s.mkQ_z
  simp only [htail, smul_zero, Finset.sum_const_zero, add_zero]
  rfl

omit [LieRingModule L M] [LieModule R L M] in
lemma interiorProduct_sec_wedgePsi {I : LieIdeal R L} (s : CentralLineSplitting I) {n : ℕ}
    (q : L ⧸ I) (β : cochain R (L ⧸ I) M (n + 1)) :
    interiorProduct (s.sec q) (wedgePsi M s (n + 1) β) =
      - wedgePsi M s n (interiorProduct q β) := by
  ext v
  simp only [interiorProduct_apply, wedgePsi, LinearMap.coe_mk, AddHom.coe_mk,
    AlternatingMap.coe_mk, MultilinearMap.coe_mk, neg_apply]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    s.ψ_sec, zero_smul, smul_zero, zero_add]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrm : I.mkQ ∘ k.succ.removeNth (Matrix.vecCons (s.sec q) v) =
      Matrix.vecCons q (I.mkQ ∘ k.removeNth v) := by
    funext i
    cases i using Fin.cases with
    | zero =>
      change I.mkQ (Matrix.vecCons (s.sec q) v (k.succ.succAbove 0)) = q
      rw [Fin.succAbove_of_castSucc_lt k.succ 0 (Fin.succ_pos k)]
      exact s.mkQ_sec q
    | succ j =>
      change I.mkQ (Matrix.vecCons (s.sec q) v (k.succ.succAbove j.succ)) =
        I.mkQ (v (k.succAbove j))
      rw [Fin.succ_succAbove_succ]
      rfl
  rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, hrm]

omit [LieRingModule L M] [LieModule R L M] in
/-- Decomposition of any positive-degree cochain `α ∈ C^{n+1}(L, M)` along a central line
splitting `s`: `α = ψ ∧ sec*(ι_z α) + mkQ*(sec* α)`. -/
lemma cochain_decomp_central {I : LieIdeal R L} (s : CentralLineSplitting I) :
    ∀ (n : ℕ) (α : cochain R L M (n + 1)),
      α = wedgePsi M s n ((interiorProduct s.z α).compLinearMap s.sec) +
        (α.compLinearMap s.sec).compLinearMap I.mkQ.toLinearMap
  | 0, α => by
    apply cochain_ext_interiorProduct
    intro x
    ext v
    have hsplit : x = s.sec (I.mkQ x) + s.ψ x • s.z := (s.decomp x).symm
    have hlin : ∀ β : cochain R L M 1,
        interiorProduct x β =
          interiorProduct (s.sec (I.mkQ x)) β + s.ψ x • interiorProduct s.z β := fun β ↦ by
      ext u
      simp only [interiorProduct_apply, add_apply, smul_apply]
      conv_lhs => rw [hsplit]
      rw [β.map_vecCons_add, β.map_vecCons_smul]
    have h1 : interiorProduct s.z
        (wedgePsi M s 0 ((interiorProduct s.z α).compLinearMap s.sec) +
          (α.compLinearMap s.sec).compLinearMap I.mkQ.toLinearMap) =
        interiorProduct s.z α := by
      rw [map_add, interiorProduct_z_wedgePsi]
      ext u
      have hu : u = Fin.elim0 := Subsingleton.elim _ _
      subst hu
      change α (Matrix.vecCons s.z fun i ↦ s.sec (I.mkQ.toLinearMap i.elim0)) +
          α (fun i ↦ s.sec (I.mkQ.toLinearMap (Matrix.vecCons s.z Fin.elim0 i))) =
        α (Matrix.vecCons s.z Fin.elim0)
      have hz : α (fun i ↦ s.sec (I.mkQ.toLinearMap (Matrix.vecCons s.z Fin.elim0 i))) = 0 :=
        (α.compLinearMap s.sec).map_coord_zero 0 (by simp [s.mkQ_z])
      rw [hz, add_zero]
      exact congrArg α (by ext i; rw [Fin.eq_zero i]; rfl)
    have h2 : ∀ q : L ⧸ I, interiorProduct (s.sec q)
        (wedgePsi M s 0 ((interiorProduct s.z α).compLinearMap s.sec) +
          (α.compLinearMap s.sec).compLinearMap I.mkQ.toLinearMap) =
        interiorProduct (s.sec q) α := fun q ↦ by
      ext u
      have hu : u = Fin.elim0 := Subsingleton.elim _ _
      subst hu
      change (∑ i : Fin 1, (-1 : ℤ) ^ i.val • s.ψ (Matrix.vecCons (s.sec q) Fin.elim0 i) •
            ((interiorProduct s.z α).compLinearMap s.sec)
              (I.mkQ ∘ i.removeNth (Matrix.vecCons (s.sec q) Fin.elim0))) +
          α (fun i : Fin 1 ↦ s.sec (I.mkQ (Matrix.vecCons (s.sec q) Fin.elim0 i))) =
        α (Matrix.vecCons (s.sec q) Fin.elim0)
      rw [Fin.sum_univ_one]
      simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, s.ψ_sec, zero_smul,
        zero_add]
      exact congrArg α (funext fun i ↦ by rw [Fin.eq_zero i]; exact congrArg s.sec (s.mkQ_sec q))
    change interiorProduct x α v = interiorProduct x _ v
    rw [hlin, hlin, h1, h2 (I.mkQ x)]
  | n + 1, α => by
    apply cochain_ext_interiorProduct
    intro x
    have hsplit : x = s.sec (I.mkQ x) + s.ψ x • s.z := (s.decomp x).symm
    have hlin : ∀ β : cochain R L M (n + 2),
        interiorProduct x β =
          interiorProduct (s.sec (I.mkQ x)) β + s.ψ x • interiorProduct s.z β := fun β ↦ by
      ext u
      simp only [interiorProduct_apply, add_apply, smul_apply]
      conv_lhs => rw [hsplit]
      rw [β.map_vecCons_add, β.map_vecCons_smul]
    rw [hlin, hlin]
    congr 1
    · let q : L ⧸ I := I.mkQ x
      rw [map_add, interiorProduct_sec_wedgePsi]
      have hres : interiorProduct (s.sec q)
            ((α.compLinearMap s.sec).compLinearMap I.mkQ.toLinearMap) =
          ((interiorProduct (s.sec q) α).compLinearMap s.sec).compLinearMap I.mkQ.toLinearMap := by
        ext u
        simp only [interiorProduct_apply, AlternatingMap.compLinearMap_apply]
        congr 1; ext i; cases i using Fin.cases with
        | zero => simp [s.mkQ_sec q]
        | succ j => rfl
      rw [hres]
      have hih := cochain_decomp_central s n (interiorProduct (s.sec q) α)
      have hswap : interiorProduct q ((interiorProduct s.z α).compLinearMap s.sec) =
          - (interiorProduct s.z (interiorProduct (s.sec q) α)).compLinearMap s.sec := by
        ext u
        have h' := congrFun (congrArg DFunLike.coe
          (interiorProduct_comm_swap M (s.sec q) s.z α)) (s.sec ∘ u)
        simp only [interiorProduct_apply, AlternatingMap.compLinearMap_apply, neg_apply] at h' ⊢
        convert h' using 2
        · congr 1; funext i; cases i using Fin.cases <;> rfl
        · rfl
      rw [hswap, map_neg, neg_neg]
      exact hih
    · congr 1
      rw [map_add, interiorProduct_z_wedgePsi]
      have hzero : interiorProduct s.z
            ((α.compLinearMap s.sec).compLinearMap I.mkQ.toLinearMap) = 0 := by
        ext u
        simp only [interiorProduct_apply, AlternatingMap.compLinearMap_apply, zero_apply]
        exact (α.compLinearMap s.sec).map_coord_zero 0 (by simp [s.mkQ_z])
      rw [hzero, add_zero]
      have hih := cochain_decomp_central s n (interiorProduct s.z α)
      have hzz : interiorProduct s.z (interiorProduct s.z α) = 0 := by
        ext u; simp
      have h0 : (interiorProduct s.z (interiorProduct s.z α)).compLinearMap s.sec = 0 := by
        rw [hzz]; ext u; rfl
      rw [h0, map_zero, zero_add] at hih
      exact hih

/-- The shifted quotient complex `C^{\bullet - 1}(L ⧸ I, M)` (zero in degree `0`). -/
def shiftedQuotComplex (I : LieIdeal R L) [LieRingModule (L ⧸ I) M] [LieModule R (L ⧸ I) M] :
    CochainComplex (ModuleCat.{v} R) ℕ :=
  CochainComplex.of
    (fun
      | 0 => ModuleCat.of R PUnit.{v + 1}
      | n + 1 => ModuleCat.of R (cochain R (L ⧸ I) M n))
    (fun
      | 0 => 0
      | n + 1 => ModuleCat.ofHom (-ceDifferential R (L ⧸ I) M n))
    (fun n ↦ by
      cases n with
      | zero => simp
      | succ m =>
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun α ↦ ?_
        change (-ceDifferential R (L ⧸ I) M (m + 1)) ((-ceDifferential R (L ⧸ I) M m) α) = 0
        simp only [LinearMap.neg_apply, map_neg, neg_neg]
        exact LinearMap.congr_fun (ceDifferential_comp_ceDifferential R (L ⧸ I) M m) α)

omit [LieRingModule L M] [LieModule R L M] in
@[simp]
lemma shiftedQuotComplex_d_zero (I : LieIdeal R L)
    [LieRingModule (L ⧸ I) M] [LieModule R (L ⧸ I) M] :
    (shiftedQuotComplex M I).d 0 1 = 0 := by
  dsimp only [shiftedQuotComplex]
  exact CochainComplex.of_d _ _ 0

omit [LieRingModule L M] [LieModule R L M] in
@[simp]
lemma shiftedQuotComplex_d_succ (I : LieIdeal R L)
    [LieRingModule (L ⧸ I) M] [LieModule R (L ⧸ I) M] (n : ℕ) :
    (shiftedQuotComplex M I).d (n + 1) (n + 2) =
      ModuleCat.ofHom (-ceDifferential R (L ⧸ I) M n) := by
  dsimp only [shiftedQuotComplex]
  exact CochainComplex.of_d _ _ (n + 1)

open CategoryTheory in
/-- For a 1-dimensional central ideal `I` with trivial action on `M`, the Gysin short exact
sequence is `0 → C•(L ⧸ I, M) → C•(L, M) → C•(L ⧸ I, M)[-1] → 0`, with connecting map
`H^{p-1}(L ⧸ I, M) → H^{p+1}(L ⧸ I, M)` given (up to sign) by cup product with the extension
2-cocycle `LieAlgebra.Extension.twoCocycleOf` determined by `s`. -/
def gysinShortComplex {I : LieIdeal R L} [LieModule.IsTrivial L M]
    [LieRingModule (L ⧸ I) M] [LieModule R (L ⧸ I) M] [LieModule.IsTrivial (L ⧸ I) M]
    (s : CentralLineSplitting I) :
    ShortComplex (CochainComplex (ModuleCat.{v} R) ℕ) :=
  let incl : ceCochainComplex R (L ⧸ I) M ⟶ ceCochainComplex R L M :=
    { f := fun n ↦ ModuleCat.ofHom
        { toFun := fun α ↦ α.compLinearMap I.mkQ.toLinearMap
          map_add' := fun _ _ ↦ by ext v; rfl
          map_smul' := fun _ _ ↦ by ext v; rfl }
      comm' := fun i j hij ↦ by
        simp only [ComplexShape.up_Rel] at hij
        subst hij
        rw [ceCochainComplex_d, ceCochainComplex_d]
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun α ↦ ?_
        let α₀ : cochain R (L ⧸ I) M i := α
        change ceDifferential R L M i (α₀.compLinearMap I.mkQ.toLinearMap) =
          (ceDifferential R (L ⧸ I) M i α₀).compLinearMap I.mkQ.toLinearMap
        ext v
        cases i with
        | zero =>
          simp only [AlternatingMap.compLinearMap_apply, ceDifferential_zero_apply,
            trivial_lie_zero]
        | succ m =>
          simp only [AlternatingMap.compLinearMap_apply, ceDifferential_succ_apply_of_isTrivial]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          congr 2; ext k; cases k using Fin.cases with
          | zero => exact I.mkQ.map_lie (v p.val.1) (v p.val.2)
          | succ l => rfl }
  let proj : ceCochainComplex R L M ⟶ shiftedQuotComplex M I :=
    { f := fun
        | 0 => 0
        | n + 1 => ModuleCat.ofHom
          { toFun := fun α ↦ (interiorProduct s.z α).compLinearMap s.sec
            map_add' := fun _ _ ↦ by ext v; rfl
            map_smul' := fun _ _ ↦ by ext v; rfl }
      comm' := fun i j hij ↦ by
        simp only [ComplexShape.up_Rel] at hij
        subst hij
        cases i with
        | zero =>
          change (0 : (ceCochainComplex R L M).X 0 ⟶ (shiftedQuotComplex M I).X 0) ≫
              (shiftedQuotComplex M I).d 0 1 =
            (ceCochainComplex R L M).d 0 1 ≫
              ModuleCat.ofHom
                { toFun := fun α ↦ (interiorProduct s.z α).compLinearMap s.sec
                  map_add' := fun _ _ ↦ by ext v; rfl
                  map_smul' := fun _ _ ↦ by ext v; rfl }
          rw [Limits.zero_comp, ceCochainComplex_d]
          apply ModuleCat.hom_ext
          refine LinearMap.ext fun α ↦ ?_
          let α₀ : cochain R L M 0 := α
          change 0 = (interiorProduct s.z (ceDifferential R L M 0 α₀)).compLinearMap s.sec
          rw [interiorProduct_ceDifferential_zero]
          ext u
          have hu : u = Fin.elim0 := Subsingleton.elim _ _
          subst hu
          simp [lieDeriv_apply, trivial_lie_zero]
        | succ n =>
          change ModuleCat.ofHom
                { toFun := fun α ↦ (interiorProduct s.z α).compLinearMap s.sec
                  map_add' := fun _ _ ↦ by ext v; rfl
                  map_smul' := fun _ _ ↦ by ext v; rfl } ≫
              (shiftedQuotComplex M I).d (n + 1) (n + 2) =
            (ceCochainComplex R L M).d (n + 1) (n + 2) ≫
              ModuleCat.ofHom
                { toFun := fun α ↦ (interiorProduct s.z α).compLinearMap s.sec
                  map_add' := fun _ _ ↦ by ext v; rfl
                  map_smul' := fun _ _ ↦ by ext v; rfl }
          rw [ceCochainComplex_d, shiftedQuotComplex_d_succ]
          apply ModuleCat.hom_ext
          refine LinearMap.ext fun α ↦ ?_
          let α₀ : cochain R L M (n + 1) := α
          change - ceDifferential R (L ⧸ I) M n ((interiorProduct s.z α₀).compLinearMap s.sec) =
            (interiorProduct s.z (ceDifferential R L M (n + 1) α₀)).compLinearMap s.sec
          rw [interiorProduct_ceDifferential_of_central M s.z_mem_center
            (fun m ↦ trivial_lie_zero L M s.z m) α₀]
          have hneg : ∀ γ : cochain R L M (n + 1),
              (-γ).compLinearMap s.sec = -(γ.compLinearMap s.sec) := fun _ ↦ by ext v; rfl
          rw [hneg]
          congr 1
          symm
          have hsec_d :
              (ceDifferential R L M n (interiorProduct s.z α₀)).compLinearMap s.sec =
                ceDifferential R (L ⧸ I) M n ((interiorProduct s.z α₀).compLinearMap s.sec) := by
            ext v
            cases n with
            | zero => simp [ceDifferential_zero_apply, trivial_lie_zero]
            | succ m =>
              simp only [AlternatingMap.compLinearMap_apply, ceDifferential_succ_apply,
                trivial_lie_zero, smul_zero, Finset.sum_const_zero, zero_add]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              have hbr : ⁅s.sec (v p.val.1), s.sec (v p.val.2)⁆ =
                  s.sec ⁅v p.val.1, v p.val.2⁆ +
                    s.ψ ⁅s.sec (v p.val.1), s.sec (v p.val.2)⁆ • s.z := by
                rw [s.sec_lie]; abel
              have hzero : (interiorProduct s.z α₀) (Matrix.vecCons s.z
                    (s.sec ∘ removeTwo p.val.1 p.val.2 p.property v)) = 0 :=
                α₀.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by simp)
              change (-1 : ℤ) ^ (p.val.1.val + p.val.2.val) •
                  (interiorProduct s.z α₀) (Matrix.vecCons
                    ⁅s.sec (v p.val.1), s.sec (v p.val.2)⁆
                    (s.sec ∘ removeTwo p.val.1 p.val.2 p.property v)) = _
              rw [hbr, (interiorProduct s.z α₀).map_vecCons_add,
                (interiorProduct s.z α₀).map_vecCons_smul, hzero, smul_zero, add_zero]
              congr 2; funext i; cases i using Fin.cases <;> rfl
          exact hsec_d }
  CategoryTheory.ShortComplex.mk incl proj (by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
    cases n with
    | zero => simp [proj]
    | succ m =>
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun β ↦ ?_
      let β₀ : cochain R (L ⧸ I) M (m + 1) := β
      change (interiorProduct s.z (β₀.compLinearMap I.mkQ.toLinearMap)).compLinearMap s.sec = 0
      ext v
      simp only [AlternatingMap.compLinearMap_apply, interiorProduct_apply, zero_apply]
      exact β₀.map_coord_zero 0 (by simp [s.mkQ_z]))

open CategoryTheory in
/-- Exactness of the Gysin short exact sequence. -/
theorem gysinShortExact {I : LieIdeal R L} [LieModule.IsTrivial L M]
    [LieRingModule (L ⧸ I) M] [LieModule R (L ⧸ I) M] [LieModule.IsTrivial (L ⧸ I) M]
    (s : CentralLineSplitting I) :
    (gysinShortComplex M s).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  cases n with
  | zero =>
    refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
    · intro α
      let α₀ : cochain R L M 0 := α
      constructor
      · intro _
        refine ⟨α₀.compLinearMap s.sec, ?_⟩
        change (α₀.compLinearMap s.sec).compLinearMap I.mkQ.toLinearMap = α₀
        ext v; exact congrArg α₀ (Subsingleton.elim _ _)
      · rintro ⟨_, _⟩
        exact Subsingleton.elim (α := PUnit.{v + 1}) _ _
    · intro β₁ β₂ hβ
      let b₁ : cochain R (L ⧸ I) M 0 := β₁
      let b₂ : cochain R (L ⧸ I) M 0 := β₂
      have hβ' : b₁.compLinearMap I.mkQ.toLinearMap = b₂.compLinearMap I.mkQ.toLinearMap := hβ
      have h' : b₁ (I.mkQ ∘ s.sec ∘ Fin.elim0) = b₂ (I.mkQ ∘ s.sec ∘ Fin.elim0) :=
        congrFun (congrArg DFunLike.coe hβ') (s.sec ∘ Fin.elim0)
      change b₁ = b₂
      ext v
      exact (congrArg b₁ (Subsingleton.elim _ _)).trans
        (h'.trans (congrArg b₂ (Subsingleton.elim _ _)))
    · intro (a : PUnit.{v + 1})
      exact ⟨0, Subsingleton.elim (α := PUnit.{v + 1}) _ a⟩
  | succ m =>
    refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
    · intro α
      let α₀ : cochain R L M (m + 1) := α
      constructor
      · intro hα
        have hα' : (interiorProduct s.z α₀).compLinearMap s.sec = 0 := hα
        have hι0 : interiorProduct s.z α₀ = 0 := by
          cases m with
          | zero =>
            ext u
            have hu : u = Fin.elim0 := Subsingleton.elim _ _
            subst hu
            exact (congrArg (interiorProduct s.z α₀) (Subsingleton.elim _ _)).trans
              (congrFun (congrArg DFunLike.coe hα') Fin.elim0)
          | succ k =>
            have hd := cochain_decomp_central M s k (interiorProduct s.z α₀)
            have hzz : interiorProduct s.z (interiorProduct s.z α₀) = 0 := by
              ext u; simp
            have h0 : (interiorProduct s.z (interiorProduct s.z α₀)).compLinearMap s.sec = 0 := by
              rw [hzz]; ext u; rfl
            rw [h0, map_zero, zero_add] at hd
            rw [hα', show (0 : cochain R (L ⧸ I) M (k + 1)).compLinearMap I.mkQ.toLinearMap = 0
              from by ext u; rfl] at hd
            exact hd
        refine ⟨α₀.compLinearMap s.sec, ?_⟩
        change (α₀.compLinearMap s.sec).compLinearMap I.mkQ.toLinearMap = α₀
        have hd := cochain_decomp_central M s m α₀
        rw [hι0, show (0 : cochain R L M m).compLinearMap s.sec = 0 from by ext u; rfl,
          map_zero, zero_add] at hd
        exact hd.symm
      · rintro ⟨β, rfl⟩
        let β₀ : cochain R (L ⧸ I) M (m + 1) := β
        change (interiorProduct s.z (β₀.compLinearMap I.mkQ.toLinearMap)).compLinearMap s.sec = 0
        ext v
        simp only [AlternatingMap.compLinearMap_apply, interiorProduct_apply, zero_apply]
        exact β₀.map_coord_zero 0 (by simp [s.mkQ_z])
    · intro β₁ β₂ hβ
      let b₁ : cochain R (L ⧸ I) M (m + 1) := β₁
      let b₂ : cochain R (L ⧸ I) M (m + 1) := β₂
      have hβ' : b₁.compLinearMap I.mkQ.toLinearMap = b₂.compLinearMap I.mkQ.toLinearMap := hβ
      change b₁ = b₂
      ext v
      have h' := congrFun (congrArg DFunLike.coe hβ') (s.sec ∘ v)
      change b₁ (I.mkQ ∘ s.sec ∘ v) = b₂ (I.mkQ ∘ s.sec ∘ v) at h'
      have hcomp : I.mkQ ∘ s.sec ∘ v = v := by funext i; exact s.mkQ_sec (v i)
      simpa [hcomp] using h'
    · intro β
      let β₀ : cochain R (L ⧸ I) M m := β
      refine ⟨wedgePsi M s m β₀, ?_⟩
      change (interiorProduct s.z (wedgePsi M s m β₀)).compLinearMap s.sec = β₀
      rw [interiorProduct_z_wedgePsi]
      ext v
      change β₀ (I.mkQ ∘ s.sec ∘ v) = β₀ v
      congr 1; funext i; exact s.mkQ_sec (v i)

end Gysin

end LieModule.Cohomology
