/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.CartanMagic
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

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

namespace CodimOneSplitting

variable {I : LieIdeal R L} (s : CodimOneSplitting I)

/-- Linear projection `L →ₗ[R] I` along `R · s.X`, sending `x ↦ x - s.φ x • s.X`. -/
def projI : L →ₗ[R] I where
  toFun x := ⟨x - s.φ x • s.X, by
    rw [← LieSubmodule.mem_toSubmodule, ← s.ker_φ, LinearMap.mem_ker, map_sub, map_smul,
      s.φ_X, smul_eq_mul, mul_one, sub_self]⟩
  map_add' x y := by
    apply Subtype.ext
    change (x + y) - s.φ (x + y) • s.X = (x - s.φ x • s.X) + (y - s.φ y • s.X)
    rw [map_add, add_smul]
    abel
  map_smul' r x := by
    apply Subtype.ext
    change r • x - s.φ (r • x) • s.X = r • (x - s.φ x • s.X)
    rw [map_smul, smul_sub, smul_assoc]

@[simp]
lemma projI_coe (x : L) : (s.projI x : L) = x - s.φ x • s.X := rfl

@[simp]
lemma φ_coe_mem (y : I) : s.φ (y : L) = 0 := by
  have hy : (y : L) ∈ LinearMap.ker s.φ := by
    rw [s.ker_φ]; exact y.property
  exact LinearMap.mem_ker.mp hy

@[simp]
lemma projI_X : s.projI s.X = 0 := by
  apply Subtype.ext
  simp [s.φ_X]

@[simp]
lemma projI_coe_mem (y : I) : s.projI (y : L) = y := by
  apply Subtype.ext
  simp [s.φ_coe_mem y]

lemma decomp (x : L) : (s.projI x : L) + s.φ x • s.X = x := by
  simp [sub_add_cancel]

lemma φ_bracket_mem (x : L) (y : I) : s.φ ⁅x, (y : L)⁆ = 0 :=
  s.φ_coe_mem ⟨⁅x, (y : L)⁆, I.lie_mem y.property⟩

end CodimOneSplitting

/-- Removing two entries `a < b` with `v a = v b` in opposite orders produces alternating-map
sign `(-1)^(b - a - 1)`. -/
lemma alternating_removeNth_pair {α : Type v} [AddCommGroup α] [Module R α]
    {N : Type v} [AddCommGroup N] [Module R N] {n : ℕ}
    (γ : α [⋀^Fin n]→ₗ[R] N) (v : Fin (n + 1) → α)
    {a b : Fin (n + 1)} (hab : a < b) (heq : v a = v b) :
    γ (a.removeNth v) = (-1 : ℤ) ^ (b.val - a.val - 1) • γ (b.removeNth v) := by
  cases n with
  | zero => exact absurd hab (by omega)
  | succ m =>
    have hidx : a.val + (b.val - a.val - 1) < m + 1 := by omega
    have hmove : a.removeNth v = fun i : Fin (m + 1) ↦
        if i.val < a.val then b.removeNth v i
        else if hi : i.val < a.val + (b.val - a.val - 1) then
          b.removeNth v ⟨i.val + 1, by omega⟩
        else if i.val = a.val + (b.val - a.val - 1) then b.removeNth v ⟨a.val, by omega⟩
        else b.removeNth v i := by
      funext i
      by_cases h1 : i.val < a.val
      · simp only [h1, ↓reduceIte, Fin.removeNth_apply]
        congr 1
        rw [Fin.succAbove_of_castSucc_lt a i (by change i.val < a.val; omega),
          Fin.succAbove_of_castSucc_lt b i (by change i.val < b.val; omega)]
      · by_cases h2 : i.val < a.val + (b.val - a.val - 1)
        · simp only [h1, h2, ↓reduceIte, ↓reduceDIte, Fin.removeNth_apply]
          congr 1
          rw [Fin.succAbove_of_le_castSucc a i (by change a.val ≤ i.val; omega),
            Fin.succAbove_of_castSucc_lt b ⟨i.val + 1, by omega⟩ (by
              change i.val + 1 < b.val; omega)]
          ext; rfl
        · by_cases h3 : i.val = a.val + (b.val - a.val - 1)
          · simp only [Fin.removeNth_apply]
            rw [ite_eq_right h1, dite_eq_right h2, ite_eq_left h3]
            have hai : a.succAbove i = b := by
              rw [Fin.succAbove_of_le_castSucc a i (by change a.val ≤ i.val; omega)]
              ext; change i.val + 1 = b.val; omega
            have hba : b.succAbove ⟨a.val, by omega⟩ = a := by
              rw [Fin.succAbove_of_castSucc_lt b ⟨a.val, by omega⟩ (by
                change a.val < b.val; omega)]
              rfl
            rw [hai, hba, heq]
          · simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte, Fin.removeNth_apply]
            congr 1
            rw [Fin.succAbove_of_le_castSucc a i (by change a.val ≤ i.val; omega),
              Fin.succAbove_of_le_castSucc b i (by change b.val ≤ i.val; omega)]
    rw [hmove, alternating_moveRight γ (b.removeNth v) a.val (b.val - a.val - 1) hidx]

/-- Wedge product `φ ∧ - : C^n(I, M) →ₗ[R] C^{n+1}(L, M)` associated to a splitting `s`. -/
def wedgePhi {I : LieIdeal R L} (s : CodimOneSplitting I) (n : ℕ) :
    cochain R I M n →ₗ[R] cochain R L M (n + 1) where
  toFun β :=
    { toFun := fun v ↦
        ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • s.φ (v i) • β (s.projI ∘ i.removeNth v)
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
        · obtain ⟨k', hk'⟩ : ∃ k' : Fin n, i.succAbove k' = k :=
            Fin.exists_succAbove_eq (Ne.symm hik)
          have hrm : ∀ z : L,
              s.projI ∘ i.removeNth (Function.update v k z) =
                Function.update (s.projI ∘ i.removeNth v) k' (s.projI z) := fun z ↦ by
            funext t
            change s.projI (Function.update v k z (i.succAbove t)) = _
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
        · obtain ⟨k', hk'⟩ : ∃ k' : Fin n, i.succAbove k' = k :=
            Fin.exists_succAbove_eq (Ne.symm hik)
          have hrm : ∀ z : L,
              s.projI ∘ i.removeNth (Function.update v k z) =
                Function.update (s.projI ∘ i.removeNth v) k' (s.projI z) := fun z ↦ by
            funext t
            change s.projI (Function.update v k z (i.succAbove t)) = _
            by_cases ht : t = k'
            · subst t; rw [hk', Function.update_self, Function.update_self]
            · rw [Function.update_of_ne (hk' ▸ i.succAbove_right_injective.ne ht),
                Function.update_of_ne ht]; rfl
          rw [Function.update_of_ne hik, Function.update_of_ne hik,
            hrm (r • x), hrm x, map_smul, β.map_update_smul, RingHom.id_apply,
            smul_comm (s.φ (v i)) r, smul_comm ((-1 : ℤ) ^ i.val) r]
      map_eq_zero_of_eq' := fun v a b hv hab ↦ by
        have hzero : ∀ i : Fin (n + 1), i ≠ a → i ≠ b →
            β (s.projI ∘ i.removeNth v) = 0 := fun i hia hib ↦ by
          obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq hia.symm
          obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq hib.symm
          exact β.map_eq_zero_of_eq _ (by
            change s.projI (v (i.succAbove a')) = s.projI (v (i.succAbove b'))
            rw [ha', hb', hv]) (fun h ↦ hab (by rw [← ha', ← hb', h]))
        have hpair : (-1 : ℤ) ^ a.val • s.φ (v a) • β (s.projI ∘ a.removeNth v) +
            (-1 : ℤ) ^ b.val • s.φ (v b) • β (s.projI ∘ b.removeNth v) = 0 := by
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · have hrel := alternating_removeNth_pair (β.compLinearMap s.projI) v hlt hv
            change β (s.projI ∘ a.removeNth v) =
              (-1 : ℤ) ^ (b.val - a.val - 1) • β (s.projI ∘ b.removeNth v) at hrel
            rw [hrel, hv, smul_comm (s.φ (v b)), smul_smul]
            have hpow : (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ (b.val - a.val - 1) =
                -((-1 : ℤ) ^ b.val) := by
              rw [← pow_add]
              have he : a.val + (b.val - a.val - 1) + 1 = b.val := by omega
              calc (-1 : ℤ) ^ (a.val + (b.val - a.val - 1))
                  = (-1 : ℤ) ^ (a.val + (b.val - a.val - 1)) * (-1) * (-1) := by ring
                _ = -((-1 : ℤ) ^ (a.val + (b.val - a.val - 1) + 1)) := by rw [pow_succ]; ring
                _ = -((-1 : ℤ) ^ b.val) := by rw [he]
            rw [hpow, neg_smul, neg_add_cancel]
          · have hrel := alternating_removeNth_pair (β.compLinearMap s.projI) v hgt hv.symm
            change β (s.projI ∘ b.removeNth v) =
              (-1 : ℤ) ^ (a.val - b.val - 1) • β (s.projI ∘ a.removeNth v) at hrel
            rw [hrel, ← hv, smul_comm (s.φ (v a)), smul_smul]
            have hpow : (-1 : ℤ) ^ b.val * (-1 : ℤ) ^ (a.val - b.val - 1) =
                -((-1 : ℤ) ^ a.val) := by
              rw [← pow_add]
              have he : b.val + (a.val - b.val - 1) + 1 = a.val := by omega
              calc (-1 : ℤ) ^ (b.val + (a.val - b.val - 1))
                  = (-1 : ℤ) ^ (b.val + (a.val - b.val - 1)) * (-1) * (-1) := by ring
                _ = -((-1 : ℤ) ^ (b.val + (a.val - b.val - 1) + 1)) := by rw [pow_succ]; ring
                _ = -((-1 : ℤ) ^ a.val) := by rw [he]
            rw [hpow, neg_smul, add_neg_cancel]
        calc ∑ i : Fin (n + 1),
                (-1 : ℤ) ^ i.val • s.φ (v i) • β (s.projI ∘ i.removeNth v)
            = ∑ i ∈ ({a, b} : Finset (Fin (n + 1))),
                (-1 : ℤ) ^ i.val • s.φ (v i) • β (s.projI ∘ i.removeNth v) := by
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
              simp [hzero i hi.1 hi.2]
          _ = (-1 : ℤ) ^ a.val • s.φ (v a) • β (s.projI ∘ a.removeNth v) +
              (-1 : ℤ) ^ b.val • s.φ (v b) • β (s.projI ∘ b.removeNth v) := by
              rw [Finset.sum_pair hab]
          _ = 0 := hpair }
  map_add' β₁ β₂ := by
    ext v
    change ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • s.φ (v i) • (β₁ _ + β₂ _) =
      (∑ i : Fin (n + 1), _) + ∑ i : Fin (n + 1), _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_add, smul_add]
  map_smul' r β := by
    ext v
    change ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • s.φ (v i) • (r • β _) =
      r • ∑ i : Fin (n + 1), _
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_comm (s.φ (v i)) r, smul_comm ((-1 : ℤ) ^ i.val) r]

omit [LieRingModule L M] [LieModule R L M] in
@[simp]
lemma wedgePhi_apply {I : LieIdeal R L} (s : CodimOneSplitting I) {n : ℕ}
    (β : cochain R I M n) (v : Fin (n + 1) → L) :
    wedgePhi M s n β v =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • s.φ (v i) • β (s.projI ∘ i.removeNth v) :=
  rfl

omit [LieRingModule L M] [LieModule R L M] in
lemma interiorProduct_X_wedgePhi {I : LieIdeal R L} (s : CodimOneSplitting I) {n : ℕ}
    (β : cochain R I M n) :
    interiorProduct s.X (wedgePhi M s n β) = β.compLinearMap s.projI := by
  ext v
  simp only [interiorProduct_apply, wedgePhi_apply, AlternatingMap.compLinearMap_apply]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, s.φ_X,
    Fin.removeNth_zero]
  have htail : ∀ k : Fin n,
      β (s.projI ∘ k.succ.removeNth (Matrix.vecCons s.X v)) = 0 := fun k ↦ by
    cases n with
    | zero => exact k.elim0
    | succ m =>
      refine β.map_coord_zero (0 : Fin (m + 1)) ?_
      change s.projI (Matrix.vecCons s.X v (k.succ.succAbove 0)) = 0
      rw [Fin.succAbove_of_castSucc_lt k.succ 0 (Fin.succ_pos k)]
      exact s.projI_X
  simp only [htail, smul_zero, Finset.sum_const_zero, add_zero]
  rfl

omit [LieRingModule L M] [LieModule R L M] in
lemma interiorProduct_mem_wedgePhi {I : LieIdeal R L} (s : CodimOneSplitting I) {n : ℕ}
    (y : I) (β : cochain R I M (n + 1)) :
    interiorProduct (y : L) (wedgePhi M s (n + 1) β) =
      - wedgePhi M s n (interiorProduct y β) := by
  ext v
  simp only [interiorProduct_apply, wedgePhi_apply, neg_apply]
  rw [Fin.sum_univ_succ]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, s.φ_coe_mem y,
    zero_smul, smul_zero, zero_add]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrm : s.projI ∘ k.succ.removeNth (Matrix.vecCons (y : L) v) =
      Matrix.vecCons y (s.projI ∘ k.removeNth v) := by
    funext i
    cases i using Fin.cases with
    | zero =>
      change s.projI (Matrix.vecCons (y : L) v (k.succ.succAbove 0)) = y
      rw [Fin.succAbove_of_castSucc_lt k.succ 0 (Fin.succ_pos k)]
      exact s.projI_coe_mem y
    | succ j =>
      change s.projI (Matrix.vecCons (y : L) v (k.succ.succAbove j.succ)) =
        s.projI (v (k.succAbove j))
      rw [Fin.succ_succAbove_succ]
      rfl
  rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, hrm]

omit [LieRingModule L M] [LieModule R L M] in
lemma wedgePhi_comp_incl {I : LieIdeal R L} (s : CodimOneSplitting I) {n : ℕ}
    (β : cochain R I M n) :
    (wedgePhi M s n β).compLinearMap I.incl.toLinearMap = 0 := by
  ext v
  simp only [AlternatingMap.compLinearMap_apply, wedgePhi_apply, zero_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by
    change (-1 : ℤ) ^ i.val • s.φ (v i : L) • _ = 0
    rw [s.φ_coe_mem (v i), zero_smul, smul_zero]

omit [LieRingModule L M] [LieModule R L M] in
lemma interiorProduct_comm_swap {n : ℕ} (x y : L) (α : cochain R L M (n + 2)) :
    interiorProduct x (interiorProduct y α) = - interiorProduct y (interiorProduct x α) := by
  ext v
  simp only [interiorProduct_apply, neg_apply]
  have hsw : Matrix.vecCons y (Matrix.vecCons x v) =
      Matrix.vecCons x (Matrix.vecCons y v) ∘ Equiv.swap 0 1 := by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ j =>
      cases j using Fin.cases with
      | zero => simp
      | succ k =>
        have h0 : k.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
        have h1 : k.succ.succ ≠ (1 : Fin (n + 2)) := fun h ↦
          Fin.succ_ne_zero k (Fin.succ_injective _ h)
        simp [Equiv.swap_apply_of_ne_of_ne h0 h1]
  rw [hsw, α.map_swap _ Fin.zero_ne_one]

omit [LieRingModule L M] [LieModule R L M] in
/-- Splitting decomposition of any positive-degree cochain `α ∈ C^{n+1}(L, M)`:
`α = φ ∧ res(ι_X α) + projI^*(res α)`. -/
lemma cochain_decomp {I : LieIdeal R L} (s : CodimOneSplitting I) :
    ∀ (n : ℕ) (α : cochain R L M (n + 1)),
      α = wedgePhi M s n ((interiorProduct s.X α).compLinearMap I.incl.toLinearMap) +
        (α.compLinearMap I.incl.toLinearMap).compLinearMap s.projI
  | 0, α => by
    apply cochain_ext_interiorProduct
    intro x
    ext v
    have hsplit : x = (s.projI x : L) + s.φ x • s.X := (s.decomp x).symm
    have h1 : interiorProduct s.X
        (wedgePhi M s 0 ((interiorProduct s.X α).compLinearMap I.incl.toLinearMap) +
          (α.compLinearMap I.incl.toLinearMap).compLinearMap s.projI) =
        interiorProduct s.X α := by
      rw [map_add, interiorProduct_X_wedgePhi]
      ext u
      have hu : u = Fin.elim0 := Subsingleton.elim _ _
      subst hu
      simp only [add_apply, AlternatingMap.compLinearMap_apply, interiorProduct_apply]
      have hzero : Matrix.vecCons s.X (Fin.elim0 : Fin 0 → L) = ![s.X] := rfl
      have hproj : s.projI s.X = 0 := s.projI_X
      have hz :
          α (fun i : Fin 1 ↦ I.incl.toLinearMap (s.projI (Matrix.vecCons s.X Fin.elim0 i))) =
          0 := α.map_coord_zero 0 (by simp [hproj])
      rw [hz, add_zero]
      exact congrArg α (by ext i; rw [Fin.eq_zero i]; rfl)
    have h2 : ∀ y : I, interiorProduct (y : L)
        (wedgePhi M s 0 ((interiorProduct s.X α).compLinearMap I.incl.toLinearMap) +
          (α.compLinearMap I.incl.toLinearMap).compLinearMap s.projI) =
        interiorProduct (y : L) α := fun y ↦ by
      ext u
      have hu : u = Fin.elim0 := Subsingleton.elim _ _
      subst hu
      change wedgePhi M s 0 ((interiorProduct s.X α).compLinearMap I.incl.toLinearMap)
          (Matrix.vecCons (y : L) Fin.elim0) +
        α (fun i : Fin 1 ↦ I.incl.toLinearMap (s.projI (Matrix.vecCons (y : L) Fin.elim0 i))) =
        α (Matrix.vecCons (y : L) Fin.elim0)
      rw [wedgePhi_apply, Fin.sum_univ_one]
      simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, s.φ_coe_mem y, zero_smul,
        zero_add]
      exact congrArg α (funext fun i ↦ by
        rw [Fin.eq_zero i]
        change (s.projI (y : L) : L) = (y : L)
        rw [s.projI_coe_mem y])
    have hlin : ∀ (β : cochain R L M 1),
        interiorProduct x β =
          interiorProduct (s.projI x : L) β + s.φ x • interiorProduct s.X β :=
      fun β ↦ by
        ext u
        simp only [interiorProduct_apply, add_apply, smul_apply]
        conv_lhs => rw [hsplit]
        rw [β.map_vecCons_add, β.map_vecCons_smul]
    change interiorProduct x α v = interiorProduct x _ v
    rw [hlin, hlin, h1, h2 (s.projI x)]
  | n + 1, α => by
    apply cochain_ext_interiorProduct
    intro x
    have hsplit : x = (s.projI x : L) + s.φ x • s.X := (s.decomp x).symm
    have hlin : ∀ (β : cochain R L M (n + 2)),
        interiorProduct x β =
          interiorProduct (s.projI x : L) β + s.φ x • interiorProduct s.X β :=
      fun β ↦ by
        ext u
        simp only [interiorProduct_apply, add_apply, smul_apply]
        conv_lhs => rw [hsplit]
        rw [β.map_vecCons_add, β.map_vecCons_smul]
    rw [hlin, hlin]
    congr 1
    · -- `x ∈ I`
      let y : I := s.projI x
      rw [map_add, interiorProduct_mem_wedgePhi]
      have hres : interiorProduct (y : L)
            ((α.compLinearMap I.incl.toLinearMap).compLinearMap s.projI) =
          ((interiorProduct (y : L) α).compLinearMap I.incl.toLinearMap).compLinearMap
            s.projI := by
        ext u
        simp only [interiorProduct_apply, AlternatingMap.compLinearMap_apply]
        congr 1; ext i; cases i using Fin.cases with
        | zero =>
          change (s.projI (y : L) : L) = (y : L)
          rw [s.projI_coe_mem y]
        | succ j => rfl
      rw [hres]
      have hih := cochain_decomp s n (interiorProduct (y : L) α)
      have hswap : interiorProduct y ((interiorProduct s.X α).compLinearMap I.incl.toLinearMap) =
          - (interiorProduct s.X (interiorProduct (y : L) α)).compLinearMap
            I.incl.toLinearMap := by
        ext u
        have h' := congrFun (congrArg DFunLike.coe
          (interiorProduct_comm_swap M (y : L) s.X α)) (I.incl ∘ u)
        simp only [interiorProduct_apply, AlternatingMap.compLinearMap_apply, neg_apply] at h' ⊢
        convert h' using 2
        · congr 1; funext i; cases i using Fin.cases <;> rfl
        · rfl
      rw [hswap, map_neg, neg_neg]
      exact hih
    · -- `x = s.X`
      congr 1
      rw [map_add, interiorProduct_X_wedgePhi]
      have hzero : interiorProduct s.X
            ((α.compLinearMap I.incl.toLinearMap).compLinearMap s.projI) = 0 := by
        ext u
        simp only [interiorProduct_apply, AlternatingMap.compLinearMap_apply, zero_apply]
        exact (α.compLinearMap I.incl.toLinearMap).map_coord_zero 0 (by simp [s.projI_X])
      rw [hzero, add_zero]
      have hih := cochain_decomp s n (interiorProduct s.X α)
      have hXX : interiorProduct s.X (interiorProduct s.X α) = 0 := by
        ext u; exact AlternatingMap.curryLeft_same α s.X |> fun h ↦ by
          simp only [interiorProduct_apply, zero_apply]
          exact congrFun (congrArg DFunLike.coe h) u
      have h0 : (interiorProduct s.X (interiorProduct s.X α)).compLinearMap I.incl.toLinearMap =
          0 := by rw [hXX]; ext u; rfl
      rw [h0, map_zero, zero_add] at hih
      exact hih

/-- Naturality of `ceDifferential` under restriction to the ideal `I`. -/
lemma res_ceDifferential {I : LieIdeal R L} (n : ℕ) (α : cochain R L M n) :
    (ceDifferential R L M n α).compLinearMap I.incl.toLinearMap =
      ceDifferential R I M n (α.compLinearMap I.incl.toLinearMap) := by
  ext v
  cases n with
  | zero =>
    simp only [AlternatingMap.compLinearMap_apply, ceDifferential_zero_apply]
    congr 1; exact congrArg α (Subsingleton.elim _ _)
  | succ m =>
    simp only [AlternatingMap.compLinearMap_apply, ceDifferential_succ_apply]
    congr 1
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      congr 2; ext i; cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl

/-- Lie derivative along `s.X` acting on ideal cochains `C^n(I, M)`. -/
def lieDerivIdeal {I : LieIdeal R L} (s : CodimOneSplitting I) (n : ℕ) :
    cochain R I M n →ₗ[R] cochain R I M n where
  toFun β := (lieDeriv s.X (β.compLinearMap s.projI)).compLinearMap I.incl.toLinearMap
  map_add' β₁ β₂ := by
    ext v
    have hcomp : (β₁ + β₂).compLinearMap s.projI =
        β₁.compLinearMap s.projI + β₂.compLinearMap s.projI := by ext u; rfl
    rw [AlternatingMap.compLinearMap_apply, hcomp, map_add]
    rfl
  map_smul' r β := by
    ext v
    have hcomp : (r • β).compLinearMap s.projI = r • β.compLinearMap s.projI := by ext u; rfl
    rw [AlternatingMap.compLinearMap_apply, hcomp, map_smul]
    rfl

lemma lieDerivIdeal_apply {I : LieIdeal R L} (s : CodimOneSplitting I) {n : ℕ}
    (β : cochain R I M n) (v : Fin n → I) :
    lieDerivIdeal M s n β v =
      ⁅s.X, β v⁆ -
        ∑ i : Fin n,
          β (Function.update v i ⟨⁅s.X, (v i : L)⁆, I.lie_mem (v i).property⟩) := by
  simp only [lieDerivIdeal, LinearMap.coe_mk, AddHom.coe_mk, AlternatingMap.compLinearMap_apply,
    lieDeriv_apply]
  congr 1
  · congr 1; congr 1; funext i; exact s.projI_coe_mem (v i)
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; funext j
    by_cases hji : j = i
    · subst j
      change s.projI (Function.update (I.incl ∘ v) i ⁅s.X, (v i : L)⁆ i) = _
      rw [Function.update_self, Function.update_self]
      exact s.projI_coe_mem ⟨⁅s.X, (v i : L)⁆, I.lie_mem (v i).property⟩
    · change s.projI (Function.update (I.incl ∘ v) i ⁅s.X, (v i : L)⁆ j) = _
      rw [Function.update_of_ne hji, Function.update_of_ne hji]
      exact s.projI_coe_mem (v j)

lemma res_lieDeriv_wedgePhi {I : LieIdeal R L} (s : CodimOneSplitting I) {n : ℕ}
    (β : cochain R I M n) :
    (lieDeriv s.X (wedgePhi M s n β)).compLinearMap I.incl.toLinearMap = 0 := by
  ext v
  simp only [AlternatingMap.compLinearMap_apply, lieDeriv_apply, zero_apply]
  have h1 : wedgePhi M s n β (I.incl.toLinearMap ∘ v) = 0 := by
    simp only [wedgePhi_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by
      change (-1 : ℤ) ^ j.val • s.φ (v j : L) • _ = 0
      rw [s.φ_coe_mem (v j), zero_smul, smul_zero]
  have h2 : ∀ i : Fin (n + 1),
      wedgePhi M s n β (Function.update (I.incl.toLinearMap ∘ v) i ⁅s.X, (v i : L)⁆) = 0 :=
    fun i ↦ by
      simp only [wedgePhi_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hφ :
          s.φ (Function.update (I.incl.toLinearMap ∘ v) i ⁅s.X, (v i : L)⁆ j) = 0 := by
        by_cases hji : j = i
        · subst j; rw [Function.update_self]; exact s.φ_bracket_mem s.X (v i)
        · rw [Function.update_of_ne hji]; exact s.φ_coe_mem (v j)
      change (-1 : ℤ) ^ j.val •
        s.φ (Function.update (I.incl.toLinearMap ∘ v) i ⁅s.X, (v i : L)⁆ j) • _ = 0
      rw [hφ, zero_smul, smul_zero]
  change ⁅s.X, wedgePhi M s n β (I.incl.toLinearMap ∘ v)⁆ -
      ∑ i,
        wedgePhi M s n β (Function.update (I.incl.toLinearMap ∘ v) i ⁅s.X, (v i : L)⁆) = 0
  rw [h1, lie_zero, Finset.sum_eq_zero fun i _ ↦ h2 i, sub_self]

lemma res_interiorProduct_X_ceDifferential_wedgePhi {I : LieIdeal R L}
    (s : CodimOneSplitting I) (n : ℕ) (β : cochain R I M n) :
    (interiorProduct s.X (ceDifferential R L M (n + 1) (wedgePhi M s n β))).compLinearMap
        I.incl.toLinearMap =
      - ceDifferential R I M n β := by
  have hcart := interiorProduct_ceDifferential_succ R L M n s.X (wedgePhi M s n β)
  have heq : interiorProduct s.X (ceDifferential R L M (n + 1) (wedgePhi M s n β)) =
      lieDeriv s.X (wedgePhi M s n β) -
        ceDifferential R L M n (interiorProduct s.X (wedgePhi M s n β)) := by
    rw [← hcart]; abel
  rw [heq, interiorProduct_X_wedgePhi]
  have hsub : ∀ α₁ α₂ : cochain R L M (n + 1),
      (α₁ - α₂).compLinearMap I.incl.toLinearMap =
        α₁.compLinearMap I.incl.toLinearMap - α₂.compLinearMap I.incl.toLinearMap :=
    fun _ _ ↦ by ext v; rfl
  rw [hsub, res_lieDeriv_wedgePhi, zero_sub, res_ceDifferential]
  congr 1; congr 1; ext v; exact congrArg β (funext fun i ↦ s.projI_coe_mem (v i))

lemma ceDifferential_wedgePhi {I : LieIdeal R L} (s : CodimOneSplitting I) (n : ℕ)
    (β : cochain R I M n) :
    ceDifferential R L M (n + 1) (wedgePhi M s n β) =
      wedgePhi M s (n + 1) (- ceDifferential R I M n β) := by
  have h := cochain_decomp M s (n + 1) (ceDifferential R L M (n + 1) (wedgePhi M s n β))
  rw [res_interiorProduct_X_ceDifferential_wedgePhi, res_ceDifferential,
    wedgePhi_comp_incl, map_zero,
    show (0 : cochain R I M (n + 2)).compLinearMap s.projI = 0 from by ext u; rfl,
    add_zero] at h
  exact h

lemma lieDerivIdeal_ceDifferential {I : LieIdeal R L} (s : CodimOneSplitting I) (n : ℕ)
    (β : cochain R I M n) :
    lieDerivIdeal M s (n + 1) (ceDifferential R I M n β) =
      ceDifferential R I M n (lieDerivIdeal M s n β) := by
  have h1 : (lieDeriv s.X (ceDifferential R L M n (β.compLinearMap s.projI))).compLinearMap
        I.incl.toLinearMap =
      lieDerivIdeal M s (n + 1) (ceDifferential R I M n β) := by
    have hd := cochain_decomp M s n (ceDifferential R L M n (β.compLinearMap s.projI))
    have hres_d : (ceDifferential R L M n (β.compLinearMap s.projI)).compLinearMap
          I.incl.toLinearMap = ceDifferential R I M n β := by
      rw [res_ceDifferential]
      congr 1; ext v; exact congrArg β (funext fun i ↦ s.projI_coe_mem (v i))
    rw [hd, hres_d, map_add]
    have hsub : ∀ α₁ α₂ : cochain R L M (n + 1),
        (α₁ + α₂).compLinearMap I.incl.toLinearMap =
          α₁.compLinearMap I.incl.toLinearMap + α₂.compLinearMap I.incl.toLinearMap :=
      fun _ _ ↦ by ext v; rfl
    rw [hsub, res_lieDeriv_wedgePhi, zero_add]
    rfl
  rw [← h1, lieDeriv_ceDifferential R L M n s.X (β.compLinearMap s.projI), res_ceDifferential]
  rfl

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
      cases n with
      | zero => simp
      | succ m =>
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun α ↦ ?_
        change (-ceDifferential R I M (m + 1)) ((-ceDifferential R I M m) α) = 0
        simp only [LinearMap.neg_apply, map_neg, neg_neg]
        exact LinearMap.congr_fun (ceDifferential_comp_ceDifferential R I M m) α)

@[simp]
lemma shiftedIdealComplex_d_zero (I : LieIdeal R L) :
    (shiftedIdealComplex M I).d 0 1 = 0 := by
  dsimp only [shiftedIdealComplex]
  exact CochainComplex.of_d _ _ 0

@[simp]
lemma shiftedIdealComplex_d_succ (I : LieIdeal R L) (n : ℕ) :
    (shiftedIdealComplex M I).d (n + 1) (n + 2) = ModuleCat.ofHom (-ceDifferential R I M n) := by
  dsimp only [shiftedIdealComplex]
  exact CochainComplex.of_d _ _ (n + 1)

open CategoryTheory in
/-- The inclusion `φ ∧ - : C^{n-1}(I, M) → C^n(L, M)` in the Dixmier short exact sequence. -/
def dixmierIncl {I : LieIdeal R L} (s : CodimOneSplitting I) :
    shiftedIdealComplex M I ⟶ ceCochainComplex R L M where
  f n := match n with
    | 0 => 0
    | m + 1 => (ModuleCat.ofHom (wedgePhi M s m) :
        (shiftedIdealComplex M I).X (m + 1) ⟶ (ceCochainComplex R L M).X (m + 1))
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    subst hij
    cases i with
    | zero =>
      rw [show (shiftedIdealComplex M I).d 0 (0 + 1) = 0 from shiftedIdealComplex_d_zero M I]
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun _ ↦ ?_
      change ((ceCochainComplex R L M).d 0 1).hom (0 : (ceCochainComplex R L M).X 0) =
        (wedgePhi M s 0) (0 : cochain R I M 0)
      rw [map_zero, map_zero]
      rfl
    | succ n =>
      rw [show n + 1 + 1 = n + 2 from rfl, shiftedIdealComplex_d_succ, ceCochainComplex_d]
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun β ↦ ?_
      dsimp only
      change ceDifferential R L M (n + 1) (wedgePhi M s n β) =
        wedgePhi M s (n + 1) (-ceDifferential R I M n β)
      exact ceDifferential_wedgePhi M s n β

/-- Restriction `res : C^n(L, M) → C^n(I, M)` in the Dixmier short exact sequence. -/
def dixmierRes (I : LieIdeal R L) :
    ceCochainComplex R L M ⟶ ceCochainComplex R I M where
  f n := ModuleCat.ofHom
    { toFun := fun α ↦ α.compLinearMap I.incl.toLinearMap
      map_add' := fun _ _ ↦ by ext v; rfl
      map_smul' := fun _ _ ↦ by ext v; rfl }
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    subst hij
    rw [ceCochainComplex_d, ceCochainComplex_d]
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun α ↦ ?_
    change ceDifferential R I M i (α.compLinearMap I.incl.toLinearMap) =
      (ceDifferential R L M i α).compLinearMap I.incl.toLinearMap
    exact (res_ceDifferential M i α).symm

/-- The Dixmier short exact sequence of cochain complexes:
`0 → C•(I, M)[-1] → C•(L, M) → C•(I, M) → 0`. -/
def dixmierShortComplex {I : LieIdeal R L} (s : CodimOneSplitting I) :
    CategoryTheory.ShortComplex (CochainComplex (ModuleCat.{v} R) ℕ) :=
  CategoryTheory.ShortComplex.mk (dixmierIncl M s) (dixmierRes M I) (by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
    cases n with
    | zero => simp [dixmierIncl]
    | succ m =>
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun β ↦ ?_
      exact wedgePhi_comp_incl M s β)

/-- Exactness of the Dixmier short exact sequence of cochain complexes. -/
theorem dixmierShortExact {I : LieIdeal R L} (s : CodimOneSplitting I) :
    (dixmierShortComplex M s).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  cases n with
  | zero =>
    refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
    · intro α
      constructor
      · intro hα
        let α₀ : cochain R L M 0 := α
        have hα' : α₀.compLinearMap I.incl.toLinearMap = 0 := hα
        refine ⟨PUnit.unit, ?_⟩
        change (0 : cochain R L M 0) = α₀
        ext v
        have h' := congrFun (congrArg DFunLike.coe hα') (s.projI ∘ v)
        have hv : v = I.incl.toLinearMap ∘ s.projI ∘ v := Subsingleton.elim _ _
        rw [hv]
        exact h'.symm
      · rintro ⟨x, hx⟩
        change (α : cochain R L M 0).compLinearMap I.incl.toLinearMap = 0
        have hα0 : (α : cochain R L M 0) = 0 := hx.symm
        rw [hα0]
        ext v; rfl
    · intro (a : PUnit.{v + 1}) (b : PUnit.{v + 1}) _
      exact Subsingleton.elim a b
    · intro β
      let β₀ : cochain R I M 0 := β
      refine ⟨β₀.compLinearMap s.projI, ?_⟩
      change (β₀.compLinearMap s.projI).compLinearMap I.incl.toLinearMap = β₀
      ext v
      exact congrArg β₀ (Subsingleton.elim _ _)
  | succ m =>
    refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
    · intro α
      let α₀ : cochain R L M (m + 1) := α
      constructor
      · intro hα
        have hα' : α₀.compLinearMap I.incl.toLinearMap = 0 := hα
        refine ⟨(interiorProduct s.X α₀).compLinearMap I.incl.toLinearMap, ?_⟩
        have hd := cochain_decomp M s m α₀
        rw [hα', show (0 : cochain R I M (m + 1)).compLinearMap s.projI = 0 from
          by ext u; rfl, add_zero] at hd
        exact hd.symm
      · rintro ⟨β, rfl⟩
        exact wedgePhi_comp_incl M s β
    · intro β₁ β₂ hβ
      let b₁ : cochain R I M m := β₁
      let b₂ : cochain R I M m := β₂
      have h1 : interiorProduct s.X (wedgePhi M s m b₁) =
          interiorProduct s.X (wedgePhi M s m b₂) := congrArg (interiorProduct s.X) hβ
      rw [interiorProduct_X_wedgePhi, interiorProduct_X_wedgePhi] at h1
      change b₁ = b₂
      ext v
      have h2 := congrFun (congrArg DFunLike.coe h1) (I.incl.toLinearMap ∘ v)
      change b₁ (s.projI ∘ I.incl.toLinearMap ∘ v) =
        b₂ (s.projI ∘ I.incl.toLinearMap ∘ v) at h2
      have hv : s.projI ∘ I.incl.toLinearMap ∘ v = v := funext fun i ↦ s.projI_coe_mem (v i)
      rw [hv] at h2
      exact h2
    · intro β
      let β₀ : cochain R I M (m + 1) := β
      refine ⟨β₀.compLinearMap s.projI, ?_⟩
      change (β₀.compLinearMap s.projI).compLinearMap I.incl.toLinearMap = β₀
      ext v
      exact congrArg β₀ (funext fun i ↦ s.projI_coe_mem (v i))

open CategoryTheory in
/-- Auxiliary degree-`0` quotient equivalence for `shiftedHomologyIsoZero`. -/
noncomputable def shiftedHomologyZeroEquiv (I : LieIdeal R L) :
    (LinearMap.ker ((shiftedIdealComplex M I).sc' 0 1 2).g.hom ⧸
        LinearMap.range ((shiftedIdealComplex M I).sc' 0 1 2).moduleCatToCycles) ≃ₗ[R]
      (LinearMap.ker ((ceCochainComplex R I M).sc' ((ComplexShape.up ℕ).prev 0) 0 1).g.hom ⧸
        LinearMap.range
          ((ceCochainComplex R I M).sc' ((ComplexShape.up ℕ).prev 0) 0 1).moduleCatToCycles) := by
  let S₁ := (shiftedIdealComplex M I).sc' 0 1 2
  let S₂ := (ceCochainComplex R I M).sc' ((ComplexShape.up ℕ).prev 0) 0 1
  have hker : LinearMap.ker S₁.g.hom = LinearMap.ker S₂.g.hom := by
    apply Submodule.ext
    intro α
    have hg₁ : S₁.g.hom α = -ceDifferential R I M 0 α := by
      change (((shiftedIdealComplex M I).d 1 2).hom) α = _
      rw [shiftedIdealComplex_d_succ]; rfl
    have hg₂ : S₂.g.hom α = ceDifferential R I M 0 α := by
      change (((ceCochainComplex R I M).d 0 1).hom) α = _
      rw [ceCochainComplex_d]; rfl
    change S₁.g.hom α = 0 ↔ S₂.g.hom α = 0
    rw [hg₁, hg₂]; exact neg_eq_zero
  have hr₁ : LinearMap.range S₁.moduleCatToCycles = ⊥ := by
    apply Submodule.ext; rintro ⟨α, _⟩
    simp only [LinearMap.mem_range, Submodule.mem_bot]
    constructor
    · rintro ⟨x, hx⟩; apply Subtype.ext
      have hf : S₁.f.hom x = 0 := by
        change (((shiftedIdealComplex M I).d 0 1).hom) x = 0
        rw [shiftedIdealComplex_d_zero]; rfl
      exact (congrArg Subtype.val hx).symm.trans hf
    · intro h0; exact ⟨0, by rw [map_zero]; exact h0.symm⟩
  have hr₂ : LinearMap.range S₂.moduleCatToCycles = ⊥ := by
    apply Submodule.ext; rintro ⟨α, _⟩
    simp only [LinearMap.mem_range, Submodule.mem_bot]
    constructor
    · rintro ⟨x, hx⟩; apply Subtype.ext
      have hf : S₂.f.hom x = 0 := by
        change (((ceCochainComplex R I M).d ((ComplexShape.up ℕ).prev 0) 0).hom) x = 0
        rw [(ceCochainComplex R I M).shape _ _
          (show ¬(ComplexShape.up ℕ).Rel ((ComplexShape.up ℕ).prev 0) 0 by simp)]
        rfl
      exact (congrArg Subtype.val hx).symm.trans hf
    · intro h0; exact ⟨0, by rw [map_zero]; exact h0.symm⟩
  let fwd : LinearMap.ker S₁.g.hom →ₗ[R] LinearMap.ker S₂.g.hom :=
    { toFun := fun x ↦ ⟨x.val, hker ▸ x.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let bwd : LinearMap.ker S₂.g.hom →ₗ[R] LinearMap.ker S₁.g.hom :=
    { toFun := fun x ↦ ⟨x.val, hker.symm ▸ x.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact
    { toFun := Submodule.liftQ _
        ((Submodule.mkQ (LinearMap.range S₂.moduleCatToCycles)).comp fwd) fun x hx ↦ by
          rw [hr₁, Submodule.mem_bot] at hx; subst hx; simp
      invFun := Submodule.liftQ _
        ((Submodule.mkQ (LinearMap.range S₁.moduleCatToCycles)).comp bwd) fun x hx ↦ by
          rw [hr₂, Submodule.mem_bot] at hx; subst hx; simp
      left_inv := fun x ↦ by induction x using Quotient.inductionOn; rfl
      right_inv := fun x ↦ by induction x using Quotient.inductionOn; rfl
      map_add' := fun x y ↦ by
        induction x using Quotient.inductionOn
        induction y using Quotient.inductionOn
        rfl
      map_smul' := fun r x ↦ by
        induction x using Quotient.inductionOn
        rfl }

open CategoryTheory in
/-- Auxiliary degree-`0` shift isomorphism `H^1(C^{\bullet - 1}(I, M)) ≅ H^0(I, M)`. -/
noncomputable def shiftedHomologyIsoZero (I : LieIdeal R L) :
    (shiftedIdealComplex M I).homology 1 ≅ ceCohomology R I M 0 :=
  ShortComplex.homologyMapIso
      ((shiftedIdealComplex M I).isoSc' 0 1 2 (by simp) (by simp)) ≪≫
    ((shiftedIdealComplex M I).sc' 0 1 2).moduleCatHomologyIso ≪≫
    (shiftedHomologyZeroEquiv M I).toModuleIso ≪≫
    ((ceCochainComplex R I M).sc'
      ((ComplexShape.up ℕ).prev 0) 0 1).moduleCatHomologyIso.symm ≪≫
    (ShortComplex.homologyMapIso
      ((ceCochainComplex R I M).isoSc' ((ComplexShape.up ℕ).prev 0) 0 1 rfl (by simp))).symm

open CategoryTheory in
/-- Auxiliary short-complex isomorphism for `shiftedHomologyIsoSucc`. -/
noncomputable def shiftedHomologySuccScIso (I : LieIdeal R L) (q : ℕ) :
    (shiftedIdealComplex M I).sc' (q + 1) (q + 2) (q + 3) ≅
      (ceCochainComplex R I M).sc' q (q + 1) (q + 2) :=
  ShortComplex.isoMk
    (LinearEquiv.neg R (M := cochain R I M q)).toModuleIso
    (Iso.refl (ModuleCat.of R (cochain R I M (q + 1))))
    (LinearEquiv.neg R (M := cochain R I M (q + 2))).toModuleIso
    (by
      change (LinearEquiv.neg R (M := cochain R I M q)).toModuleIso.hom ≫
          (ceCochainComplex R I M).d q (q + 1) =
        (shiftedIdealComplex M I).d (q + 1) (q + 2) ≫
          (Iso.refl (ModuleCat.of R (cochain R I M (q + 1)))).hom
      rw [shiftedIdealComplex_d_succ, ceCochainComplex_d]
      apply ModuleCat.hom_ext; refine LinearMap.ext fun α ↦ ?_
      change ceDifferential R I M q (-α) = -ceDifferential R I M q α
      exact map_neg _ _)
    (by
      change (Iso.refl (ModuleCat.of R (cochain R I M (q + 1)))).hom ≫
          (ceCochainComplex R I M).d (q + 1) (q + 2) =
        (shiftedIdealComplex M I).d (q + 2) (q + 3) ≫
          (LinearEquiv.neg R (M := cochain R I M (q + 2))).toModuleIso.hom
      rw [shiftedIdealComplex_d_succ, ceCochainComplex_d]
      apply ModuleCat.hom_ext; refine LinearMap.ext fun α ↦ ?_
      change ceDifferential R I M (q + 1) α = -(-ceDifferential R I M (q + 1) α)
      rw [neg_neg])

open CategoryTheory in
/-- Auxiliary positive-degree shift isomorphism
`H^{q+2}(C^{\bullet - 1}(I, M)) ≅ H^{q+1}(I, M)`. -/
noncomputable def shiftedHomologyIsoSucc (I : LieIdeal R L) (q : ℕ) :
    (shiftedIdealComplex M I).homology (q + 2) ≅ ceCohomology R I M (q + 1) :=
  ShortComplex.homologyMapIso
      ((shiftedIdealComplex M I).isoSc' (q + 1) (q + 2) (q + 3) (by simp) (by simp)) ≪≫
    ShortComplex.homologyMapIso (shiftedHomologySuccScIso M I q) ≪≫
    (ShortComplex.homologyMapIso
      ((ceCochainComplex R I M).isoSc' q (q + 1) (q + 2) (by simp) (by simp))).symm

open CategoryTheory in
/-- Degree-shift isomorphism `H^{p+1}(C^{\bullet - 1}(I, M)) ≅ H^p(I, M)`. -/
noncomputable def shiftedHomologyIso (I : LieIdeal R L) : ∀ p : ℕ,
    (shiftedIdealComplex M I).homology (p + 1) ≅ ceCohomology R I M p
  | 0 => shiftedHomologyIsoZero M I
  | q + 1 => shiftedHomologyIsoSucc M I q

/-- Cochain endomorphism of `C•(I, M)` induced by the derivation `ad_{s.X}` on `I` and the
action of `s.X` on `M`. -/
def lieDerivIdealMap {I : LieIdeal R L} (s : CodimOneSplitting I) :
    ceCochainComplex R I M ⟶ ceCochainComplex R I M where
  f n := ModuleCat.ofHom (lieDerivIdeal M s n)
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    subst hij
    rw [ceCochainComplex_d]
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun β ↦ ?_
    exact (lieDerivIdeal_ceDifferential M s i β).symm

open CategoryTheory in
/-- `shiftedHomologyIso` acts as the identity on cocycle representatives. -/
private lemma shiftedHomologyIso_hom_cyclesMk {I : LieIdeal R L} (p : ℕ)
    (β : cochain R I M p)
    (hβ₁ : (forget₂ (ModuleCat.{v} R) Ab).map
      ((shiftedIdealComplex M I).d (p + 1) (p + 2)) β = 0)
    (hβ₂ : (forget₂ (ModuleCat.{v} R) Ab).map
      ((ceCochainComplex R I M).d p (p + 1)) β = 0) :
    (forget₂ (ModuleCat.{v} R) Ab).map (shiftedHomologyIso M I p).hom
        ((forget₂ (ModuleCat.{v} R) Ab).map ((shiftedIdealComplex M I).homologyπ (p + 1))
          ((shiftedIdealComplex M I).cyclesMk β (p + 2) (by simp) hβ₁)) =
      (forget₂ (ModuleCat.{v} R) Ab).map ((ceCochainComplex R I M).homologyπ p)
        ((ceCochainComplex R I M).cyclesMk β (p + 1) (by simp) hβ₂) := by
  have hπnat : ∀ {A B : ShortComplex (ModuleCat.{v} R)} (φ : A ⟶ B) (x),
      (forget₂ (ModuleCat.{v} R) Ab).map (ShortComplex.homologyMap φ)
          ((forget₂ (ModuleCat.{v} R) Ab).map A.homologyπ x) =
        (forget₂ (ModuleCat.{v} R) Ab).map B.homologyπ
          ((forget₂ (ModuleCat.{v} R) Ab).map (ShortComplex.cyclesMap φ) x) :=
    fun φ x ↦ by
      have hc := ConcreteCategory.congr_hom ((forget₂ (ModuleCat.{v} R) Ab).congr_map
        (ShortComplex.homologyπ_naturality φ)) x
      simpa only [Functor.map_comp, ConcreteCategory.comp_apply] using hc
  have hi : ∀ {A B : ShortComplex (ModuleCat.{v} R)} (φ : A ⟶ B) (x),
      (forget₂ (ModuleCat.{v} R) Ab).map B.iCycles
          ((forget₂ (ModuleCat.{v} R) Ab).map (ShortComplex.cyclesMap φ) x) =
        (forget₂ (ModuleCat.{v} R) Ab).map φ.τ₂
          ((forget₂ (ModuleCat.{v} R) Ab).map A.iCycles x) := fun φ x ↦ by
    have hc := ConcreteCategory.congr_hom ((forget₂ (ModuleCat.{v} R) Ab).congr_map
      (ShortComplex.cyclesMap_i φ)) x
    simpa only [Functor.map_comp, ConcreteCategory.comp_apply] using hc
  cases p with
  | zero =>
    let S₁ := (shiftedIdealComplex M I).sc' 0 1 2
    let S₂ := (ceCochainComplex R I M).sc' ((ComplexShape.up ℕ).prev 0) 0 1
    have h1 : β ∈ LinearMap.ker S₁.g.hom := hβ₁
    have h2 : β ∈ LinearMap.ker S₂.g.hom := hβ₂
    change (forget₂ (ModuleCat.{v} R) Ab).map (shiftedHomologyIsoZero M I).hom _ = _
    simp only [shiftedHomologyIsoZero, Iso.trans_hom, ShortComplex.homologyMapIso_hom,
      Functor.map_comp, ConcreteCategory.comp_apply]
    have hiso1 : (forget₂ (ModuleCat.{v} R) Ab).map
          (ShortComplex.homologyMap
            ((shiftedIdealComplex M I).isoSc' 0 1 2 (by simp) (by simp)).hom)
          ((forget₂ (ModuleCat.{v} R) Ab).map ((shiftedIdealComplex M I).homologyπ 1)
            ((shiftedIdealComplex M I).cyclesMk β 2 (by simp) hβ₁)) =
        (forget₂ (ModuleCat.{v} R) Ab).map S₁.homologyπ (S₁.cyclesMk β h1) := by
      refine (hπnat ((shiftedIdealComplex M I).isoSc' 0 1 2 (by simp) (by simp)).hom
        ((shiftedIdealComplex M I).cyclesMk β 2 (by simp) hβ₁)).trans ?_
      congr 1
      apply (ModuleCat.mono_iff_injective S₁.iCycles).mp inferInstance
      have hc := hi ((shiftedIdealComplex M I).isoSc' 0 1 2 (by simp) (by simp)).hom
        ((shiftedIdealComplex M I).cyclesMk β 2 (by simp) hβ₁)
      exact hc.trans (by
        have h1' : (forget₂ (ModuleCat.{v} R) Ab).map ((shiftedIdealComplex M I).iCycles 1)
            ((shiftedIdealComplex M I).cyclesMk (i := 1) β 2 (by simp) hβ₁) = β :=
          (shiftedIdealComplex M I).i_cyclesMk (i := 1) β 2 (by simp) hβ₁
        exact (congrArg _ h1').trans (S₁.i_cyclesMk β h1).symm)
    have hiso2 : (forget₂ (ModuleCat.{v} R) Ab).map
          (ShortComplex.homologyMap
            ((ceCochainComplex R I M).isoSc' ((ComplexShape.up ℕ).prev 0) 0 1 rfl (by simp)).inv)
          ((forget₂ (ModuleCat.{v} R) Ab).map S₂.homologyπ (S₂.cyclesMk β h2)) =
        (forget₂ (ModuleCat.{v} R) Ab).map ((ceCochainComplex R I M).homologyπ 0)
          ((ceCochainComplex R I M).cyclesMk β 1 (by simp) hβ₂) := by
      refine (hπnat
        ((ceCochainComplex R I M).isoSc' ((ComplexShape.up ℕ).prev 0) 0 1 rfl (by simp)).inv
        (S₂.cyclesMk β h2)).trans ?_
      congr 1
      apply (ModuleCat.mono_iff_injective ((ceCochainComplex R I M).iCycles 0)).mp inferInstance
      have hc := hi
        ((ceCochainComplex R I M).isoSc' ((ComplexShape.up ℕ).prev 0) 0 1 rfl (by simp)).inv
        (S₂.cyclesMk β h2)
      exact hc.trans (by
        change (forget₂ (ModuleCat.{v} R) Ab).map
            ((ceCochainComplex R I M).isoSc'
              ((ComplexShape.up ℕ).prev 0) 0 1 rfl (by simp)).inv.τ₂
            (S₂.iCycles (S₂.cyclesMk β h2)) =
          ((ceCochainComplex R I M).iCycles 0)
            ((ceCochainComplex R I M).cyclesMk β 1 (by simp) hβ₂)
        exact (congrArg _ (S₂.i_cyclesMk β h2)).trans
          ((ceCochainComplex R I M).i_cyclesMk β 1 (by simp) hβ₂).symm)
    rw [hiso1]
    have hπ₁ : (forget₂ (ModuleCat.{v} R) Ab).map S₁.moduleCatHomologyIso.hom
          ((forget₂ (ModuleCat.{v} R) Ab).map S₁.homologyπ (S₁.cyclesMk β h1)) =
        Submodule.Quotient.mk ⟨β, h1⟩ := by
      have hc := ConcreteCategory.congr_hom ((forget₂ (ModuleCat.{v} R) Ab).congr_map
        S₁.π_moduleCatCyclesIso_hom) (S₁.cyclesMk β h1)
      simp only [Functor.map_comp, ConcreteCategory.comp_apply] at hc
      have hk : S₁.moduleCatCyclesIso.hom (S₁.cyclesMk β h1) = ⟨β, h1⟩ := by
        apply Subtype.ext
        have hhi := ConcreteCategory.congr_hom S₁.moduleCatCyclesIso_hom_i (S₁.cyclesMk β h1)
        exact hhi.trans (S₁.i_cyclesMk β h1)
      exact hc.trans (congrArg (fun t ↦
        (forget₂ (ModuleCat.{v} R) Ab).map S₁.moduleCatLeftHomologyData.π t) hk)
    have hπ₂ : (forget₂ (ModuleCat.{v} R) Ab).map S₂.moduleCatHomologyIso.inv
          (Submodule.Quotient.mk ⟨β, h2⟩) =
        (forget₂ (ModuleCat.{v} R) Ab).map S₂.homologyπ (S₂.cyclesMk β h2) := by
      have hc := ConcreteCategory.congr_hom ((forget₂ (ModuleCat.{v} R) Ab).congr_map
        S₂.moduleCatCyclesIso_inv_π) ⟨β, h2⟩
      simp only [Functor.map_comp, ConcreteCategory.comp_apply] at hc
      have hcy : S₂.moduleCatCyclesIso.inv ⟨β, h2⟩ = S₂.cyclesMk β h2 := by
        apply (ModuleCat.mono_iff_injective S₂.iCycles).mp inferInstance
        have hhi := ConcreteCategory.congr_hom S₂.moduleCatCyclesIso_inv_iCycles ⟨β, h2⟩
        exact hhi.trans (S₂.i_cyclesMk β h2).symm
      exact hc.symm.trans (congrArg (fun t ↦
        (forget₂ (ModuleCat.{v} R) Ab).map S₂.homologyπ t) hcy)
    rw [hπ₁]
    change (forget₂ (ModuleCat.{v} R) Ab).map _
        ((forget₂ (ModuleCat.{v} R) Ab).map S₂.moduleCatHomologyIso.inv
          (Submodule.Quotient.mk ⟨β, h2⟩)) = _
    rw [hπ₂]
    exact hiso2
  | succ q =>
    let ψ₁ := ((shiftedIdealComplex M I).isoSc' (q + 1) (q + 2) (q + 3) (by simp) (by simp)).hom
    let ψ₂ := (shiftedHomologySuccScIso M I q).hom
    let ψ₃ := ((ceCochainComplex R I M).isoSc' q (q + 1) (q + 2) (by simp) (by simp)).inv
    let z₀ := (shiftedIdealComplex M I).cyclesMk (i := q + 2) β (q + 3) (by simp) hβ₁
    change (forget₂ (ModuleCat.{v} R) Ab).map (shiftedHomologyIsoSucc M I q).hom _ = _
    simp only [shiftedHomologyIsoSucc, Iso.trans_hom, ShortComplex.homologyMapIso_hom,
      Functor.map_comp, ConcreteCategory.comp_apply]
    refine (congrArg (fun t ↦ (forget₂ (ModuleCat.{v} R) Ab).map
        (ShortComplex.homologyMap ψ₃) ((forget₂ (ModuleCat.{v} R) Ab).map
          (ShortComplex.homologyMap ψ₂) t)) (hπnat ψ₁ z₀)).trans ?_
    refine (congrArg (fun t ↦ (forget₂ (ModuleCat.{v} R) Ab).map
        (ShortComplex.homologyMap ψ₃) t) (hπnat ψ₂ _)).trans ?_
    refine (hπnat ψ₃ _).trans ?_
    congr 1
    apply (ModuleCat.mono_iff_injective ((ceCochainComplex R I M).iCycles (q + 1))).mp inferInstance
    change (forget₂ (ModuleCat.{v} R) Ab).map ((ceCochainComplex R I M).iCycles (q + 1)) _ = _
    refine (hi ψ₃ _).trans ?_
    refine (congrArg ((forget₂ (ModuleCat.{v} R) Ab).map ψ₃.τ₂) (hi ψ₂ _)).trans ?_
    refine (congrArg ((forget₂ (ModuleCat.{v} R) Ab).map ψ₃.τ₂)
      (congrArg ((forget₂ (ModuleCat.{v} R) Ab).map ψ₂.τ₂) (hi ψ₁ z₀))).trans ?_
    have hz₀ :
        (forget₂ (ModuleCat.{v} R) Ab).map ((shiftedIdealComplex M I).iCycles (q + 2)) z₀ =
        β := (shiftedIdealComplex M I).i_cyclesMk (i := q + 2) β (q + 3) (by simp) hβ₁
    have hz₂ : (forget₂ (ModuleCat.{v} R) Ab).map ((ceCochainComplex R I M).iCycles (q + 1))
        ((ceCochainComplex R I M).cyclesMk (i := q + 1) β (q + 2) (by simp) hβ₂) = β :=
      (ceCochainComplex R I M).i_cyclesMk (i := q + 1) β (q + 2) (by simp) hβ₂
    change (forget₂ (ModuleCat.{v} R) Ab).map ψ₃.τ₂
        ((forget₂ (ModuleCat.{v} R) Ab).map ψ₂.τ₂
          ((forget₂ (ModuleCat.{v} R) Ab).map ψ₁.τ₂
            ((forget₂ (ModuleCat.{v} R) Ab).map
              ((shiftedIdealComplex M I).iCycles (q + 2)) z₀))) =
      (forget₂ (ModuleCat.{v} R) Ab).map ((ceCochainComplex R I M).iCycles (q + 1))
        ((ceCochainComplex R I M).cyclesMk (i := q + 1) β (q + 2) (by simp) hβ₂)
    rw [hz₀, hz₂]
    rfl

open CategoryTheory in
/-- The Dixmier connecting homomorphism `H^p(I, M) → H^p(I, M)` agrees with the Lie derivative
`L_{s.X}` induced by the complementary element `s.X`. -/
theorem dixmier_connecting_eq_lieDeriv {I : LieIdeal R L} (s : CodimOneSplitting I) (p : ℕ) :
    (dixmierShortExact M s).δ p (p + 1) rfl ≫ (shiftedHomologyIso M I p).hom =
      HomologicalComplex.homologyMap (lieDerivIdealMap M s) p := by
  apply (cancel_epi ((ceCochainComplex R I M).homologyπ p)).mp
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun z ↦ ?_
  let β : cochain R I M p := (ceCochainComplex R I M).iCycles p z
  have hβ : ceDifferential R I M p β = 0 := by
    have hz := congrArg (fun f ↦ f.hom z) ((ceCochainComplex R I M).iCycles_d p (p + 1))
    rw [ceCochainComplex_d] at hz
    exact hz
  let x₂ : cochain R L M p := β.compLinearMap s.projI
  let x₁ : cochain R I M p := lieDerivIdeal M s p β
  have hx₂ : (dixmierRes M I).f p x₂ = β := by
    change x₂.compLinearMap I.incl.toLinearMap = β
    ext v
    exact congrArg β (funext fun i ↦ s.projI_coe_mem (v i))
  have hx₁ : (dixmierIncl M s).f (p + 1) x₁ = ceDifferential R L M p x₂ := by
    have hd := cochain_decomp M s p (ceDifferential R L M p x₂)
    have hres_d : (ceDifferential R L M p x₂).compLinearMap I.incl.toLinearMap = 0 := by
      rw [res_ceDifferential]
      have : x₂.compLinearMap I.incl.toLinearMap = β := hx₂
      rw [this, hβ]
    rw [hres_d, show (0 : cochain R I M (p + 1)).compLinearMap s.projI = 0 from
      by ext u; rfl, add_zero] at hd
    have hι : (interiorProduct s.X (ceDifferential R L M p x₂)).compLinearMap
          I.incl.toLinearMap = x₁ := by
      cases p with
      | zero =>
        rw [interiorProduct_ceDifferential_zero]
        rfl
      | succ m =>
        have hcart := interiorProduct_ceDifferential_succ R L M m s.X x₂
        have hιx₂ : interiorProduct s.X x₂ = 0 := by
          ext u; exact β.map_coord_zero 0 (by simp [s.projI_X])
        rw [hιx₂, map_zero, add_zero] at hcart
        rw [hcart]
        rfl
    rw [hι] at hd
    exact hd.symm
  have hβ' :
      (forget₂ (ModuleCat.{v} R) Ab).map ((ceCochainComplex R I M).d p (p + 1)) β = 0 := by
    rw [ceCochainComplex_d]; exact hβ
  have hx₂' : (forget₂ (ModuleCat.{v} R) Ab).map ((dixmierShortComplex M s).g.f p) x₂ = β :=
    hx₂
  have hx₁' : (forget₂ (ModuleCat.{v} R) Ab).map ((dixmierShortComplex M s).f.f (p + 1)) x₁ =
      (forget₂ (ModuleCat.{v} R) Ab).map ((dixmierShortComplex M s).X₂.d p (p + 1)) x₂ := by
    change (dixmierIncl M s).f (p + 1) x₁ =
      (forget₂ (ModuleCat.{v} R) Ab).map ((ceCochainComplex R L M).d p (p + 1)) x₂
    rw [ceCochainComplex_d]; exact hx₁
  have hδ := (dixmierShortExact M s).δ_apply p (p + 1) (by simp)
    β hβ' x₂ hx₂' x₁ hx₁' (p + 2) (by simp)
  have hcycles : (ceCochainComplex R I M).cyclesMk β (p + 1) (by simp) hβ' = z := by
    apply (ModuleCat.mono_iff_injective ((ceCochainComplex R I M).iCycles p)).mp inferInstance
    exact (ceCochainComplex R I M).i_cyclesMk β (p + 1) (by simp) hβ'
  have hx₁_d :
      (forget₂ (ModuleCat.{v} R) Ab).map ((ceCochainComplex R I M).d p (p + 1)) x₁ = 0 := by
    have : ceDifferential R I M p x₁ = 0 := by
      change ceDifferential R I M p (lieDerivIdeal M s p β) = 0
      rw [← lieDerivIdeal_ceDifferential M s p β, hβ, map_zero]
    rw [ceCochainComplex_d]; exact this
  have hLHS : ((forget₂ (ModuleCat.{v} R) Ab).map
        ((ceCochainComplex R I M).homologyπ p ≫
          (dixmierShortExact M s).δ p (p + 1) rfl ≫ (shiftedHomologyIso M I p).hom)) z =
      (forget₂ (ModuleCat.{v} R) Ab).map ((ceCochainComplex R I M).homologyπ p)
        ((ceCochainComplex R I M).cyclesMk x₁ (p + 1) (by simp) hx₁_d) := by
    rw [← hcycles]
    simp only [Functor.map_comp, ConcreteCategory.comp_apply]
    change (forget₂ (ModuleCat.{v} R) Ab).map (shiftedHomologyIso M I p).hom
        ((forget₂ (ModuleCat.{v} R) Ab).map ((dixmierShortExact M s).δ p (p + 1) rfl)
          ((forget₂ (ModuleCat.{v} R) Ab).map ((dixmierShortComplex M s).X₃.homologyπ p)
            ((dixmierShortComplex M s).X₃.cyclesMk β (p + 1) (by simp) hβ'))) = _
    rw [hδ]
    exact shiftedHomologyIso_hom_cyclesMk M p x₁ _ hx₁_d
  have hRHS : ((forget₂ (ModuleCat.{v} R) Ab).map
        ((ceCochainComplex R I M).homologyπ p ≫
          HomologicalComplex.homologyMap (lieDerivIdealMap M s) p)) z =
      (forget₂ (ModuleCat.{v} R) Ab).map ((ceCochainComplex R I M).homologyπ p)
        ((ceCochainComplex R I M).cyclesMk x₁ (p + 1) (by simp) hx₁_d) := by
    rw [HomologicalComplex.homologyπ_naturality]
    simp only [Functor.map_comp, ConcreteCategory.comp_apply]
    congr 1
    apply (ModuleCat.mono_iff_injective ((ceCochainComplex R I M).iCycles p)).mp inferInstance
    have hc := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (lieDerivIdealMap M s) p) z
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hc
    exact hc.trans ((ceCochainComplex R I M).i_cyclesMk x₁ (p + 1) (by simp) hx₁_d).symm
  exact hLHS.trans hRHS.symm

end Dixmier

end LieModule.Cohomology
