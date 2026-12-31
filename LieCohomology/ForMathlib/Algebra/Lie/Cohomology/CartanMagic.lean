/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.Homotopy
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

universe u v w

namespace LieModule.Cohomology

section Helpers

variable {R : Type u} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]
  {M : Type w} [AddCommGroup M] [Module R M]

/-- Two positive-degree cochains are equal if all their contractions `interiorProduct x` agree. -/
theorem cochain_ext_interiorProduct {n : ℕ} {α β : cochain R L M (n + 1)}
    (h : ∀ x : L, interiorProduct x α = interiorProduct x β) : α = β := by
  ext v
  have h' := congrFun (congrArg DFunLike.coe (h (v 0))) (Fin.tail v)
  simp only [interiorProduct_apply] at h'
  have hcons : Matrix.vecCons (v 0) (Fin.tail v) = v := Fin.cons_self_tail v
  simpa only [hcons] using h'

omit [LieRing L] [LieAlgebra R L] in
/-- Removing entry `k.succ` from `Matrix.vecCons x v` keeps `x` at position `0`. -/
private lemma removeNth_succ_cons {n : ℕ} (k : Fin (n + 1)) (x : L) (v : Fin (n + 1) → L) :
    k.succ.removeNth (Matrix.vecCons x v) = Matrix.vecCons x (k.removeNth v) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [Fin.removeNth_apply]
  | succ j => simp [Fin.removeNth_apply, Fin.succ_succAbove_succ]

/-- Moving an element at position `0` right past `k` entries in an alternating map introduces
sign `(-1)^k`. -/
private lemma alternating_vecCons_removeNth {n : ℕ} (α : L [⋀^Fin (n + 1)]→ₗ[R] M)
    (v : Fin (n + 1) → L) (k : Fin (n + 1)) (z : L) :
    α (Matrix.vecCons z (k.removeNth v)) =
      (-1 : ℤ) ^ k.val • α (Function.update v k z) := by
  have heq : Function.update v k z = fun i : Fin (n + 1) ↦
      if i.val < 0 then Matrix.vecCons z (k.removeNth v) i
      else if hi : i.val < 0 + k.val then Matrix.vecCons z (k.removeNth v) ⟨i.val + 1, by omega⟩
      else if i.val = 0 + k.val then Matrix.vecCons z (k.removeNth v) ⟨0, by omega⟩
      else Matrix.vecCons z (k.removeNth v) i := by
    funext i
    simp only [Function.update_apply, Nat.not_lt_zero, zero_add, ↓reduceIte]
    by_cases hlt : i.val < k.val
    · have hne : i ≠ k := fun h ↦ by subst h; omega
      simp only [hlt, hne, ↓reduceIte, ↓reduceDIte]
      change v i = Matrix.vecCons z (k.removeNth v) (⟨i.val, by omega⟩ : Fin n).succ
      simp only [Matrix.cons_val_succ, Fin.removeNth_apply]
      congr 1
      rw [Fin.succAbove_of_castSucc_lt k ⟨i.val, by omega⟩ (by
        change i.val < k.val; exact hlt)]
      rfl
    · by_cases heq' : i.val = k.val
      · have hik : i = k := Fin.ext heq'
        subst hik
        simp only [lt_self_iff_false, ↓reduceIte, ↓reduceDIte]
        rfl
      · have hne : i ≠ k := fun h ↦ by subst h; omega
        simp only [hlt, heq', hne, ↓reduceIte, ↓reduceDIte]
        cases i using Fin.cases with
        | zero =>
          simp at hlt heq'
          omega
        | succ j =>
          simp only [Matrix.cons_val_succ, Fin.removeNth_apply]
          congr 1
          rw [Fin.succAbove_of_le_castSucc k j (by
            simp only [Fin.le_def, Fin.val_castSucc]
            simp only [Fin.val_succ] at hlt heq'
            omega)]
  rw [heq, alternating_moveRight α (Matrix.vecCons z (k.removeNth v)) 0 k.val (by omega),
    smul_smul, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _), one_smul]

end Helpers

section CartanMagic

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
variable (M : Type w) [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- Degree-`0` Cartan magic formula: `ι_x (d_0 α) = L_x α`. -/
theorem interiorProduct_ceDifferential_zero (x : L) (α : cochain R L M 0) :
    interiorProduct x (ceDifferential R L M 0 α) = lieDeriv x α := by
  ext v
  simp only [interiorProduct_apply, ceDifferential_zero_apply, Matrix.cons_val_zero,
    lieDeriv_apply, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  congr 1
  exact congrArg α (Subsingleton.elim _ _)

/-- Cartan magic formula in positive degree: `ι_x (d_{n+1} α) + d_n (ι_x α) = L_x α`. -/
theorem interiorProduct_ceDifferential_succ (n : ℕ) (x : L) (α : cochain R L M (n + 1)) :
    interiorProduct x (ceDifferential R L M (n + 1) α) +
      ceDifferential R L M n (interiorProduct x α) = lieDeriv x α := by
  ext v
  simp only [add_apply, interiorProduct_apply, ceDifferential_succ_apply, lieDeriv_apply]
  -- Split first sum of `d_{n+1} α (vecCons x v)` into `i = 0` and `i = k.succ`
  have h1 :
      ∑ i : Fin (n + 2),
          (-1 : ℤ) ^ i.val • ⁅Matrix.vecCons x v i, α (i.removeNth (Matrix.vecCons x v))⁆ =
        ⁅x, α v⁆ -
        ∑ k : Fin (n + 1), (-1 : ℤ) ^ k.val • ⁅v k, α (Matrix.vecCons x (k.removeNth v))⁆ := by
    rw [Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · simp [Fin.removeNth_zero]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Matrix.cons_val_succ,
        removeNth_succ_cons]
  -- Split pair sum over `Fin (n + 2)` into `(0, k.succ)` and `(j.succ, k.succ)`
  let P := { p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2 }
  have h2split : ∀ (f : P → M),
      ∑ p : P, f p =
        (∑ k : Fin (n + 1), f ⟨(0, k.succ), Fin.succ_pos k⟩) +
        (∑ p : { p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2 },
          f ⟨(p.val.1.succ, p.val.2.succ), Fin.succ_lt_succ_iff.mpr p.property⟩) := by
    intro f
    have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : P ↦ p.val.1 = 0) f).symm
    rw [hpart]
    congr 1
    · refine Finset.sum_bij (fun p _ ↦ p.val.2.pred (by
        intro h0; have hlt := p.property; rw [h0] at hlt
        exact not_lt_of_ge (Fin.zero_le _) hlt)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        apply Subtype.ext; apply Prod.ext
        · simp [hp₁, hp₂]
        · have := congrArg Fin.succ heq
          simpa [Fin.succ_pred] using this
      · intro k _
        exact ⟨⟨(0, k.succ), Fin.succ_pos k⟩, by simp, by simp⟩
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        congr 1; apply Subtype.ext; apply Prod.ext
        · exact hp
        · simp [Fin.succ_pred]
    · refine Finset.sum_bij (fun p hp ↦
        ⟨(p.val.1.pred (Finset.mem_filter.mp hp).2,
          p.val.2.pred (by
            intro h0; have := p.property; rw [h0] at this
            exact not_lt_of_ge (Fin.zero_le _) this)), by
          rw [← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred]; exact p.property⟩)
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1' : p₁.val.1.pred (Finset.mem_filter.mp hp₁).2 =
            p₂.val.1.pred (Finset.mem_filter.mp hp₂).2 :=
          congrArg (fun q ↦ q.val.1) heq
        have h2' : p₁.val.2.pred (by
            intro h0; have := p₁.property; rw [h0] at this
            exact not_lt_of_ge (Fin.zero_le _) this) =
            p₂.val.2.pred (by
            intro h0; have := p₂.property; rw [h0] at this
            exact not_lt_of_ge (Fin.zero_le _) this) :=
          congrArg (fun q ↦ q.val.2) heq
        apply Subtype.ext; apply Prod.ext
        · simpa [Fin.succ_pred] using congrArg Fin.succ h1'
        · simpa [Fin.succ_pred] using congrArg Fin.succ h2'
      · intro q _
        exact ⟨⟨(q.val.1.succ, q.val.2.succ), Fin.succ_lt_succ_iff.mpr q.property⟩,
          by simp [Fin.succ_ne_zero], by apply Subtype.ext; apply Prod.ext <;> simp⟩
      · intro p hp
        congr 1; apply Subtype.ext; apply Prod.ext <;> simp [Fin.succ_pred]
  rw [h1, h2split]
  -- Simplify `(0, k.succ)` sum to `- ∑ k, α (update v k ⁅x, v k⁆)`
  have h2a :
      ∑ k : Fin (n + 1),
          (-1 : ℤ) ^ ((0 : Fin (n + 2)).val + k.succ.val) •
            α (Matrix.vecCons ⁅Matrix.vecCons x v 0, Matrix.vecCons x v k.succ⁆
              (removeTwo 0 k.succ (Fin.succ_pos k) (Matrix.vecCons x v))) =
        - ∑ k : Fin (n + 1), α (Function.update v k ⁅x, v k⁆) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrm : removeTwo 0 k.succ (Fin.succ_pos k) (Matrix.vecCons x v) = k.removeNth v := by
      funext i
      simp only [removeTwo, Fin.removeNth_apply]
      have h0 : (⟨(0 : Fin (n + 2)).val,
          Nat.lt_of_lt_of_le (Fin.succ_pos k) (Nat.lt_succ_iff.mp k.succ.isLt)⟩ : Fin (n + 1)) =
          0 := rfl
      rw [h0, Fin.succAbove_zero]
      change Matrix.vecCons x v (k.succ.succAbove i.succ) = v (k.succAbove i)
      rw [Fin.succ_succAbove_succ]
      rfl
    have hpow : (-1 : ℤ) ^ ((0 : Fin (n + 2)).val + k.succ.val) * (-1 : ℤ) ^ k.val = -1 := by
      simp only [Fin.val_zero, zero_add, Fin.val_succ, ← pow_add]
      have hodd : Odd (k.val + 1 + k.val) := ⟨k.val, by omega⟩
      exact hodd.neg_one_pow
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, hrm,
      alternating_vecCons_removeNth, smul_smul, hpow, neg_one_smul]
  rw [h2a]
  -- Simplify `(j.succ, k.succ)` sum and cancel with `ceDifferential R L M n (interiorProduct x α)`
  cases n with
  | zero =>
    simp only [ceDifferential_zero_apply, interiorProduct_apply]
    have hempty : (Finset.univ : Finset { p : Fin 1 × Fin 1 // p.1 < p.2 }) = ∅ := by
      ext p
      simp only [Finset.mem_univ, Finset.notMem_empty, iff_false]
      intro _
      exact not_lt_of_ge (by rw [Fin.eq_zero p.val.1, Fin.eq_zero p.val.2]) p.property
    rw [hempty, Finset.sum_empty, add_zero, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    have hrm0 : (0 : Fin 1).removeNth v = Fin.elim0 := Subsingleton.elim _ _
    rw [hrm0]
    abel
  | succ m =>
    rw [ceDifferential_succ_apply]
    have h2b :
        ∑ p : { p : Fin (m + 2) × Fin (m + 2) // p.1 < p.2 },
            (-1 : ℤ) ^ (p.val.1.succ.val + p.val.2.succ.val) •
              α (Matrix.vecCons ⁅Matrix.vecCons x v p.val.1.succ, Matrix.vecCons x v p.val.2.succ⁆
                (removeTwo p.val.1.succ p.val.2.succ (Fin.succ_lt_succ_iff.mpr p.property)
                  (Matrix.vecCons x v))) =
          - ∑ p : { p : Fin (m + 2) × Fin (m + 2) // p.1 < p.2 },
            (-1 : ℤ) ^ (p.val.1.val + p.val.2.val) •
              α (Matrix.vecCons x
                (Matrix.vecCons ⁅v p.val.1, v p.val.2⁆
                  (removeTwo p.val.1 p.val.2 p.property v))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hrm : removeTwo p.val.1.succ p.val.2.succ (Fin.succ_lt_succ_iff.mpr p.property)
            (Matrix.vecCons x v) =
          Matrix.vecCons x (removeTwo p.val.1 p.val.2 p.property v) := by
        dsimp only [removeTwo]
        rw [removeNth_succ_cons]
        have hidx : (⟨p.val.1.succ.val,
            Nat.lt_of_lt_of_le (Fin.succ_lt_succ_iff.mpr p.property)
              (Nat.lt_succ_iff.mp p.val.2.succ.isLt)⟩ : Fin (m + 2)) =
            (⟨p.val.1.val,
              Nat.lt_of_lt_of_le p.property (Nat.lt_succ_iff.mp p.val.2.isLt)⟩ :
              Fin (m + 1)).succ := rfl
        rw [hidx, removeNth_succ_cons]
      have hsw : Matrix.vecCons ⁅v p.val.1, v p.val.2⁆
            (Matrix.vecCons x (removeTwo p.val.1 p.val.2 p.property v)) =
          (Matrix.vecCons x
            (Matrix.vecCons ⁅v p.val.1, v p.val.2⁆
              (removeTwo p.val.1 p.val.2 p.property v))) ∘ Equiv.swap 0 1 := by
        funext i
        cases i using Fin.cases with
        | zero => simp
        | succ j =>
          cases j using Fin.cases with
          | zero => simp
          | succ k =>
            have hne0 : k.succ.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero _
            have hne1 : k.succ.succ ≠ (1 : Fin (m + 2)) := by
              intro h; exact Fin.succ_ne_zero k (Fin.succ_injective _ h)
            simp [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
      have hpow : (-1 : ℤ) ^ (p.val.1.succ.val + p.val.2.succ.val) =
          (-1 : ℤ) ^ (p.val.1.val + p.val.2.val) := by
        have heq : p.val.1.succ.val + p.val.2.succ.val = p.val.1.val + p.val.2.val + 2 := by
          simp [Fin.val_succ]; omega
        rw [heq, pow_add]; norm_num
      simp only [Matrix.cons_val_succ, hrm, hsw, α.map_swap _ Fin.zero_ne_one, smul_neg, hpow]
    rw [h2b]
    simp only [interiorProduct_apply]
    abel

/-- Commutator between Lie derivative and interior product:
`L_x (ι_y α) - ι_y (L_x α) = ι_{[x, y]} α`. -/
theorem lieDeriv_comm_interiorProduct (n : ℕ) (x y : L) (α : cochain R L M (n + 1)) :
    lieDeriv x (interiorProduct y α) - interiorProduct y (lieDeriv x α) =
      interiorProduct ⁅x, y⁆ α := by
  ext v
  simp only [sub_apply, lieDeriv_apply, interiorProduct_apply,
    Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  have hcons0 : Function.update (Matrix.vecCons y v) 0 ⁅x, y⁆ = Matrix.vecCons ⁅x, y⁆ v := by
    ext i; cases i using Fin.cases <;> simp
  have hconss : ∀ i : Fin n,
      Function.update (Matrix.vecCons y v) i.succ ⁅x, v i⁆ =
        Matrix.vecCons y (Function.update v i ⁅x, v i⁆) := by
    intro i; ext j
    cases j using Fin.cases with
    | zero => simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
    | succ k => simp [Function.update_apply]
  simp only [hcons0, hconss]
  abel

/-- Lie derivatives form a representation of `L` on cochains:
`L_{⁅x, y⁆} α = L_x (L_y α) - L_y (L_x α)`. -/
theorem lieDeriv_lie : ∀ (n : ℕ) (x y : L) (α : cochain R L M n),
    lieDeriv ⁅x, y⁆ α = lieDeriv x (lieDeriv y α) - lieDeriv y (lieDeriv x α)
  | 0, x, y, α => by
    ext v
    simp [lieDeriv_apply, lie_lie]
  | n + 1, x, y, α => by
    apply cochain_ext_interiorProduct
    intro z
    have hcomm : ∀ (a b : L) (β : cochain R L M (n + 1)),
        interiorProduct b (lieDeriv a β) =
          lieDeriv a (interiorProduct b β) - interiorProduct ⁅a, b⁆ β := fun a b β ↦ by
      rw [← lieDeriv_comm_interiorProduct R L M n a b β]
      abel
    have hsub : ∀ a b : L, interiorProduct (a - b) α =
        interiorProduct a α - interiorProduct b α := fun a b ↦ by
      ext v
      simp only [interiorProduct_apply, sub_apply]
      rw [sub_eq_add_neg, α.map_vecCons_add, ← neg_one_smul R b, α.map_vecCons_smul,
        neg_one_smul]
      abel
    rw [map_sub, hcomm ⁅x, y⁆ z α, hcomm x z (lieDeriv y α), hcomm y z (lieDeriv x α),
      hcomm y z α, hcomm x z α, map_sub, map_sub,
      hcomm x ⁅y, z⁆ α, hcomm y ⁅x, z⁆ α,
      lieDeriv_lie n x y (interiorProduct z α), lie_lie, hsub]
    abel

/-- Lie derivatives commute with the Chevalley–Eilenberg differential. -/
theorem lieDeriv_ceDifferential : ∀ (n : ℕ) (x : L) (α : cochain R L M n),
    lieDeriv x (ceDifferential R L M n α) = ceDifferential R L M n (lieDeriv x α)
  | 0, x, α => by
    ext v
    simp only [lieDeriv_apply, ceDifferential_zero_apply,
      Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    change ⁅x, ⁅v 0, α Fin.elim0⁆⁆ - ∑ i : Fin 1, ⁅Function.update v i ⁅x, v i⁆ 0, α Fin.elim0⁆ =
      ⁅v 0, ⁅x, α Fin.elim0⁆⁆
    rw [Fin.sum_univ_one, Function.update_self, lie_lie]
    abel
  | n + 1, x, α => by
    apply cochain_ext_interiorProduct
    intro y
    have hcomm : ∀ (a b : L) (k : ℕ) (β : cochain R L M (k + 1)),
        interiorProduct b (lieDeriv a β) =
          lieDeriv a (interiorProduct b β) - interiorProduct ⁅a, b⁆ β := fun a b k β ↦ by
      rw [← lieDeriv_comm_interiorProduct R L M k a b β]
      abel
    have hcart : ∀ (a : L) (k : ℕ) (β : cochain R L M (k + 1)),
        interiorProduct a (ceDifferential R L M (k + 1) β) =
          lieDeriv a β - ceDifferential R L M k (interiorProduct a β) := fun a k β ↦ by
      rw [← interiorProduct_ceDifferential_succ R L M k a β]
      abel
    rw [hcomm, hcart, hcart, map_sub, lieDeriv_ceDifferential n x (interiorProduct y α),
      lieDeriv_lie R L M (n + 1) x y α, hcart y n (lieDeriv x α), hcomm x y n α, map_sub]
    abel

/-- The Chevalley–Eilenberg differential squares to zero: `d_{n+1} ∘ d_n = 0`. -/
theorem ceDifferential_comp_ceDifferential : ∀ n : ℕ,
    ceDifferential R L M (n + 1) ∘ₗ ceDifferential R L M n = 0
  | 0 => by
    refine LinearMap.ext fun α ↦ ?_
    apply cochain_ext_interiorProduct
    intro x
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero]
    have hcart := interiorProduct_ceDifferential_succ R L M 0 x (ceDifferential R L M 0 α)
    rw [interiorProduct_ceDifferential_zero R L M x α,
      lieDeriv_ceDifferential R L M 0 x α] at hcart
    exact add_right_cancel (hcart.trans (zero_add _).symm)
  | n + 1 => by
    refine LinearMap.ext fun α ↦ ?_
    apply cochain_ext_interiorProduct
    intro x
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero]
    have hcart := interiorProduct_ceDifferential_succ R L M (n + 1) x
      (ceDifferential R L M (n + 1) α)
    have hih := LinearMap.congr_fun (ceDifferential_comp_ceDifferential n) (interiorProduct x α)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hih
    have hsub := interiorProduct_ceDifferential_succ R L M n x α
    have heq : ceDifferential R L M (n + 1) (interiorProduct x (ceDifferential R L M (n + 1) α)) =
        ceDifferential R L M (n + 1) (lieDeriv x α) := by
      have : interiorProduct x (ceDifferential R L M (n + 1) α) =
          lieDeriv x α - ceDifferential R L M n (interiorProduct x α) := by
        rw [← hsub]; abel
      rw [this, map_sub, hih, sub_zero]
    rw [heq, ← lieDeriv_ceDifferential R L M (n + 1) x α] at hcart
    exact add_right_cancel (hcart.trans (zero_add _).symm)

end CartanMagic

section CochainComplex

open CategoryTheory

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
variable (M : Type v) [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- The Chevalley–Eilenberg cochain complex in `ModuleCat R`. -/
def ceCochainComplex : CochainComplex (ModuleCat.{v} R) ℕ :=
  CochainComplex.of
    (fun n ↦ ModuleCat.of R (cochain R L M n))
    (fun n ↦ ModuleCat.ofHom (ceDifferential R L M n))
    (fun n ↦ ModuleCat.hom_ext (ceDifferential_comp_ceDifferential R L M n))

/-- The degree-`n` differential of `ceCochainComplex` is `ceDifferential R L M n`. -/
@[simp]
lemma ceCochainComplex_d (n : ℕ) :
    (ceCochainComplex R L M).d n (n + 1) = ModuleCat.ofHom (ceDifferential R L M n) := by
  dsimp only [ceCochainComplex]
  exact CochainComplex.of_d _ _ n

/-- The `n`-th Chevalley–Eilenberg cohomology module `H^n(L, M)`. -/
noncomputable def ceCohomology (n : ℕ) : ModuleCat.{v} R :=
  (ceCochainComplex R L M).homology n

/-- The `lieDeriv x` endomorphism of the Chevalley–Eilenberg cochain complex. -/
def lieDerivCochainMap (x : L) : ceCochainComplex R L M ⟶ ceCochainComplex R L M :=
  { f := fun n ↦ ModuleCat.ofHom (lieDeriv (R := R) (L := L) (M := M) (n := n) x)
    comm' := fun i j hij ↦ by
      simp only [ComplexShape.up_Rel] at hij
      subst hij
      rw [ceCochainComplex_d]
      exact ModuleCat.hom_ext (LinearMap.ext fun α ↦
        (lieDeriv_ceDifferential R L M i x α).symm) }

/-- The induced Lie derivative action of `L` on `H^n(L, M)` is trivial. -/
theorem lieDeriv_homology_eq_zero (n : ℕ) (x : L) :
    HomologicalComplex.homologyMap (lieDerivCochainMap R L M x) n = 0 := by
  let h : Homotopy (lieDerivCochainMap R L M x) 0 :=
    { hom := fun i j ↦
        if hij : j + 1 = i then
          ((ceCochainComplex R L M).XIsoOfEq hij.symm).hom ≫
            ModuleCat.ofHom (interiorProduct (R := R) (L := L) (M := M) (n := j) x)
        else 0
      zero := fun i j hrel ↦ by
        have hne : j + 1 ≠ i := fun heq ↦ hrel heq
        simp [hne]
      comm := fun i ↦ by
        cases i with
        | zero =>
          rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel 0 1 by simp), prevD_eq_zero _ _ (by simp)]
          rw [ceCochainComplex_d]
          simp only [lieDerivCochainMap, HomologicalComplex.zero_f_apply, ↓reduceDIte,
            HomologicalComplex.XIsoOfEq_rfl, CategoryTheory.Iso.refl_hom, add_zero]
          exact ModuleCat.hom_ext (LinearMap.ext fun α ↦
            (interiorProduct_ceDifferential_zero R L M x α).symm)
        | succ k =>
          rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel (k + 1) (k + 2) by simp),
            prevD_eq _ (show (ComplexShape.up ℕ).Rel k (k + 1) by simp)]
          rw [ceCochainComplex_d, ceCochainComplex_d]
          simp only [lieDerivCochainMap, HomologicalComplex.zero_f_apply, ↓reduceDIte,
            HomologicalComplex.XIsoOfEq_rfl, CategoryTheory.Iso.refl_hom, add_zero]
          exact ModuleCat.hom_ext (LinearMap.ext fun α ↦
            (interiorProduct_ceDifferential_succ R L M k x α).symm) }
  rw [h.homologyMap_eq n, HomologicalComplex.homologyMap_zero]

/-- Contravariant functoriality: a Lie algebra homomorphism `f : L₁ →ₗ⁅R⁆ L₂` induces a
pullback cochain map `C•(L₂, M) → C•(L₁, M)`. -/
def pullbackHom {L₁ L₂ : Type v} [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L₂] [LieAlgebra R L₂] [LieRingModule L₂ M] [LieModule R L₂ M]
    (f : L₁ →ₗ⁅R⁆ L₂) :
    letI : LieRingModule L₁ M := LieRingModule.compLieHom M f
    haveI : LieModule R L₁ M := LieModule.compLieHom M f
    ceCochainComplex R L₂ M ⟶ ceCochainComplex R L₁ M :=
  letI : LieRingModule L₁ M := LieRingModule.compLieHom M f
  haveI : LieModule R L₁ M := LieModule.compLieHom M f
  { f := fun n ↦ ModuleCat.ofHom
      { toFun := fun α ↦ α.compLinearMap f.toLinearMap
        map_add' := fun _ _ ↦ by ext v; rfl
        map_smul' := fun _ _ ↦ by ext v; rfl }
    comm' := fun i j hij ↦ by
      simp only [ComplexShape.up_Rel] at hij
      subst hij
      dsimp [ceCochainComplex]
      rw [CochainComplex.of_d, CochainComplex.of_d]
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun α ↦ ?_
      ext v
      cases i with
      | zero =>
        change ⁅f (v 0), α (f ∘ Fin.elim0)⁆ = ⁅f (v 0), α Fin.elim0⁆
        congr 1
        exact congrArg α (Subsingleton.elim _ _)
      | succ m =>
        change ceDifferential R L₁ M (m + 1) (α.compLinearMap f.toLinearMap) v =
          (ceDifferential R L₂ M (m + 1) α) (f ∘ v)
        simp only [ceDifferential_succ_apply, AlternatingMap.compLinearMap_apply]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          change (-1 : ℤ) ^ k.val • ⁅f (v k), α (f ∘ k.removeNth v)⁆ =
            (-1 : ℤ) ^ k.val • ⁅f (v k), α (k.removeNth (f ∘ v))⁆
          rfl
        · refine Finset.sum_congr rfl fun p _ ↦ ?_
          congr 2
          ext k
          cases k using Fin.cases with
          | zero => exact f.map_lie (v p.val.1) (v p.val.2)
          | succ l => rfl }

end CochainComplex

end LieModule.Cohomology
