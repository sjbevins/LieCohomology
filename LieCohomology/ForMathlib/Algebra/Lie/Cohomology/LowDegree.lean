/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.Basic
public import Mathlib.Algebra.Lie.Cochain

/-!
# Low-degree comparison with `Mathlib.Algebra.Lie.Cochain`

Relates the general Chevalley–Eilenberg cochains `cochain R L M n` and differential
`ceDifferential` in degrees `0`, `1`, and `2` to Mathlib's `oneCochain`, `twoCochain`, `d₁₂`,
and `d₂₃`.

## Main definitions

* `LieModule.Cohomology.cochainZeroEquiv`: `cochain R L M 0 ≃ₗ[R] M`.
* `LieModule.Cohomology.cochainOneEquiv`: `cochain R L M 1 ≃ₗ[R] oneCochain R L M`.
* `LieModule.Cohomology.cochainTwoEquiv`: `cochain R L M 2 ≃ₗ[R] twoCochain R L M`.
* `LieModule.Cohomology.cochainTwoEquiv_ceDifferential_one`: `ceDifferential 1` matches `d₁₂`.
* `LieModule.Cohomology.ceDifferential_two_eq_d₂₃`: `ceDifferential 2` matches `d₂₃`.
-/

@[expose] public section

universe u v w

namespace LieModule.Cohomology

section LowDegree

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
variable (M : Type w) [AddCommGroup M] [Module R M]

/-- Equivalence between degree-`0` cochains and `M`. -/
def cochainZeroEquiv : cochain R L M 0 ≃ₗ[R] M where
  toFun α := α Fin.elim0
  invFun m :=
    { toFun := fun _ ↦ m
      map_update_add' := fun _ i _ _ ↦ i.elim0
      map_update_smul' := fun _ i _ _ ↦ i.elim0
      map_eq_zero_of_eq' := fun _ i _ _ _ ↦ i.elim0 }
  left_inv α := by
    ext v
    exact congrArg α (Subsingleton.elim _ _)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Equivalence between degree-`1` cochains and `LieModule.Cohomology.oneCochain`. -/
def cochainOneEquiv : cochain R L M 1 ≃ₗ[R] oneCochain R L M where
  toFun α :=
    { toFun := fun x ↦ α ![x]
      map_add' := fun x y ↦ α.map_vecCons_add ![] x y
      map_smul' := fun r x ↦ α.map_vecCons_smul ![] r x }
  invFun f :=
    { toFun := fun v ↦ f (v 0)
      map_update_add' := fun v i x y ↦ by
        rw [Fin.eq_zero i]
        simp [Function.update_self]
      map_update_smul' := fun v i r x ↦ by
        rw [Fin.eq_zero i]
        simp [Function.update_self]
      map_eq_zero_of_eq' := fun _ i j _ hij ↦
        (hij (by rw [Fin.eq_zero i, Fin.eq_zero j])).elim }
  left_inv α := by
    ext v
    change α ![v 0] = α v
    congr 1
    ext i
    rw [Fin.eq_zero i]
    rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- Equivalence between degree-`2` cochains and `LieModule.Cohomology.twoCochain`. -/
def cochainTwoEquiv : cochain R L M 2 ≃ₗ[R] twoCochain R L M where
  toFun α :=
    { val :=
        { toFun := fun x ↦
            { toFun := fun y ↦ α ![x, y]
              map_add' := fun y z ↦ by
                have hupd : ∀ w : L, Function.update ![x, (0 : L)] (1 : Fin 2) w = ![x, w] := by
                  intro w; ext i; fin_cases i <;> simp
                simpa [hupd] using α.map_update_add ![x, 0] (1 : Fin 2) y z
              map_smul' := fun r y ↦ by
                have hupd : ∀ w : L, Function.update ![x, (0 : L)] (1 : Fin 2) w = ![x, w] := by
                  intro w; ext i; fin_cases i <;> simp
                simpa [hupd] using α.map_update_smul ![x, 0] (1 : Fin 2) r y }
          map_add' := fun x y ↦ by
            ext z
            exact α.map_vecCons_add ![z] x y
          map_smul' := fun r x ↦ by
            ext z
            exact α.map_vecCons_smul ![z] r x }
      property := fun x ↦ α.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl Fin.zero_ne_one }
  invFun a :=
    { toFun := fun v ↦ a (v 0) (v 1)
      map_update_add' := fun v i x y ↦ by
        fin_cases i <;> simp [Function.update_self, Function.update_of_ne]
      map_update_smul' := fun v i r x ↦ by
        fin_cases i <;> simp [Function.update_self, Function.update_of_ne]
      map_eq_zero_of_eq' := fun v i j hv hij ↦ by
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact hv ▸ a.property (v 0)
        · exact hv.symm ▸ a.property (v 1)
        · exact (hij rfl).elim }
  left_inv α := by
    ext v
    change α ![v 0, v 1] = α v
    congr 1
    ext i
    fin_cases i <;> rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

variable [LieRingModule L M] [LieModule R L M]

/-- `ceDifferential 1` agrees with `LieModule.Cohomology.d₁₂` under `cochainOneEquiv` and
`cochainTwoEquiv`. -/
theorem cochainTwoEquiv_ceDifferential_one (f : oneCochain R L M) :
    cochainTwoEquiv R L M (ceDifferential R L M 1 ((cochainOneEquiv R L M).symm f)) =
      d₁₂ R L M f := by
  apply Subtype.ext
  ext x y
  change ceDifferential R L M 1 ((cochainOneEquiv R L M).symm f) ![x, y] =
    ⁅x, f y⁆ - ⁅y, f x⁆ - f ⁅x, y⁆
  rw [ceDifferential_succ_apply]
  have hpairs : (Finset.univ : Finset { p : Fin 2 × Fin 2 // p.1 < p.2 }) =
      {⟨(0, 1), by decide⟩} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    rcases p with ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · rfl
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
  rw [Fin.sum_univ_two, hpairs, Finset.sum_singleton]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_add, neg_one_smul, cochainOneEquiv, LinearEquiv.coe_symm_mk, AlternatingMap.coe_mk,
    MultilinearMap.coe_mk, Fin.removeNth_apply, Matrix.cons_val_fin_one]
  simp only [Fin.succAbove_zero, Fin.succ_zero_eq_one,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  have hs10 : (1 : Fin 2).succAbove 0 = 0 := rfl
  rw [hs10, Matrix.cons_val_zero]
  abel

/-- `ceDifferential 2` agrees with `LieModule.Cohomology.d₂₃` under `cochainTwoEquiv`. -/
theorem ceDifferential_two_eq_d₂₃ (a : twoCochain R L M) (x y z : L) :
    ceDifferential R L M 2 ((cochainTwoEquiv R L M).symm a) ![x, y, z] =
      d₂₃ R L M a x y z := by
  rw [ceDifferential_succ_apply, d₂₃_apply]
  have hpairs : (Finset.univ : Finset { p : Fin 3 × Fin 3 // p.1 < p.2 }) =
      {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases p with ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · left; rfl
    · right; left; rfl
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · right; right; rfl
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
  rw [Fin.sum_univ_three, hpairs]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hsymm : ∀ u : Fin 2 → L, (cochainTwoEquiv R L M).symm a u = a (u 0) (u 1) := fun _ ↦ rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_one_smul,
    Nat.reduceAdd, Even.neg_one_pow (by decide : Even 2),
    Odd.neg_one_pow (by decide : Odd 3),
    hsymm, removeTwo, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  dsimp [Fin.removeNth]
  have h3 : (1 : Fin 3).succAbove (0 : Fin 2) = 0 := rfl
  have h4 : (1 : Fin 3).succAbove (1 : Fin 2) = 2 := rfl
  have h5 : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := rfl
  have h6 : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := rfl
  have h8 : (1 : Fin 2).succAbove (0 : Fin 1) = 0 := rfl
  simp only [h3, h4, h5, h6, h8,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  abel

end LowDegree

end LieModule.Cohomology
