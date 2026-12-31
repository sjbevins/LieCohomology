/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Alternating.Curry

/-!
# Chevalley–Eilenberg cochains and differential

This file defines Chevalley–Eilenberg `n`-cochains of a Lie algebra `L` with coefficients in a Lie
module `M` for arbitrary degree `n : ℕ`, using the same namespace (`LieModule.Cohomology`) and sign
conventions as `Mathlib.Algebra.Lie.Cochain`.

## Main definitions

* `LieModule.Cohomology.cochain`: `L [⋀^Fin n]→ₗ[R] M`.
* `LieModule.Cohomology.interiorProduct`: contraction `ι_x` via
  `AlternatingMap.curryLeftLinearMap`.
* `LieModule.Cohomology.lieDeriv`: Lie derivative `L_x` on `n`-cochains.
* `LieModule.Cohomology.ceDifferential`: Chevalley–Eilenberg coboundary `d_n`.
-/

@[expose] public section

universe u v w

namespace LieModule.Cohomology

/-- Helper removing two indices `i < j` from a tuple `v : Fin (n + 2) → L`. -/
def removeTwo {L : Type v} {n : ℕ} (i j : Fin (n + 2)) (hij : i < j)
    (v : Fin (n + 2) → L) : Fin n → L :=
  Fin.removeNth ⟨i.val, Nat.lt_of_lt_of_le hij (Nat.lt_succ_iff.mp j.isLt)⟩ (j.removeNth v)

section Basic

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
variable (M : Type w) [AddCommGroup M] [Module R M]

/-- Chevalley–Eilenberg `n`-cochains of `L` with coefficients in `M`. -/
abbrev cochain (n : ℕ) : Type (max v w) := L [⋀^Fin n]→ₗ[R] M

variable {R L M}

/-- Interior product (contraction) `ι_x : C^{n+1}(L, M) →ₗ[R] C^n(L, M)`. -/
def interiorProduct {n : ℕ} (x : L) : cochain R L M (n + 1) →ₗ[R] cochain R L M n :=
  (LinearMap.applyₗ x).comp AlternatingMap.curryLeftLinearMap

@[simp]
lemma interiorProduct_apply {n : ℕ} (x : L) (α : cochain R L M (n + 1)) (v : Fin n → L) :
    interiorProduct x α v = α (Matrix.vecCons x v) :=
  rfl

/-- Applying `interiorProduct x` twice gives zero. -/
@[simp]
lemma interiorProduct_interiorProduct {n : ℕ} (x : L) (α : cochain R L M (n + 2)) :
    interiorProduct x (interiorProduct x α) = 0 := by
  -- Hint: `AlternatingMap.curryLeft_same`
  sorry

variable [LieRingModule L M] [LieModule R L M]

/-- The Lie derivative `L_x : C^n(L, M) →ₗ[R] C^n(L, M)` defined by
`(L_x α)(v) = ⁅x, α v⁆ - ∑ i, α (Function.update v i ⁅x, v i⁆)`. -/
def lieDeriv {n : ℕ} (x : L) : cochain R L M n →ₗ[R] cochain R L M n where
  toFun α :=
    { toFun := fun v ↦ ⁅x, α v⁆ - ∑ i : Fin n, α (Function.update v i ⁅x, v i⁆)
      map_update_add' := by
        -- Hint: expand `Function.update`, split the sum into `k = i` and `k ≠ i`, and use
        -- `α.map_update_add` plus `lie_add`.
        sorry
      map_update_smul' := by
        -- Hint: analogous to `map_update_add'`, using `α.map_update_smul` and `lie_smul`.
        sorry
      map_eq_zero_of_eq' := by
        -- Hint: if `v a = v b` with `a ≠ b`, the `⁅x, α v⁆` term vanishes by `α.map_eq_zero_of_eq`.
        -- Every term `k ∉ {a, b}` also vanishes. Pair terms `k = a` and `k = b` and swap
        -- `a, b` using `α.map_swap`!
        sorry }
  map_add' α β := by
    -- Hint: `ext v; simp [lie_add, Finset.sum_add_distrib]; abel`
    sorry
  map_smul' r α := by
    -- Hint: `ext v; simp [lie_smul, Finset.smul_sum, smul_sub]`
    sorry

omit [LieModule R L M] in
@[simp]
lemma lieDeriv_apply {n : ℕ} (x : L) (α : cochain R L M n) (v : Fin n → L) :
    lieDeriv x α v = ⁅x, α v⁆ - ∑ i : Fin n, α (Function.update v i ⁅x, v i⁆) :=
  rfl

/-- For a trivial module, the first term of `lieDeriv` drops out. -/
lemma lieDeriv_apply_of_isTrivial [LieModule.IsTrivial L M] {n : ℕ} (x : L)
    (α : cochain R L M n) (v : Fin n → L) :
    lieDeriv x α v = - ∑ i : Fin n, α (Function.update v i ⁅x, v i⁆) := by
  -- Hint: `simp [trivial_lie_zero]`
  sorry

variable (R L M)

/-- The Chevalley–Eilenberg coboundary operator `d_n : C^n(L, M) →ₗ[R] C^{n+1}(L, M)`,
pattern-matched on `n = 0` vs `n + 1` to avoid `Fin (n - 1)` casts. Its signs match
`d₁₂` and `d₂₃` in `Mathlib.Algebra.Lie.Cochain`. -/
def ceDifferential : ∀ n : ℕ, cochain R L M n →ₗ[R] cochain R L M (n + 1)
  | 0 =>
    { toFun := fun α ↦
        { toFun := fun v ↦ ⁅v 0, α Fin.elim0⁆
          map_update_add' := by
            -- Hint: `Fin 1` has only `0`; rewrite `Fin.eq_zero` and use `add_lie`.
            sorry
          map_update_smul' := by
            -- Hint: analogous, using `smul_lie`.
            sorry
          map_eq_zero_of_eq' := fun _ i j _ hij ↦
            (hij (by rw [Fin.eq_zero i, Fin.eq_zero j])).elim }
      map_add' := by sorry
      map_smul' := by sorry }
  | n + 1 =>
    { toFun := fun α ↦
        { toFun := fun v ↦
            (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • ⁅v i, α (i.removeNth v)⁆) +
            ∑ p : { p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2 },
              (-1 : ℤ) ^ (p.1.1.val + p.1.2.val) •
                α (Matrix.vecCons ⁅v p.1.1, v p.1.2⁆ (removeTwo p.1.1 p.1.2 p.2 v))
          map_update_add' := by
            -- Hint: multilinearity in slot `k` using `add_lie`, `lie_add`, and `α.map_update_add`
            -- (for slots containing `k`). Consider pulling out a helper lemma for each sum.
            sorry
          map_update_smul' := by
            -- Hint: analogous to `map_update_add'`.
            sorry
          map_eq_zero_of_eq' := by
            -- Hint: assume `v a = v b` with `a < b` (wlog by symmetry). Cancel pairs in both sums
            -- using `α.map_swap` and `lie_skew`/`lie_self`.
            sorry }
      map_add' := by sorry
      map_smul' := by sorry }

@[simp]
lemma ceDifferential_zero_apply (α : cochain R L M 0) (v : Fin 1 → L) :
    ceDifferential R L M 0 α v = ⁅v 0, α Fin.elim0⁆ := by
  -- Hint: `rfl`
  sorry

lemma ceDifferential_succ_apply (n : ℕ) (α : cochain R L M (n + 1)) (v : Fin (n + 2) → L) :
    ceDifferential R L M (n + 1) α v =
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • ⁅v i, α (i.removeNth v)⁆) +
      ∑ p : { p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2 },
        (-1 : ℤ) ^ (p.1.1.val + p.1.2.val) •
          α (Matrix.vecCons ⁅v p.1.1, v p.1.2⁆ (removeTwo p.1.1 p.1.2 p.2 v)) := by
  -- Hint: `rfl`
  sorry

/-- For a trivial module, the first sum in `ceDifferential (n + 1)` vanishes. -/
lemma ceDifferential_succ_apply_of_isTrivial [LieModule.IsTrivial L M] (n : ℕ)
    (α : cochain R L M (n + 1)) (v : Fin (n + 2) → L) :
    ceDifferential R L M (n + 1) α v =
      ∑ p : { p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2 },
        (-1 : ℤ) ^ (p.1.1.val + p.1.2.val) •
          α (Matrix.vecCons ⁅v p.1.1, v p.1.2⁆ (removeTwo p.1.1 p.1.2 p.2 v)) := by
  -- Hint: `simp [ceDifferential_succ_apply, trivial_lie_zero]`
  sorry

end Basic

end LieModule.Cohomology
