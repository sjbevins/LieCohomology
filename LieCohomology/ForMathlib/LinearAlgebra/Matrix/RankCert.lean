/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Kernel-checked matrix rank certificates

Provides a lightweight, zero-extra-axiom certificate lemma proving `D.rank = r` from a rank-`r`
factorization `D = L * R` and a full-rank witness `U * D * V = 1`.
-/

@[expose] public section

namespace Matrix

/-- Zero-extra-axiom kernel-checked rank certificate:
if `D = L * R` (with inner dimension `r`) and `U * D * V = 1` (size `r × r`), then `D.rank = r`. -/
theorem rank_eq_of_cert {m n k : Type*} [Fintype m] [Fintype n] [Field k]
    (D : Matrix m n k) (r : ℕ)
    (L : Matrix m (Fin r) k) (R : Matrix (Fin r) n k) (hLR : D = L * R)
    (U : Matrix (Fin r) m k) (V : Matrix n (Fin r) k) (hUDV : U * D * V = 1) :
    D.rank = r := by
  refine le_antisymm ?_ ?_
  · rw [hLR]
    exact (Matrix.rank_mul_le_left L R).trans (by simpa using Matrix.rank_le_card_width L)
  · calc
      r = (1 : Matrix (Fin r) (Fin r) k).rank := by simp
      _ = (U * D * V).rank := by rw [hUDV]
      _ ≤ (U * D).rank := Matrix.rank_mul_le_left (U * D) V
      _ ≤ D.rank := Matrix.rank_mul_le_right U D

end Matrix
