/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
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

section TupleHelpers

private lemma succAbove_val {m : ℕ} (p : Fin (m + 1)) (k : Fin m) :
    (p.succAbove k).val = if k.val < p.val then k.val else k.val + 1 := by
  unfold Fin.succAbove
  by_cases h : k.castSucc < p
  · rw [ite_eq_left h, ite_eq_left (by simpa [Fin.lt_def] using h)]; rfl
  · rw [ite_eq_right h, ite_eq_right (by simpa [Fin.lt_def] using h)]; rfl

private def predOfNe {m : ℕ} (c a : Fin (m + 1)) (h : a ≠ c) : Fin m :=
  if hlt : a.val < c.val then ⟨a.val, by omega⟩ else ⟨a.val - 1, by omega⟩

private lemma succAbove_predOfNe {m : ℕ} (c a : Fin (m + 1)) (h : a ≠ c) :
    c.succAbove (predOfNe c a h) = a := by
  ext
  rw [succAbove_val]
  unfold predOfNe
  have hne : a.val ≠ c.val := fun hv ↦ h (Fin.ext hv)
  by_cases hlt : a.val < c.val
  · rw [dite_eq_left hlt, ite_eq_left hlt]
  · rw [dite_eq_right hlt, ite_eq_right (by change ¬a.val - 1 < c.val; omega)]
    change a.val - 1 + 1 = a.val
    omega

private lemma predOfNe_val_of_lt {m : ℕ} {c a : Fin (m + 1)} (h : a < c) :
    (predOfNe c a (ne_of_lt h)).val = a.val := by
  have hlt : a.val < c.val := Fin.lt_def.mp h
  unfold predOfNe
  rw [dite_eq_left hlt]

private lemma predOfNe_val_of_gt {m : ℕ} {c a : Fin (m + 1)} (h : c < a) :
    (predOfNe c a (ne_of_gt h)).val = a.val - 1 := by
  have hn : ¬a.val < c.val := not_lt.mpr (Fin.lt_def.mp h).le
  unfold predOfNe
  rw [dite_eq_right hn]

/-- Moving entry `i` right past `d` positions multiplies an alternating map by `(-1)^d`. -/
lemma alternating_moveRight {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L]
    [Module R L] {M : Type w} [AddCommGroup M] [Module R M] {m : ℕ}
    (α : L [⋀^Fin m]→ₗ[R] M) (w : Fin m → L) (i : ℕ) :
    ∀ (d : ℕ) (h : i + d < m),
      α (fun k ↦
        if k.val < i then w k
        else if hk : k.val < i + d then w ⟨k.val + 1, by omega⟩
        else if k.val = i + d then w ⟨i, by omega⟩
        else w k) = (-1 : ℤ) ^ d • α w
  | 0, h => by
    simp only [Nat.add_zero, pow_zero, one_smul]
    congr 1
    funext k
    by_cases h1 : k.val < i
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1, dite_eq_right h1]
      by_cases h2 : k.val = i
      · rw [ite_eq_left h2]
        exact congrArg w (Fin.ext h2.symm)
      · rw [ite_eq_right h2]
  | d + 1, h => by
    let w' : Fin m → L := fun k ↦
      if k.val < i then w k
      else if hk : k.val < i + d then w ⟨k.val + 1, by omega⟩
      else if k.val = i + d then w ⟨i, by omega⟩
      else w k
    let p : Fin m := ⟨i + d, by omega⟩
    let q : Fin m := ⟨i + d + 1, h⟩
    have hpq : p ≠ q := fun heq ↦ by
      have := congrArg Fin.val heq; dsimp [p, q] at this; omega
    have hcomp : (fun k : Fin m ↦
        if k.val < i then w k
        else if hk : k.val < i + (d + 1) then w ⟨k.val + 1, by omega⟩
        else if k.val = i + (d + 1) then w ⟨i, by omega⟩
        else w k) = w' ∘ Equiv.swap p q := by
      funext k
      simp only [Function.comp_apply]
      by_cases hkp : k = p
      · subst hkp
        rw [Equiv.swap_apply_left]
        dsimp only [w', p, q]
        rw [ite_eq_right (by omega : ¬i + d < i),
          dite_eq_left (by omega : i + d < i + (d + 1)),
          ite_eq_right (by omega : ¬i + d + 1 < i),
          dite_eq_right (by omega : ¬i + d + 1 < i + d),
          ite_eq_right (by omega : i + d + 1 ≠ i + d)]
      · by_cases hkq : k = q
        · subst hkq
          rw [Equiv.swap_apply_right]
          dsimp only [w', p, q]
          rw [ite_eq_right (by omega : ¬i + d + 1 < i),
            dite_eq_right (by omega : ¬i + d + 1 < i + (d + 1)),
            ite_eq_left (by omega : i + d + 1 = i + (d + 1)),
            ite_eq_right (by omega : ¬i + d < i),
            dite_eq_right (by omega : ¬i + d < i + d),
            ite_eq_left rfl]
        · rw [Equiv.swap_apply_of_ne_of_ne hkp hkq]
          dsimp only [w']
          have hvp : k.val ≠ i + d := fun hv ↦ hkp (Fin.ext hv)
          have hvq : k.val ≠ i + d + 1 := fun hv ↦ hkq (Fin.ext hv)
          by_cases h1 : k.val < i
          · rw [ite_eq_left h1, ite_eq_left h1]
          · rw [ite_eq_right h1, ite_eq_right h1]
            by_cases h2 : k.val < i + d
            · rw [dite_eq_left (by omega : k.val < i + (d + 1)), dite_eq_left h2]
            · rw [dite_eq_right (by omega : ¬k.val < i + (d + 1)), dite_eq_right h2,
                ite_eq_right (by omega : k.val ≠ i + (d + 1)), ite_eq_right hvp]
    rw [hcomp, α.map_swap w' hpq, alternating_moveRight α w i d (by omega), pow_succ,
      mul_comm, mul_smul]
    simp

private lemma alternating_removeNth_eq_of_eq {R : Type u} [CommRing R] {L : Type v}
    [AddCommGroup L] [Module R L] {M : Type w} [AddCommGroup M] [Module R M] {n : ℕ}
    (α : L [⋀^Fin (n + 1)]→ₗ[R] M) (v : Fin (n + 2) → L) {a b : Fin (n + 2)}
    (hab : a < b) (hveq : v a = v b) :
    α (a.removeNth v) = (-1 : ℤ) ^ (b.val - a.val - 1) • α (b.removeNth v) := by
  have hd : a.val + (b.val - a.val - 1) < n + 1 := by omega
  have heq : a.removeNth v = fun k : Fin (n + 1) ↦
      if k.val < a.val then b.removeNth v k
      else if hk : k.val < a.val + (b.val - a.val - 1) then b.removeNth v ⟨k.val + 1, by omega⟩
      else if k.val = a.val + (b.val - a.val - 1) then b.removeNth v ⟨a.val, by omega⟩
      else b.removeNth v k := by
    funext k
    simp only [Fin.removeNth_apply]
    by_cases h1 : k.val < a.val
    · rw [ite_eq_left h1]
      congr 1; ext; rw [succAbove_val, succAbove_val, ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : k.val < a.val + (b.val - a.val - 1)
      · rw [dite_eq_left h2]
        congr 1; ext
        rw [succAbove_val, succAbove_val, ite_eq_right h1,
          ite_eq_left (by change k.val + 1 < b.val; omega)]
      · rw [dite_eq_right h2]
        by_cases h3 : k.val = a.val + (b.val - a.val - 1)
        · rw [ite_eq_left h3]
          have ha1 : a.succAbove k = b := by
            ext; rw [succAbove_val, ite_eq_right h1]; omega
          have hb1 : b.succAbove ⟨a.val, by omega⟩ = a := by
            ext; rw [succAbove_val, ite_eq_left (by change a.val < b.val; omega)]
          rw [ha1, hb1, hveq]
        · rw [ite_eq_right h3]
          congr 1; ext; rw [succAbove_val, succAbove_val, ite_eq_right h1, ite_eq_right (by omega)]
  rw [heq]
  exact alternating_moveRight α (b.removeNth v) a.val (b.val - a.val - 1) hd

private lemma removeTwo_update_ne {L : Type v} {n : ℕ} [DecidableEq (Fin (n + 2))]
    {i j k : Fin (n + 2)} (hij : i < j) (hki : k ≠ i) (hkj : k ≠ j)
    (v : Fin (n + 2) → L) (z : L) :
    let i₀ : Fin (n + 1) := ⟨i.val, Nat.lt_of_lt_of_le hij (Nat.lt_succ_iff.mp j.isLt)⟩
    let k₁ : Fin (n + 1) := predOfNe j k hkj
    let hk₁ : k₁ ≠ i₀ := fun heq ↦ hki (by
      have hi₀ : j.succAbove i₀ = i := by
        ext; rw [succAbove_val, ite_eq_left (Fin.lt_def.mp hij)]
      rw [← succAbove_predOfNe j k hkj, show predOfNe j k hkj = k₁ from rfl, heq, hi₀])
    removeTwo i j hij (Function.update v k z) =
      Function.update (removeTwo i j hij v) (predOfNe i₀ k₁ hk₁) z := by
  intro i₀ k₁ hk₁
  funext t
  change Function.update v k z (j.succAbove (i₀.succAbove t)) =
    Function.update (fun s ↦ v (j.succAbove (i₀.succAbove s))) (predOfNe i₀ k₁ hk₁) z t
  by_cases ht : t = predOfNe i₀ k₁ hk₁
  · subst ht
    rw [Function.update_self, succAbove_predOfNe i₀ k₁ hk₁, succAbove_predOfNe j k hkj,
      Function.update_self]
  · rw [Function.update_of_ne ht, Function.update_of_ne]
    intro heq
    apply ht
    apply i₀.succAbove_right_injective
    apply j.succAbove_right_injective
    rw [succAbove_predOfNe i₀ k₁ hk₁, succAbove_predOfNe j k hkj, heq]

private lemma removeTwo_update_left {L : Type v} {n : ℕ} [DecidableEq (Fin (n + 2))]
    {i j : Fin (n + 2)} (hij : i < j) (v : Fin (n + 2) → L) (z : L) :
    removeTwo i j hij (Function.update v i z) = removeTwo i j hij v := by
  funext t
  let i₀ : Fin (n + 1) := ⟨i.val, Nat.lt_of_lt_of_le hij (Nat.lt_succ_iff.mp j.isLt)⟩
  change Function.update v i z (j.succAbove (i₀.succAbove t)) =
    v (j.succAbove (i₀.succAbove t))
  refine Function.update_of_ne ?_ _ _
  intro heq
  have hi₀ : j.succAbove i₀ = i := by
    ext; rw [succAbove_val, ite_eq_left (Fin.lt_def.mp hij)]
  exact i₀.succAbove_ne t (j.succAbove_right_injective (heq.trans hi₀.symm))

private lemma removeTwo_update_right {L : Type v} {n : ℕ} [DecidableEq (Fin (n + 2))]
    {i j : Fin (n + 2)} (hij : i < j) (v : Fin (n + 2) → L) (z : L) :
    removeTwo i j hij (Function.update v j z) = removeTwo i j hij v := by
  funext t
  let i₀ : Fin (n + 1) := ⟨i.val, Nat.lt_of_lt_of_le hij (Nat.lt_succ_iff.mp j.isLt)⟩
  change Function.update v j z (j.succAbove (i₀.succAbove t)) =
    v (j.succAbove (i₀.succAbove t))
  exact Function.update_of_ne (j.succAbove_ne _) _ _

private lemma removeTwo_eq_removeNth_left {L : Type v} {n : ℕ}
    {a b : Fin (n + 2)} (hab : a < b) (v : Fin (n + 2) → L) :
    removeTwo a b hab v =
      (predOfNe a b (ne_of_gt hab)).removeNth (a.removeNth v) := by
  let a₀ : Fin (n + 1) := ⟨a.val, Nat.lt_of_lt_of_le hab (Nat.lt_succ_iff.mp b.isLt)⟩
  funext k
  change v (b.succAbove (a₀.succAbove k)) =
    v (a.succAbove ((predOfNe a b (ne_of_gt hab)).succAbove k))
  congr 1; ext
  rw [succAbove_val, succAbove_val, succAbove_val, succAbove_val]
  have hbval : (predOfNe a b (ne_of_gt hab)).val = b.val - 1 := predOfNe_val_of_gt hab
  rw [hbval]
  have habv : a.val < b.val := Fin.lt_def.mp hab
  dsimp only [a₀]
  by_cases h1 : k.val < a.val
  · rw [ite_eq_left h1, ite_eq_left (by omega : k.val < b.val),
      ite_eq_left (by omega : k.val < b.val - 1), ite_eq_left h1]
  · rw [ite_eq_right h1]
    by_cases h2 : k.val < b.val - 1
    · rw [ite_eq_left (by omega : k.val + 1 < b.val), ite_eq_left h2, ite_eq_right h1]
    · rw [ite_eq_right (by omega : ¬k.val + 1 < b.val), ite_eq_right h2,
        ite_eq_right (by omega : ¬k.val + 1 < a.val)]

private lemma removeTwo_eq_removeNth_of_eq {L : Type v} {n : ℕ}
    {i j c : Fin (n + 2)} (hij : i < j) (hc : c = i ∨ c = j) (v : Fin (n + 2) → L) :
    removeTwo i j hij v =
      (predOfNe c (if c = i then j else i)
        (by
          by_cases h : c = i
          · rw [ite_eq_left h, h]; exact ne_of_gt hij
          · rcases hc with h' | h'
            · exact (h h').elim
            · rw [ite_eq_right h, h']; exact ne_of_lt hij)).removeNth (c.removeNth v) := by
  rcases hc with rfl | rfl
  · simp only [↓reduceIte]
    exact removeTwo_eq_removeNth_left hij v
  · have hne : c ≠ i := ne_of_gt hij
    simp only [hne, ↓reduceIte, removeTwo]
    congr 1; ext
    exact (predOfNe_val_of_lt hij).symm

private lemma removeTwo_eq_zero_of_eq {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L]
    [Module R L] {M : Type w} [AddCommGroup M] [Module R M] {n : ℕ}
    (α : L [⋀^Fin (n + 1)]→ₗ[R] M) {v : Fin (n + 2) → L} {a b i j : Fin (n + 2)}
    (hij : i < j) (hveq : v a = v b) (hab : a ≠ b)
    (hai : a ≠ i) (haj : a ≠ j) (hbi : b ≠ i) (hbj : b ≠ j) (x : L) :
    α (Matrix.vecCons x (removeTwo i j hij v)) = 0 := by
  let i₀ : Fin (n + 1) := ⟨i.val, Nat.lt_of_lt_of_le hij (Nat.lt_succ_iff.mp j.isLt)⟩
  have hi₀ : j.succAbove i₀ = i := by
    ext; rw [succAbove_val, ite_eq_left (Fin.lt_def.mp hij)]
  let a₁ := predOfNe j a haj
  let b₁ := predOfNe j b hbj
  have ha₁ : j.succAbove a₁ = a := succAbove_predOfNe j a haj
  have hb₁ : j.succAbove b₁ = b := succAbove_predOfNe j b hbj
  have ha₁_ne : a₁ ≠ i₀ := fun h ↦ hai (by rw [← ha₁, h, hi₀])
  have hb₁_ne : b₁ ≠ i₀ := fun h ↦ hbi (by rw [← hb₁, h, hi₀])
  let a₂ := predOfNe i₀ a₁ ha₁_ne
  let b₂ := predOfNe i₀ b₁ hb₁_ne
  have ha₂ : i₀.succAbove a₂ = a₁ := succAbove_predOfNe i₀ a₁ ha₁_ne
  have hb₂ : i₀.succAbove b₂ = b₁ := succAbove_predOfNe i₀ b₁ hb₁_ne
  have hne : a₂ ≠ b₂ := fun h ↦ hab (by rw [← ha₁, ← hb₁, ← ha₂, ← hb₂, h])
  refine α.map_eq_zero_of_eq _ (i := a₂.succ) (j := b₂.succ) ?_ ((Fin.succ_injective _).ne hne)
  change v (j.succAbove (i₀.succAbove a₂)) = v (j.succAbove (i₀.succAbove b₂))
  rw [ha₂, hb₂, ha₁, hb₁, hveq]

private lemma removeNth_eq_zero_of_eq {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L]
    [Module R L] {M : Type w} [AddCommGroup M] [Module R M] {n : ℕ}
    (α : L [⋀^Fin (n + 1)]→ₗ[R] M) {v : Fin (n + 2) → L} {a b i : Fin (n + 2)}
    (hveq : v a = v b) (hab : a ≠ b) (hai : a ≠ i) (hbi : b ≠ i) :
    α (i.removeNth v) = 0 := by
  let a₁ := predOfNe i a hai
  let b₁ := predOfNe i b hbi
  have ha₁ : i.succAbove a₁ = a := succAbove_predOfNe i a hai
  have hb₁ : i.succAbove b₁ = b := succAbove_predOfNe i b hbi
  have hne : a₁ ≠ b₁ := fun h ↦ hab (by rw [← ha₁, ← hb₁, h])
  exact α.map_eq_zero_of_eq _ (i := a₁) (j := b₁)
    (by simp only [Fin.removeNth_apply, ha₁, hb₁, hveq]) hne

private lemma neg_one_pow_add_eq_zero {k l : ℕ} (hodd : (k + l) % 2 = 1) :
    (-1 : ℤ) ^ k + (-1 : ℤ) ^ l = 0 := by
  have he : Even k ↔ Odd l := by rw [Nat.even_iff, Nat.odd_iff]; omega
  by_cases h : Even k
  · rw [h.neg_one_pow, (he.mp h).neg_one_pow]; norm_num
  · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow,
      (Nat.not_odd_iff_even.mp (mt he.mpr h)).neg_one_pow]; norm_num

private lemma neg_one_pow_eq_of_even {k l : ℕ} (hev : (k + l) % 2 = 0) :
    (-1 : ℤ) ^ k = (-1 : ℤ) ^ l := by
  have he : Even k ↔ Even l := by rw [Nat.even_iff, Nat.even_iff]; omega
  by_cases h : Even k
  · rw [h.neg_one_pow, (he.mp h).neg_one_pow]
  · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow,
      (Nat.not_even_iff_odd.mp (mt he.mpr h)).neg_one_pow]

private lemma alternating_vecCons_zero {R : Type u} [CommRing R] {L : Type v}
    [AddCommGroup L] [Module R L] {M : Type w} [AddCommGroup M] [Module R M] {n : ℕ}
    (α : L [⋀^Fin (n + 1)]→ₗ[R] M) (t : Fin n → L) :
    α (Matrix.vecCons 0 t) = 0 := by
  exact α.map_coord_zero (i := (0 : Fin (n + 1))) (by simp)

private lemma alternating_vecCons_neg {R : Type u} [CommRing R] {L : Type v}
    [AddCommGroup L] [Module R L] {M : Type w} [AddCommGroup M] [Module R M] {n : ℕ}
    (α : L [⋀^Fin (n + 1)]→ₗ[R] M) (x : L) (t : Fin n → L) :
    α (Matrix.vecCons (-x) t) = -α (Matrix.vecCons x t) := by
  have h := α.map_update_smul (Matrix.vecCons x t) 0 (-1 : R) x
  have heq : Function.update (Matrix.vecCons x t) 0 ((-1 : R) • x) = Matrix.vecCons (-x) t := by
    ext i; cases i using Fin.cases <;> simp
  have heq2 : Function.update (Matrix.vecCons x t) 0 x = Matrix.vecCons x t := by
    ext i; cases i using Fin.cases <;> simp
  rw [heq, heq2, neg_one_smul] at h
  exact h

private lemma pair_cancel_lt_lt {R : Type u} [CommRing R] {L : Type v} [LieRing L]
    [LieAlgebra R L] {M : Type w} [AddCommGroup M] [Module R M] {m : ℕ}
    (α : L [⋀^Fin (m + 2)]→ₗ[R] M) {v : Fin (m + 3) → L} {a b c : Fin (m + 3)}
    (hca : c < a) (hab : a < b) (hveq : v a = v b) :
    (-1 : ℤ) ^ (c.val + a.val) • α (Matrix.vecCons ⁅v c, v a⁆ (removeTwo c a hca v)) +
      (-1 : ℤ) ^ (c.val + b.val) •
        α (Matrix.vecCons ⁅v c, v b⁆ (removeTwo c b (lt_trans hca hab) v)) = 0 := by
  let w : Fin (m + 2) → L := c.removeNth v
  let a' : Fin (m + 2) := predOfNe c a (ne_of_gt hca)
  let b' : Fin (m + 2) := predOfNe c b (ne_of_gt (lt_trans hca hab))
  have ha' : a'.val = a.val - 1 := predOfNe_val_of_gt hca
  have hb' : b'.val = b.val - 1 := predOfNe_val_of_gt (lt_trans hca hab)
  have hcav : c.val < a.val := Fin.lt_def.mp hca
  have habv : a.val < b.val := Fin.lt_def.mp hab
  have ha'b' : a' < b' := Fin.lt_def.mpr (by omega)
  have hweq : w a' = w b' := by
    change v (c.succAbove (predOfNe c a (ne_of_gt hca))) =
      v (c.succAbove (predOfNe c b (ne_of_gt (lt_trans hca hab))))
    rw [succAbove_predOfNe, succAbove_predOfNe, hveq]
  have hrel := alternating_removeNth_eq_of_eq (α.curryLeft ⁅v c, v b⁆) w ha'b' hweq
  simp only [AlternatingMap.curryLeft_apply_apply] at hrel
  have ht1 : removeTwo c a hca v = a'.removeNth w := removeTwo_eq_removeNth_left hca v
  have ht2 : removeTwo c b (lt_trans hca hab) v = b'.removeNth w :=
    removeTwo_eq_removeNth_left (lt_trans hca hab) v
  rw [ht1, ht2, hveq]
  have hrel' : α (Matrix.vecCons ⁅v c, v b⁆ (a'.removeNth w)) =
      (-1 : ℤ) ^ (b'.val - a'.val - 1) • α (Matrix.vecCons ⁅v c, v b⁆ (b'.removeNth w)) := hrel
  rw [hrel', smul_smul, ← pow_add, ← add_smul,
    neg_one_pow_add_eq_zero (by omega), zero_smul]

private lemma pair_cancel_between {R : Type u} [CommRing R] {L : Type v} [LieRing L]
    [LieAlgebra R L] {M : Type w} [AddCommGroup M] [Module R M] {m : ℕ}
    (α : L [⋀^Fin (m + 2)]→ₗ[R] M) {v : Fin (m + 3) → L} {a b c : Fin (m + 3)}
    (hac : a < c) (hcb : c < b) (hveq : v a = v b) :
    (-1 : ℤ) ^ (a.val + c.val) • α (Matrix.vecCons ⁅v a, v c⁆ (removeTwo a c hac v)) +
      (-1 : ℤ) ^ (c.val + b.val) • α (Matrix.vecCons ⁅v c, v b⁆ (removeTwo c b hcb v)) = 0 := by
  let w : Fin (m + 2) → L := c.removeNth v
  let a' : Fin (m + 2) := predOfNe c a (ne_of_lt hac)
  let b' : Fin (m + 2) := predOfNe c b (ne_of_gt hcb)
  have ha' : a'.val = a.val := predOfNe_val_of_lt hac
  have hb' : b'.val = b.val - 1 := predOfNe_val_of_gt hcb
  have hacv : a.val < c.val := Fin.lt_def.mp hac
  have hcbv : c.val < b.val := Fin.lt_def.mp hcb
  have ha'b' : a' < b' := Fin.lt_def.mpr (by omega)
  have hweq : w a' = w b' := by
    change v (c.succAbove (predOfNe c a (ne_of_lt hac))) =
      v (c.succAbove (predOfNe c b (ne_of_gt hcb)))
    rw [succAbove_predOfNe, succAbove_predOfNe, hveq]
  have hrel := alternating_removeNth_eq_of_eq (α.curryLeft ⁅v c, v b⁆) w ha'b' hweq
  simp only [AlternatingMap.curryLeft_apply_apply] at hrel
  have ht1 : removeTwo a c hac v = a'.removeNth w := by
    change Fin.removeNth ⟨a.val, _⟩ (c.removeNth v) = a'.removeNth (c.removeNth v)
    congr 1; ext; exact (predOfNe_val_of_lt hac).symm
  have ht2 : removeTwo c b hcb v = b'.removeNth w := removeTwo_eq_removeNth_left hcb v
  rw [ht1, ht2, show ⁅v a, v c⁆ = -⁅v c, v b⁆ by rw [hveq, lie_skew],
    alternating_vecCons_neg, smul_neg]
  have hrel' : α (Matrix.vecCons ⁅v c, v b⁆ (a'.removeNth w)) =
      (-1 : ℤ) ^ (b'.val - a'.val - 1) • α (Matrix.vecCons ⁅v c, v b⁆ (b'.removeNth w)) := hrel
  rw [hrel', smul_smul, ← pow_add, ← neg_smul, ← add_smul,
    neg_one_pow_eq_of_even (k := a.val + c.val + (b'.val - a'.val - 1))
      (l := c.val + b.val) (by omega), neg_add_cancel, zero_smul]

private lemma pair_cancel_gt_gt {R : Type u} [CommRing R] {L : Type v} [LieRing L]
    [LieAlgebra R L] {M : Type w} [AddCommGroup M] [Module R M] {m : ℕ}
    (α : L [⋀^Fin (m + 2)]→ₗ[R] M) {v : Fin (m + 3) → L} {a b c : Fin (m + 3)}
    (hab : a < b) (hbc : b < c) (hveq : v a = v b) :
    (-1 : ℤ) ^ (a.val + c.val) •
        α (Matrix.vecCons ⁅v a, v c⁆ (removeTwo a c (lt_trans hab hbc) v)) +
      (-1 : ℤ) ^ (b.val + c.val) • α (Matrix.vecCons ⁅v b, v c⁆ (removeTwo b c hbc v)) = 0 := by
  let w : Fin (m + 2) → L := c.removeNth v
  let a' : Fin (m + 2) := predOfNe c a (ne_of_lt (lt_trans hab hbc))
  let b' : Fin (m + 2) := predOfNe c b (ne_of_lt hbc)
  have ha' : a'.val = a.val := predOfNe_val_of_lt (lt_trans hab hbc)
  have hb' : b'.val = b.val := predOfNe_val_of_lt hbc
  have habv : a.val < b.val := Fin.lt_def.mp hab
  have hbcv : b.val < c.val := Fin.lt_def.mp hbc
  have ha'b' : a' < b' := Fin.lt_def.mpr (by omega)
  have hweq : w a' = w b' := by
    change v (c.succAbove (predOfNe c a (ne_of_lt (lt_trans hab hbc)))) =
      v (c.succAbove (predOfNe c b (ne_of_lt hbc)))
    rw [succAbove_predOfNe, succAbove_predOfNe, hveq]
  have hrel := alternating_removeNth_eq_of_eq (α.curryLeft ⁅v c, v b⁆) w ha'b' hweq
  simp only [AlternatingMap.curryLeft_apply_apply] at hrel
  have ht1 : removeTwo a c (lt_trans hab hbc) v = a'.removeNth w := by
    change Fin.removeNth ⟨a.val, _⟩ (c.removeNth v) = a'.removeNth (c.removeNth v)
    congr 1; ext; exact (predOfNe_val_of_lt (lt_trans hab hbc)).symm
  have ht2 : removeTwo b c hbc v = b'.removeNth w := by
    change Fin.removeNth ⟨b.val, _⟩ (c.removeNth v) = b'.removeNth (c.removeNth v)
    congr 1; ext; exact (predOfNe_val_of_lt hbc).symm
  rw [ht1, ht2, show ⁅v a, v c⁆ = -⁅v c, v b⁆ by rw [hveq, lie_skew],
    show ⁅v b, v c⁆ = -⁅v c, v b⁆ by rw [lie_skew],
    alternating_vecCons_neg, alternating_vecCons_neg, smul_neg, smul_neg]
  have hrel' : α (Matrix.vecCons ⁅v c, v b⁆ (a'.removeNth w)) =
      (-1 : ℤ) ^ (b'.val - a'.val - 1) • α (Matrix.vecCons ⁅v c, v b⁆ (b'.removeNth w)) := hrel
  rw [hrel', smul_smul, ← pow_add, ← neg_add, neg_eq_zero, ← add_smul,
    neg_one_pow_add_eq_zero (by omega), zero_smul]

private lemma pair_sum_eq_zero_of_eq {R : Type u} [CommRing R] {L : Type v} [LieRing L]
    [LieAlgebra R L] {M : Type w} [AddCommGroup M] [Module R M] {n : ℕ}
    (α : L [⋀^Fin (n + 1)]→ₗ[R] M) {v : Fin (n + 2) → L} {a b : Fin (n + 2)}
    (hab : a < b) (hveq : v a = v b) :
    ∑ p : { p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2 },
      (-1 : ℤ) ^ (p.val.1.val + p.val.2.val) •
        α (Matrix.vecCons ⁅v p.val.1, v p.val.2⁆ (removeTwo p.val.1 p.val.2 p.property v)) = 0 := by
  cases n with
  | zero =>
    have habv : a.val < b.val := Fin.lt_def.mp hab
    have ha0 : a = 0 := Fin.eq_of_val_eq (by simp only [Fin.val_zero]; have := b.isLt; omega)
    have hb1 : b = 1 := Fin.eq_of_val_eq (by simp only [Fin.val_one]; have := b.isLt; omega)
    subst ha0 hb1
    refine Finset.sum_eq_zero fun ⟨⟨i, j⟩, hij⟩ _ ↦ ?_
    have hijv : i.val < j.val := Fin.lt_def.mp hij
    have hi0 : i = 0 := Fin.eq_of_val_eq (by simp only [Fin.val_zero]; have := j.isLt; omega)
    have hj1 : j = 1 := Fin.eq_of_val_eq (by simp only [Fin.val_one]; have := j.isLt; omega)
    subst hi0 hj1
    rw [hveq, lie_self, alternating_vecCons_zero, smul_zero]
  | succ m =>
    let P := { p : Fin (m + 3) × Fin (m + 3) // p.1 < p.2 }
    let g : P → P := fun p ↦
      if h : Equiv.swap a b p.val.1 < Equiv.swap a b p.val.2
      then ⟨(Equiv.swap a b p.val.1, Equiv.swap a b p.val.2), h⟩
      else ⟨(Equiv.swap a b p.val.2, Equiv.swap a b p.val.1),
        lt_of_le_of_ne (not_lt.mp h) (fun heq ↦
          ne_of_lt p.property ((Equiv.swap a b).injective heq.symm))⟩
    have hg_val : ∀ p : P, (g p).val =
        if Equiv.swap a b p.val.1 < Equiv.swap a b p.val.2
        then (Equiv.swap a b p.val.1, Equiv.swap a b p.val.2)
        else (Equiv.swap a b p.val.2, Equiv.swap a b p.val.1) := fun p ↦ by
      by_cases h : Equiv.swap a b p.val.1 < Equiv.swap a b p.val.2
      · have hgp : g p = ⟨(Equiv.swap a b p.val.1, Equiv.swap a b p.val.2), h⟩ := by
          dsimp only [g]; rw [dite_eq_left h]
        rw [hgp, ite_eq_left h]
      · have h' : Equiv.swap a b p.val.2 < Equiv.swap a b p.val.1 :=
          lt_of_le_of_ne (not_lt.mp h) (fun heq ↦
            ne_of_lt p.property ((Equiv.swap a b).injective heq.symm))
        have hgp : g p = ⟨(Equiv.swap a b p.val.2, Equiv.swap a b p.val.1), h'⟩ := by
          dsimp only [g]; rw [dite_eq_right h]
        rw [hgp, ite_eq_right h]
    have hinv : ∀ p : P, g (g p) = p := fun p ↦ by
      apply Subtype.ext
      rw [hg_val (g p), hg_val p]
      by_cases h : Equiv.swap a b p.val.1 < Equiv.swap a b p.val.2
      · rw [ite_eq_left h]
        dsimp only
        rw [Equiv.swap_apply_self, Equiv.swap_apply_self, ite_eq_left p.property]
      · rw [ite_eq_right h]
        dsimp only
        rw [Equiv.swap_apply_self, Equiv.swap_apply_self, ite_eq_right (not_lt.mpr p.property.le)]
    have hterm_fix : ∀ p : P, g p = p →
        (-1 : ℤ) ^ (p.val.1.val + p.val.2.val) •
          α (Matrix.vecCons ⁅v p.val.1, v p.val.2⁆
            (removeTwo p.val.1 p.val.2 p.property v)) = 0 := by
      rintro ⟨⟨i, j⟩, hij⟩ hgp
      have h1 : (g ⟨(i, j), hij⟩).val = (i, j) := congrArg Subtype.val hgp
      rw [hg_val] at h1
      dsimp only at h1
      by_cases hia : i = a
      · subst i
        by_cases hjb : j = b
        · subst j
          simp [hveq, lie_self, alternating_vecCons_zero]
        · have hsw1 : Equiv.swap a b a = b := Equiv.swap_apply_left a b
          have hsw2 : Equiv.swap a b j = j := Equiv.swap_apply_of_ne_of_ne (ne_of_gt hij) hjb
          rw [hsw1, hsw2] at h1
          by_cases hlt : b < j
          · rw [ite_eq_left hlt] at h1
            exact (ne_of_lt hab (Prod.mk.inj h1).1.symm).elim
          · rw [ite_eq_right hlt] at h1
            exact (hjb (Prod.mk.inj h1).2.symm).elim
      · by_cases hib : i = b
        · subst i
          have hja : j ≠ a := fun h ↦ lt_asymm hab (h ▸ hij)
          have hjb : j ≠ b := ne_of_gt hij
          have hsw1 : Equiv.swap a b b = a := Equiv.swap_apply_right a b
          have hsw2 : Equiv.swap a b j = j := Equiv.swap_apply_of_ne_of_ne hja hjb
          rw [hsw1, hsw2] at h1
          by_cases hlt : a < j
          · rw [ite_eq_left hlt] at h1
            exact (ne_of_lt hab (Prod.mk.inj h1).1).elim
          · rw [ite_eq_right hlt] at h1
            exact (hja (Prod.mk.inj h1).2.symm).elim
        · by_cases hja : j = a
          · subst j
            have hsw1 : Equiv.swap a b i = i := Equiv.swap_apply_of_ne_of_ne hia hib
            have hsw2 : Equiv.swap a b a = b := Equiv.swap_apply_left a b
            rw [hsw1, hsw2] at h1
            by_cases hlt : i < b
            · rw [ite_eq_left hlt] at h1
              exact (ne_of_lt hab (Prod.mk.inj h1).2.symm).elim
            · rw [ite_eq_right hlt] at h1
              exact (hib (Prod.mk.inj h1).1.symm).elim
          · by_cases hjb : j = b
            · subst j
              have hsw1 : Equiv.swap a b i = i := Equiv.swap_apply_of_ne_of_ne hia hib
              have hsw2 : Equiv.swap a b b = a := Equiv.swap_apply_right a b
              rw [hsw1, hsw2] at h1
              by_cases hlt : i < a
              · rw [ite_eq_left hlt] at h1
                exact (ne_of_lt hab (Prod.mk.inj h1).2).elim
              · rw [ite_eq_right hlt] at h1
                exact (hia (Prod.mk.inj h1).1.symm).elim
            · simp [removeTwo_eq_zero_of_eq α hij hveq (ne_of_lt hab)
                (Ne.symm hia) (Ne.symm hja) (Ne.symm hib) (Ne.symm hjb)]
    refine Finset.sum_involution (fun p _ ↦ g p) ?_ ?_ (fun _ _ ↦ Finset.mem_univ _)
      (fun p _ ↦ hinv p)
    · rintro ⟨⟨i, j⟩, hij⟩ _
      by_cases hfix : g ⟨(i, j), hij⟩ = ⟨(i, j), hij⟩
      · rw [hfix, hterm_fix _ hfix, add_zero]
      · by_cases hia : i = a
        · subst i
          have hjb : j ≠ b := fun hjb' ↦ hfix (by
            subst j; apply Subtype.ext; rw [hg_val]; dsimp only
            simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
              ite_eq_right (not_lt.mpr hab.le)])
          have hja : j ≠ a := ne_of_gt hij
          by_cases hjb' : j < b
          · have hg : g ⟨(a, j), hij⟩ = ⟨(j, b), hjb'⟩ := by
              apply Subtype.ext; rw [hg_val]; dsimp only
              simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hja hjb,
                ite_eq_right (not_lt.mpr hjb'.le)]
            rw [hg]
            exact pair_cancel_between α hij hjb' hveq
          · have hbj : b < j := lt_of_le_of_ne (not_lt.mp hjb') hjb.symm
            have hg : g ⟨(a, j), hij⟩ = ⟨(b, j), hbj⟩ := by
              apply Subtype.ext; rw [hg_val]; dsimp only
              simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hja hjb,
                ite_eq_left hbj]
            rw [hg]
            exact pair_cancel_gt_gt α hab hbj hveq
        · by_cases hib : i = b
          · subst i
            have hja : j ≠ a := fun hja' ↦ lt_asymm hab (hja' ▸ hij)
            have hjb : j ≠ b := ne_of_gt hij
            have haj : a < j := lt_trans hab hij
            have hg : g ⟨(b, j), hij⟩ = ⟨(a, j), haj⟩ := by
              apply Subtype.ext; rw [hg_val]; dsimp only
              simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hja hjb,
                ite_eq_left haj]
            rw [hg, add_comm]
            exact pair_cancel_gt_gt α hab hij hveq
          · by_cases hja : j = a
            · subst j
              have hib' : i < b := lt_trans hij hab
              have hg : g ⟨(i, a), hij⟩ = ⟨(i, b), hib'⟩ := by
                apply Subtype.ext; rw [hg_val]; dsimp only
                simp only [Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_left,
                  ite_eq_left hib']
              rw [hg]
              exact pair_cancel_lt_lt α hij hab hveq
            · by_cases hjb : j = b
              · subst j
                by_cases hia' : i < a
                · have hg : g ⟨(i, b), hij⟩ = ⟨(i, a), hia'⟩ := by
                    apply Subtype.ext; rw [hg_val]; dsimp only
                    simp only [Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_right,
                      ite_eq_left hia']
                  rw [hg, add_comm]
                  exact pair_cancel_lt_lt α hia' hab hveq
                · have hai : a < i := lt_of_le_of_ne (not_lt.mp hia') (Ne.symm hia)
                  have hg : g ⟨(i, b), hij⟩ = ⟨(a, i), hai⟩ := by
                    apply Subtype.ext; rw [hg_val]; dsimp only
                    simp only [Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_right,
                      ite_eq_right (not_lt.mpr hai.le)]
                  rw [hg, add_comm]
                  exact pair_cancel_between α hai hij hveq
              · exfalso; apply hfix; apply Subtype.ext; rw [hg_val]; dsimp only
                simp only [Equiv.swap_apply_of_ne_of_ne hia hib,
                  Equiv.swap_apply_of_ne_of_ne hja hjb, ite_eq_left hij]
    · intro p _ hne hg
      exact hne (hterm_fix p hg)

end TupleHelpers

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
    interiorProduct x (interiorProduct x α) = 0 :=
  AlternatingMap.curryLeft_same α x

variable [LieRingModule L M] [LieModule R L M]

/-- The Lie derivative `L_x : C^n(L, M) →ₗ[R] C^n(L, M)` defined by
`(L_x α)(v) = ⁅x, α v⁆ - ∑ i, α (Function.update v i ⁅x, v i⁆)`. -/
def lieDeriv {n : ℕ} (x : L) : cochain R L M n →ₗ[R] cochain R L M n where
  toFun α :=
    { toFun := fun v ↦ ⁅x, α v⁆ - ∑ i : Fin n, α (Function.update v i ⁅x, v i⁆)
      map_update_add' := @fun inst v k y z ↦ by
        have hinst : inst = instDecidableEqFin n := Subsingleton.elim _ _
        subst hinst
        simp only [α.map_update_add, lie_add]
        have hsum :
            ∑ i : Fin n, α (Function.update (Function.update v k (y + z)) i
                ⁅x, Function.update v k (y + z) i⁆) =
              ∑ i : Fin n, α (Function.update (Function.update v k y) i
                ⁅x, Function.update v k y i⁆) +
              ∑ i : Fin n, α (Function.update (Function.update v k z) i
                ⁅x, Function.update v k z i⁆) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hik : i = k
          · subst i
            have hi : ∀ w : L,
                Function.update (Function.update v k w) k ⁅x, Function.update v k w k⁆ =
                  Function.update v k ⁅x, w⁆ := fun w ↦ by
              funext t; by_cases ht : t = k <;> simp [ht]
            rw [hi, hi, hi, lie_add, α.map_update_add]
          · have hi : ∀ w : L,
                Function.update (Function.update v k w) i ⁅x, Function.update v k w i⁆ =
                  Function.update (Function.update v i ⁅x, v i⁆) k w := fun w ↦ by
              funext t
              by_cases hti : t = i
              · subst t; simp [hik]
              · by_cases htk : t = k
                · subst t; simp [Ne.symm hik]
                · simp [hti, htk]
            rw [hi, hi, hi, α.map_update_add]
        rw [hsum]
        abel
      map_update_smul' := @fun inst v k r y ↦ by
        have hinst : inst = instDecidableEqFin n := Subsingleton.elim _ _
        subst hinst
        simp only [α.map_update_smul, lie_smul, smul_sub, Finset.smul_sum, RingHom.id_apply]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hik : i = k
        · subst i
          have hi : ∀ w : L,
              Function.update (Function.update v k w) k ⁅x, Function.update v k w k⁆ =
                Function.update v k ⁅x, w⁆ := fun w ↦ by
            funext t; by_cases ht : t = k <;> simp [ht]
          rw [hi, hi, lie_smul, α.map_update_smul]
        · have hi : ∀ w : L,
              Function.update (Function.update v k w) i ⁅x, Function.update v k w i⁆ =
                Function.update (Function.update v i ⁅x, v i⁆) k w := fun w ↦ by
            funext t
            by_cases hti : t = i
            · subst t; simp [hik]
            · by_cases htk : t = k
              · subst t; simp [Ne.symm hik]
              · simp [hti, htk]
          rw [hi, hi, α.map_update_smul]
      map_eq_zero_of_eq' := fun v a b hv hab ↦ by
        have h0 : α v = 0 := α.map_eq_zero_of_eq v hv hab
        simp only [h0, lie_zero, zero_sub, neg_eq_zero]
        refine Finset.sum_involution (fun i _ ↦ Equiv.swap a b i) ?_ ?_
          (fun _ _ ↦ Finset.mem_univ _) (fun i _ ↦ Equiv.swap_apply_self a b i)
        · intro i _
          by_cases hia : i = a
          · subst hia
            rw [Equiv.swap_apply_left]
            have hsw : Function.update v i ⁅x, v i⁆ =
                (Function.update v b ⁅x, v b⁆) ∘ Equiv.swap i b := by
              funext k
              simp only [Function.comp_apply]
              by_cases hki : k = i
              · subst hki
                rw [Equiv.swap_apply_left, Function.update_self, Function.update_self, hv]
              · by_cases hkb : k = b
                · subst hkb
                  rw [Equiv.swap_apply_right, Function.update_of_ne hki,
                    Function.update_of_ne (Ne.symm hki), hv]
                · rw [Equiv.swap_apply_of_ne_of_ne hki hkb, Function.update_of_ne hki,
                    Function.update_of_ne hkb]
            rw [hsw, α.map_swap _ hab, neg_add_cancel]
          · by_cases hib : i = b
            · subst hib
              rw [Equiv.swap_apply_right]
              have hsw : Function.update v i ⁅x, v i⁆ =
                  (Function.update v a ⁅x, v a⁆) ∘ Equiv.swap a i := by
                funext k
                simp only [Function.comp_apply]
                by_cases hka : k = a
                · subst k
                  rw [Equiv.swap_apply_left, Function.update_of_ne hab,
                    Function.update_of_ne hab.symm, hv]
                · by_cases hki : k = i
                  · subst hki
                    rw [Equiv.swap_apply_right, Function.update_self, Function.update_self, hv]
                  · rw [Equiv.swap_apply_of_ne_of_ne hka hki, Function.update_of_ne hki,
                      Function.update_of_ne hka]
              rw [hsw, α.map_swap _ hab, neg_add_cancel]
            · rw [Equiv.swap_apply_of_ne_of_ne hia hib]
              have hz : α (Function.update v i ⁅x, v i⁆) = 0 :=
                α.map_eq_zero_of_eq _
                  (by rw [Function.update_of_ne (Ne.symm hia),
                    Function.update_of_ne (Ne.symm hib), hv]) hab
              rw [hz, add_zero]
        · intro i _ hne hfix
          by_cases hia : i = a
          · subst hia; rw [Equiv.swap_apply_left] at hfix; exact hab hfix.symm
          · by_cases hib : i = b
            · subst hib; rw [Equiv.swap_apply_right] at hfix; exact hab hfix
            · exact hne (α.map_eq_zero_of_eq _
                (by rw [Function.update_of_ne (Ne.symm hia),
                  Function.update_of_ne (Ne.symm hib), hv]) hab) }
  map_add' α β := by
    ext v
    change ⁅x, α v + β v⁆ - ∑ i : Fin n, (α _ + β _) =
      (⁅x, α v⁆ - ∑ i : Fin n, α _) + (⁅x, β v⁆ - ∑ i : Fin n, β _)
    rw [lie_add, Finset.sum_add_distrib]
    abel
  map_smul' r α := by
    ext v
    change ⁅x, r • α v⁆ - ∑ i : Fin n, r • α _ = r • (⁅x, α v⁆ - ∑ i : Fin n, α _)
    rw [lie_smul, ← Finset.smul_sum, smul_sub]

@[simp]
lemma lieDeriv_apply {n : ℕ} (x : L) (α : cochain R L M n) (v : Fin n → L) :
    lieDeriv x α v = ⁅x, α v⁆ - ∑ i : Fin n, α (Function.update v i ⁅x, v i⁆) :=
  rfl

/-- For a trivial module, the first term of `lieDeriv` drops out. -/
lemma lieDeriv_apply_of_isTrivial [LieModule.IsTrivial L M] {n : ℕ} (x : L)
    (α : cochain R L M n) (v : Fin n → L) :
    lieDeriv x α v = - ∑ i : Fin n, α (Function.update v i ⁅x, v i⁆) := by
  simp [trivial_lie_zero]

omit [LieModule R L M] in
private lemma ceDiffSucc_map_update_add {n : ℕ} (α : cochain R L M (n + 1))
    (v : Fin (n + 2) → L) (k : Fin (n + 2)) (x y : L) :
    (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        ⁅Function.update v k (x + y) i, α (i.removeNth (Function.update v k (x + y)))⁆) +
      ∑ p : { p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2 },
        (-1 : ℤ) ^ (p.val.1.val + p.val.2.val) •
          α (Matrix.vecCons ⁅Function.update v k (x + y) p.val.1,
              Function.update v k (x + y) p.val.2⁆
            (removeTwo p.val.1 p.val.2 p.property (Function.update v k (x + y)))) =
      ((∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
          ⁅Function.update v k x i, α (i.removeNth (Function.update v k x))⁆) +
        ∑ p : { p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2 },
          (-1 : ℤ) ^ (p.val.1.val + p.val.2.val) •
            α (Matrix.vecCons ⁅Function.update v k x p.val.1, Function.update v k x p.val.2⁆
              (removeTwo p.val.1 p.val.2 p.property (Function.update v k x)))) +
      ((∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
          ⁅Function.update v k y i, α (i.removeNth (Function.update v k y))⁆) +
        ∑ p : { p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2 },
          (-1 : ℤ) ^ (p.val.1.val + p.val.2.val) •
            α (Matrix.vecCons ⁅Function.update v k y p.val.1, Function.update v k y p.val.2⁆
              (removeTwo p.val.1 p.val.2 p.property (Function.update v k y)))) := by
  have hrm_self : ∀ (i : Fin (n + 2)) (z : L),
      i.removeNth (Function.update v i z) = i.removeNth v := fun i z ↦ by
    funext t; exact Function.update_of_ne (i.succAbove_ne t) z v
  have hrm_succ : ∀ (i : Fin (n + 2)) (k' : Fin (n + 1)) (z : L),
      i.removeNth (Function.update v (i.succAbove k') z) =
        Function.update (i.removeNth v) k' z := fun i k' z ↦ by
    funext t
    by_cases ht : t = k'
    · subst t; change Function.update v (i.succAbove k') z (i.succAbove k') =
        Function.update (i.removeNth v) k' z k'
      rw [Function.update_self, Function.update_self]
    · change Function.update v (i.succAbove k') z (i.succAbove t) =
        Function.update (i.removeNth v) k' z t
      rw [Function.update_of_ne (i.succAbove_right_injective.ne ht),
        Function.update_of_ne ht]; rfl
  have hs1 :
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
          ⁅Function.update v k (x + y) i, α (i.removeNth (Function.update v k (x + y)))⁆ =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
          ⁅Function.update v k x i, α (i.removeNth (Function.update v k x))⁆ +
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
          ⁅Function.update v k y i, α (i.removeNth (Function.update v k y))⁆ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hik : i = k
    · subst i
      rw [Function.update_self, Function.update_self, Function.update_self,
        hrm_self, hrm_self, hrm_self, add_lie, smul_add]
    · let k' := predOfNe i k (Ne.symm hik)
      have hk' : i.succAbove k' = k := succAbove_predOfNe i k (Ne.symm hik)
      rw [Function.update_of_ne hik, Function.update_of_ne hik,
        Function.update_of_ne hik, ← hk', hrm_succ, hrm_succ, hrm_succ,
        α.map_update_add, lie_add, smul_add]
  have hs2 :
      ∑ p : { p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2 },
          (-1 : ℤ) ^ (p.val.1.val + p.val.2.val) •
            α (Matrix.vecCons
              ⁅Function.update v k (x + y) p.val.1, Function.update v k (x + y) p.val.2⁆
              (removeTwo p.val.1 p.val.2 p.property (Function.update v k (x + y)))) =
        ∑ p : { p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2 },
          (-1 : ℤ) ^ (p.val.1.val + p.val.2.val) •
            α (Matrix.vecCons
              ⁅Function.update v k x p.val.1, Function.update v k x p.val.2⁆
              (removeTwo p.val.1 p.val.2 p.property (Function.update v k x))) +
        ∑ p : { p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2 },
          (-1 : ℤ) ^ (p.val.1.val + p.val.2.val) •
            α (Matrix.vecCons
              ⁅Function.update v k y p.val.1, Function.update v k y p.val.2⁆
              (removeTwo p.val.1 p.val.2 p.property (Function.update v k y))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ⟨⟨i, j⟩, hij⟩ _ ↦ ?_
    by_cases h1 : k = i
    · subst h1
      rw [Function.update_self, Function.update_self, Function.update_self,
        Function.update_of_ne (ne_of_gt hij), Function.update_of_ne (ne_of_gt hij),
        Function.update_of_ne (ne_of_gt hij), removeTwo_update_left hij,
        removeTwo_update_left hij, removeTwo_update_left hij, add_lie,
        α.map_vecCons_add, smul_add]
    · by_cases h2 : k = j
      · subst h2
        rw [Function.update_self, Function.update_self, Function.update_self,
          Function.update_of_ne (ne_of_lt hij), Function.update_of_ne (ne_of_lt hij),
          Function.update_of_ne (ne_of_lt hij), removeTwo_update_right hij,
          removeTwo_update_right hij, removeTwo_update_right hij, lie_add,
          α.map_vecCons_add, smul_add]
      · rw [Function.update_of_ne (Ne.symm h1), Function.update_of_ne (Ne.symm h2),
          Function.update_of_ne (Ne.symm h1), Function.update_of_ne (Ne.symm h2),
          Function.update_of_ne (Ne.symm h1), Function.update_of_ne (Ne.symm h2),
          removeTwo_update_ne hij h1 h2 v (x + y),
          removeTwo_update_ne hij h1 h2 v x,
          removeTwo_update_ne hij h1 h2 v y]
        have hvc : ∀ (idx : Fin n) (z : L),
            Matrix.vecCons ⁅v i, v j⁆
              (Function.update (removeTwo i j hij v) idx z) =
              Function.update
                (Matrix.vecCons ⁅v i, v j⁆ (removeTwo i j hij v)) idx.succ z := by
          intro idx z; ext m
          cases m using Fin.cases <;>
            simp [Function.update_apply, (Fin.succ_ne_zero idx).symm]
        rw [hvc, hvc, hvc, α.map_update_add, smul_add]
  rw [hs1, hs2]
  abel

variable (R L M)

/-- The Chevalley–Eilenberg coboundary operator `d_n : C^n(L, M) →ₗ[R] C^{n+1}(L, M)`,
pattern-matched on `n = 0` vs `n + 1` to avoid `Fin (n - 1)` casts. Its signs match
`d₁₂` and `d₂₃` in `Mathlib.Algebra.Lie.Cochain`. -/
def ceDifferential : ∀ n : ℕ, cochain R L M n →ₗ[R] cochain R L M (n + 1)
  | 0 =>
    { toFun := fun α ↦
        { toFun := fun v ↦ ⁅v 0, α Fin.elim0⁆
          map_update_add' := @fun inst v i x y ↦ by
            cases Subsingleton.elim inst inferInstance
            rw [Fin.eq_zero i]
            simp [add_lie]
          map_update_smul' := @fun inst v i r x ↦ by
            cases Subsingleton.elim inst inferInstance
            rw [Fin.eq_zero i]
            simp [smul_lie]
          map_eq_zero_of_eq' := fun _ i j _ hij ↦
            (hij (by rw [Fin.eq_zero i, Fin.eq_zero j])).elim }
      map_add' := fun α β ↦ by ext v; simp [lie_add]
      map_smul' := fun r α ↦ by ext v; simp [lie_smul] }
  | n + 1 =>
    { toFun := fun α ↦
        { toFun := fun v ↦
            (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • ⁅v i, α (i.removeNth v)⁆) +
            ∑ p : { p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2 },
              (-1 : ℤ) ^ (p.val.1.val + p.val.2.val) •
                α (Matrix.vecCons ⁅v p.val.1, v p.val.2⁆
                  (removeTwo p.val.1 p.val.2 p.property v))
          map_update_add' := @fun inst v k x y ↦ by
            have hinst : inst = instDecidableEqFin (n + 2) := Subsingleton.elim _ _
            subst hinst
            exact ceDiffSucc_map_update_add α v k x y
          map_update_smul' := @fun inst v k r x ↦ by
            cases Subsingleton.elim inst inferInstance
            have hrm_self : ∀ (i : Fin (n + 2)) (z : L),
                i.removeNth (Function.update v i z) = i.removeNth v := fun i z ↦ by
              funext t; exact Function.update_of_ne (i.succAbove_ne t) z v
            have hrm_succ : ∀ (i : Fin (n + 2)) (k' : Fin (n + 1)) (z : L),
                i.removeNth (Function.update v (i.succAbove k') z) =
                  Function.update (i.removeNth v) k' z := fun i k' z ↦ by
              funext t
              by_cases ht : t = k'
              · subst ht; change Function.update v (i.succAbove t) z (i.succAbove t) =
                  Function.update (i.removeNth v) t z t
                rw [Function.update_self, Function.update_self]
              · change Function.update v (i.succAbove k') z (i.succAbove t) =
                  Function.update (i.removeNth v) k' z t
                rw [Function.update_of_ne (i.succAbove_right_injective.ne ht),
                  Function.update_of_ne ht]; rfl
            have hs1 :
                ∑ i : Fin (n + 2),
                    (-1 : ℤ) ^ i.val •
                      ⁅Function.update v k (r • x) i,
                        α (i.removeNth (Function.update v k (r • x)))⁆ =
                  r • ∑ i : Fin (n + 2),
                    (-1 : ℤ) ^ i.val •
                      ⁅Function.update v k x i, α (i.removeNth (Function.update v k x))⁆ := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              by_cases hik : i = k
              · subst hik
                rw [Function.update_self, Function.update_self,
                  hrm_self, hrm_self, smul_lie, smul_comm]
              · let k' := predOfNe i k (Ne.symm hik)
                have hk' : i.succAbove k' = k := succAbove_predOfNe i k (Ne.symm hik)
                rw [Function.update_of_ne hik, Function.update_of_ne hik, ← hk',
                  hrm_succ, hrm_succ, α.map_update_smul, lie_smul, smul_comm]
            have hs2 :
                ∑ p : { p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2 },
                    (-1 : ℤ) ^ (p.val.1.val + p.val.2.val) •
                      α (Matrix.vecCons
                        ⁅Function.update v k (r • x) p.val.1,
                          Function.update v k (r • x) p.val.2⁆
                        (removeTwo p.val.1 p.val.2 p.property (Function.update v k (r • x)))) =
                  r • ∑ p : { p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2 },
                    (-1 : ℤ) ^ (p.val.1.val + p.val.2.val) •
                      α (Matrix.vecCons
                        ⁅Function.update v k x p.val.1, Function.update v k x p.val.2⁆
                        (removeTwo p.val.1 p.val.2 p.property (Function.update v k x))) := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun ⟨⟨i, j⟩, hij⟩ _ ↦ ?_
              by_cases h1 : k = i
              · subst h1
                rw [Function.update_self, Function.update_self,
                  Function.update_of_ne (ne_of_gt hij), Function.update_of_ne (ne_of_gt hij),
                  removeTwo_update_left hij, removeTwo_update_left hij, smul_lie,
                  α.map_vecCons_smul, smul_comm]
              · by_cases h2 : k = j
                · subst h2
                  rw [Function.update_self, Function.update_self,
                    Function.update_of_ne (ne_of_lt hij), Function.update_of_ne (ne_of_lt hij),
                    removeTwo_update_right hij, removeTwo_update_right hij, lie_smul,
                    α.map_vecCons_smul, smul_comm]
                · rw [Function.update_of_ne (Ne.symm h1), Function.update_of_ne (Ne.symm h2),
                    Function.update_of_ne (Ne.symm h1), Function.update_of_ne (Ne.symm h2),
                    removeTwo_update_ne hij h1 h2 v (r • x),
                    removeTwo_update_ne hij h1 h2 v x]
                  have hvc : ∀ (idx : Fin n) (z : L),
                      Matrix.vecCons ⁅v i, v j⁆
                        (Function.update (removeTwo i j hij v) idx z) =
                        Function.update
                          (Matrix.vecCons ⁅v i, v j⁆ (removeTwo i j hij v)) idx.succ z := by
                    intro idx z; ext m
                    cases m using Fin.cases <;>
                      simp [Function.update_apply, (Fin.succ_ne_zero idx).symm]
                  rw [hvc, hvc, α.map_update_smul, smul_comm]
            rw [hs1, hs2, smul_add]
            rfl
          map_eq_zero_of_eq' := fun v a b hv hab ↦ by
            have hlt_case : ∀ {a b : Fin (n + 2)}, a < b → v a = v b →
                (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • ⁅v i, α (i.removeNth v)⁆) +
                  ∑ p : { p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2 },
                    (-1 : ℤ) ^ (p.val.1.val + p.val.2.val) •
                      α (Matrix.vecCons ⁅v p.val.1, v p.val.2⁆
                        (removeTwo p.val.1 p.val.2 p.property v)) = 0 := by
              intro a b hlt hveq
              have hs1 : ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • ⁅v i, α (i.removeNth v)⁆ = 0 := by
                refine Finset.sum_involution (fun i _ ↦ Equiv.swap a b i) ?_ ?_
                  (fun _ _ ↦ Finset.mem_univ _) (fun i _ ↦ Equiv.swap_apply_self a b i)
                · intro i _
                  by_cases hia : i = a
                  · subst hia
                    rw [Equiv.swap_apply_left, hveq,
                      alternating_removeNth_eq_of_eq α v hlt hveq, lie_smul, smul_smul,
                      ← pow_add, ← add_smul, neg_one_pow_add_eq_zero (by omega), zero_smul]
                  · by_cases hib : i = b
                    · subst hib
                      rw [Equiv.swap_apply_right, ← hveq,
                        alternating_removeNth_eq_of_eq α v hlt hveq, lie_smul, smul_smul,
                        ← pow_add, add_comm, ← add_smul,
                        neg_one_pow_add_eq_zero (by omega), zero_smul]
                    · rw [Equiv.swap_apply_of_ne_of_ne hia hib,
                        removeNth_eq_zero_of_eq α hveq (ne_of_lt hlt) (Ne.symm hia) (Ne.symm hib),
                        lie_zero, smul_zero, add_zero]
                · intro i _ hne hfix
                  by_cases hia : i = a
                  · subst hia; rw [Equiv.swap_apply_left] at hfix; exact ne_of_lt hlt hfix.symm
                  · by_cases hib : i = b
                    · subst hib; rw [Equiv.swap_apply_right] at hfix; exact ne_of_lt hlt hfix
                    · exact hne (by
                        rw [removeNth_eq_zero_of_eq α hveq (ne_of_lt hlt) (Ne.symm hia)
                          (Ne.symm hib), lie_zero, smul_zero])
              rw [hs1, pair_sum_eq_zero_of_eq α hlt hveq, add_zero]
            rcases lt_or_gt_of_ne hab with hlt | hgt
            · exact hlt_case hlt hv
            · exact hlt_case hgt hv.symm }
      map_add' := fun α β ↦ by
        ext v
        change (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • ⁅v i, α _ + β _⁆) +
            ∑ p, _ • (α _ + β _) =
          ((∑ i, _ • ⁅v i, α _⁆) + ∑ p, _ • α _) + ((∑ i, _ • ⁅v i, β _⁆) + ∑ p, _ • β _)
        simp only [lie_add, smul_add, Finset.sum_add_distrib]
        abel
      map_smul' := fun r α ↦ by
        ext v
        change (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • ⁅v i, r • α _⁆) +
            ∑ p, _ • (r • α _) =
          r • ((∑ i, _ • ⁅v i, α _⁆) + ∑ p, _ • α _)
        simp only [lie_smul, smul_add, Finset.smul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _ }

@[simp]
lemma ceDifferential_zero_apply (α : cochain R L M 0) (v : Fin 1 → L) :
    ceDifferential R L M 0 α v = ⁅v 0, α Fin.elim0⁆ :=
  rfl

lemma ceDifferential_succ_apply (n : ℕ) (α : cochain R L M (n + 1)) (v : Fin (n + 2) → L) :
    ceDifferential R L M (n + 1) α v =
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • ⁅v i, α (i.removeNth v)⁆) +
      ∑ p : { p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2 },
        (-1 : ℤ) ^ (p.val.1.val + p.val.2.val) •
          α (Matrix.vecCons ⁅v p.val.1, v p.val.2⁆ (removeTwo p.val.1 p.val.2 p.property v)) :=
  rfl

/-- For a trivial module, the first sum in `ceDifferential (n + 1)` vanishes. -/
lemma ceDifferential_succ_apply_of_isTrivial [LieModule.IsTrivial L M] (n : ℕ)
    (α : cochain R L M (n + 1)) (v : Fin (n + 2) → L) :
    ceDifferential R L M (n + 1) α v =
      ∑ p : { p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2 },
        (-1 : ℤ) ^ (p.val.1.val + p.val.2.val) •
          α (Matrix.vecCons ⁅v p.val.1, v p.val.2⁆ (removeTwo p.val.1 p.val.2 p.property v)) := by
  simp [ceDifferential_succ_apply, trivial_lie_zero]

end Basic

end LieModule.Cohomology
