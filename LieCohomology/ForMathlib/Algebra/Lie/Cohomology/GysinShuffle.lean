/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Alternating.DomCoprod

/-!
# Canonical `(2, n)`-shuffles for sorted pairs

Constructs the bijection `pairShuffleEquiv n` between sorted pairs `p.1 < p.2` in `Fin (n + 2)`
and `(2, n)`-shuffles `Equiv.Perm.ModSumCongr (Fin 2) (Fin n)`, and computes the sign
`(-1 : ℤˣ) ^ (p.1 + p.2 - 1)` directly via the factorization
`insertAtZero i * liftSuccPerm (insertAtZero j')`:

* `LieModule.Cohomology.pairShuffle`
* `LieModule.Cohomology.pairShuffle_sign`
* `LieModule.Cohomology.pairShuffle_inl_zero`
* `LieModule.Cohomology.pairShuffle_inl_one`
* `LieModule.Cohomology.pairShuffle_inr`
* `LieModule.Cohomology.pairShuffleEquiv`
-/

@[expose] public section

namespace LieModule.Cohomology

/-- Permutation of `Fin (m + 1)` sending `0 ↦ k` and `t.succ ↦ k.succAbove t`. -/
def insertAtZero {m : ℕ} (k : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) :=
  let toFun : Fin (m + 1) → Fin (m + 1) := Fin.cases k k.succAbove
  let invFun : Fin (m + 1) → Fin (m + 1) := fun x ↦
    if h : x = k then 0
    else if hlt : x.val < k.val then (⟨x.val, by omega⟩ : Fin m).succ
    else (⟨x.val - 1, by omega⟩ : Fin m).succ
  { toFun := toFun
    invFun := invFun
    left_inv := fun x ↦ by
      cases x using Fin.cases with
      | zero => simp [toFun, invFun]
      | succ t =>
        change (if h : k.succAbove t = k then 0
          else if hlt : (k.succAbove t).val < k.val then
            (⟨(k.succAbove t).val, by omega⟩ : Fin m).succ
          else (⟨(k.succAbove t).val - 1, by omega⟩ : Fin m).succ) = t.succ
        rw [dite_eq_right (k.succAbove_ne t)]
        have hsv : (k.succAbove t).val = if t.val < k.val then t.val else t.val + 1 := by
          unfold Fin.succAbove
          by_cases hlt : t.castSucc < k
          · rw [ite_eq_left hlt, ite_eq_left (by simpa [Fin.lt_def] using hlt)]; rfl
          · rw [ite_eq_right hlt, ite_eq_right (by simpa [Fin.lt_def] using hlt)]; rfl
        by_cases hlt : t.val < k.val
        · have hv : (k.succAbove t).val < k.val := by rw [hsv, ite_eq_left hlt]; exact hlt
          rw [dite_eq_left hv]; ext; simp [hsv, ite_eq_left hlt]
        · have hv : ¬(k.succAbove t).val < k.val := by rw [hsv, ite_eq_right hlt]; omega
          rw [dite_eq_right hv]; ext; simp [hsv, ite_eq_right hlt]
    right_inv := fun x ↦ by
      dsimp only [toFun, invFun]
      by_cases h : x = k
      · subst h; simp
      · rw [dite_eq_right h]
        have hne : x.val ≠ k.val := fun he ↦ h (Fin.ext he)
        by_cases hlt : x.val < k.val
        · rw [dite_eq_left hlt]
          change k.succAbove ⟨x.val, _⟩ = x
          unfold Fin.succAbove
          rw [ite_eq_left (by change x.val < k.val; exact hlt)]; rfl
        · rw [dite_eq_right hlt]
          change k.succAbove ⟨x.val - 1, _⟩ = x
          unfold Fin.succAbove
          rw [ite_eq_right (by change ¬x.val - 1 < k.val; omega)]
          ext; change x.val - 1 + 1 = x.val; omega }

private lemma insertAtZero_zero {m : ℕ} (k : Fin (m + 1)) : insertAtZero k 0 = k := rfl

private lemma insertAtZero_succ {m : ℕ} (k : Fin (m + 1)) (t : Fin m) :
    insertAtZero k t.succ = k.succAbove t := rfl

private lemma sign_insertAtZero {m : ℕ} (k : Fin (m + 1)) :
    Equiv.Perm.sign (insertAtZero k) = (-1 : ℤˣ) ^ k.val := by
  induction k using Fin.induction with
  | zero =>
    have h1 : insertAtZero (0 : Fin (m + 1)) = 1 := by
      ext x; cases x using Fin.cases with
      | zero => rfl
      | succ t => simp [insertAtZero_succ]
    simp [h1]
  | succ j ih =>
    have hfac : insertAtZero j.succ = Equiv.swap j.castSucc j.succ * insertAtZero j.castSucc := by
      ext x
      cases x using Fin.cases with
      | zero => simp [insertAtZero_zero, Equiv.swap_apply_left]
      | succ t =>
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, insertAtZero_succ]
        apply congrArg Fin.val
        unfold Fin.succAbove
        by_cases h1 : t.castSucc < j.castSucc
        · have h2 : t.castSucc < j.succ := lt_trans h1 Fin.castSucc_lt_succ
          rw [ite_eq_left h2, ite_eq_left h1]
          exact (Equiv.swap_apply_of_ne_of_ne (ne_of_lt h1) (ne_of_lt h2)).symm
        · rw [ite_eq_right h1]
          by_cases h2 : t.castSucc = j.castSucc
          · rw [h2, ite_eq_left Fin.castSucc_lt_succ]
            have ht : t = j := Fin.castSucc_injective _ h2
            subst ht
            exact (Equiv.swap_apply_right t.castSucc t.succ).symm
          · have hgt : j.castSucc < t.castSucc := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
            have h3 : ¬t.castSucc < j.succ := by
              intro hlt; have : t.val < j.val + 1 := Fin.lt_def.mp hlt
              have : j.val < t.val := Fin.lt_def.mp hgt; omega
            rw [ite_eq_right h3]
            have hne1 : t.succ ≠ j.castSucc := fun he ↦ by
              have := congrArg Fin.val he; simp at this
              have : j.val < t.val := Fin.lt_def.mp hgt; omega
            have hne2 : t.succ ≠ j.succ := fun he ↦ by
              have := congrArg Fin.val he; simp at this
              have : j.val < t.val := Fin.lt_def.mp hgt; omega
            exact (Equiv.swap_apply_of_ne_of_ne hne1 hne2).symm
    have hne : j.castSucc ≠ j.succ := ne_of_lt Fin.castSucc_lt_succ
    rw [hfac, map_mul, Equiv.Perm.sign_swap hne, ih]
    simp [pow_succ, mul_comm]

/-- Lift a permutation of `Fin (m + 1)` to `Fin (m + 2)` fixing `0`. -/
def liftSuccPerm {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) : Equiv.Perm (Fin (m + 2)) where
  toFun := Fin.cases 0 (fun t ↦ (σ t).succ)
  invFun := Fin.cases 0 (fun t ↦ (σ.symm t).succ)
  left_inv x := by cases x using Fin.cases <;> simp
  right_inv x := by cases x using Fin.cases <;> simp

private lemma liftSuccPerm_mul {m : ℕ} (σ τ : Equiv.Perm (Fin (m + 1))) :
    liftSuccPerm (σ * τ) = liftSuccPerm σ * liftSuccPerm τ := by
  ext x; cases x using Fin.cases <;> rfl

private lemma liftSuccPerm_swap {m : ℕ} (a b : Fin (m + 1)) :
    liftSuccPerm (Equiv.swap a b) = Equiv.swap a.succ b.succ := by
  ext x; cases x using Fin.cases with
  | zero =>
    exact congrArg Fin.val
      (Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a).symm (Fin.succ_ne_zero b).symm).symm
  | succ t =>
    apply congrArg Fin.val
    change (Equiv.swap a b t).succ = Equiv.swap a.succ b.succ t.succ
    by_cases ha : t = a
    · subst ha; simp [Equiv.swap_apply_left]
    · by_cases hb : t = b
      · subst hb; simp [Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb,
          Equiv.swap_apply_of_ne_of_ne ((Fin.succ_injective _).ne ha)
            ((Fin.succ_injective _).ne hb)]

private lemma sign_liftSuccPerm {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    Equiv.Perm.sign (liftSuccPerm σ) = Equiv.Perm.sign σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    have h1 : liftSuccPerm (1 : Equiv.Perm (Fin (m + 1))) = 1 := by
      ext x; cases x using Fin.cases <;> rfl
    simp [h1]
  | swap_mul a b τ hab ih =>
    rw [liftSuccPerm_mul, liftSuccPerm_swap, map_mul, map_mul,
      Equiv.Perm.sign_swap ((Fin.succ_injective _).ne hab),
      Equiv.Perm.sign_swap hab, ih]

/-- For a sorted pair `p = (i, j)` with `i < j` in `Fin (n + 2)`, the unique `j' : Fin (n + 1)`
satisfying `i.succAbove j' = j`. -/
def pairRightIdx {n : ℕ} (p : { p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2 }) :
    Fin (n + 1) :=
  ⟨p.val.2.val - 1, by have := Fin.lt_def.mp p.property; have := p.val.2.isLt; omega⟩

private lemma succAbove_pairRightIdx {n : ℕ}
    (p : { p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2 }) :
    p.val.1.succAbove (pairRightIdx p) = p.val.2 := by
  ext
  unfold Fin.succAbove pairRightIdx
  have hlt : p.val.1.val < p.val.2.val := Fin.lt_def.mp p.property
  rw [ite_eq_right (by change ¬p.val.2.val - 1 < p.val.1.val; omega)]
  change p.val.2.val - 1 + 1 = p.val.2.val; omega

/-- Canonical `(2, n)`-shuffle permutation in `Equiv.Perm (Fin 2 ⊕ Fin n)` sending
`inl 0 ↦ i`, `inl 1 ↦ j`, and `inr k ↦ removeTwo i j hij k`. -/
def pairShuffle {n : ℕ} (p : { p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2 }) :
    Equiv.Perm (Fin 2 ⊕ Fin n) :=
  (finSumFinEquiv.trans (finCongr (Nat.add_comm 2 n))).permCongr.symm
    (insertAtZero p.val.1 * liftSuccPerm (insertAtZero (pairRightIdx p)))

lemma pairShuffle_sign {n : ℕ} (p : { p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2 }) :
    Equiv.Perm.sign (pairShuffle p) = (-1 : ℤˣ) ^ (p.val.1.val + p.val.2.val - 1) := by
  unfold pairShuffle
  rw [show (finSumFinEquiv.trans (finCongr (Nat.add_comm 2 n))).permCongr.symm =
      (finSumFinEquiv.trans (finCongr (Nat.add_comm 2 n))).symm.permCongr from rfl,
    Equiv.Perm.sign_permCongr, map_mul, sign_insertAtZero, sign_liftSuccPerm,
    sign_insertAtZero, ← pow_add]
  congr 1
  change p.val.1.val + (p.val.2.val - 1) = p.val.1.val + p.val.2.val - 1
  have := Fin.lt_def.mp p.property; omega

private lemma pairShuffle_eval {n : ℕ} (p : { p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2 })
    (x : Fin 2 ⊕ Fin n) :
    finCongr (Nat.add_comm 2 n) (finSumFinEquiv (pairShuffle p x)) =
      insertAtZero p.val.1
        (liftSuccPerm (insertAtZero (pairRightIdx p))
          (finCongr (Nat.add_comm 2 n) (finSumFinEquiv x))) := by
  unfold pairShuffle
  change (finSumFinEquiv.trans (finCongr (Nat.add_comm 2 n)))
    ((finSumFinEquiv.trans (finCongr (Nat.add_comm 2 n))).symm _) = _
  exact Equiv.apply_symm_apply _ _

lemma pairShuffle_inl_zero {n : ℕ} (p : { p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2 }) :
    finCongr (Nat.add_comm 2 n) (finSumFinEquiv (pairShuffle p (Sum.inl 0))) = p.val.1 := by
  rw [pairShuffle_eval]
  have h0 : finCongr (Nat.add_comm 2 n) (finSumFinEquiv (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin n)) =
      0 := by ext; simp
  rw [h0]; rfl

lemma pairShuffle_inl_one {n : ℕ} (p : { p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2 }) :
    finCongr (Nat.add_comm 2 n) (finSumFinEquiv (pairShuffle p (Sum.inl 1))) = p.val.2 := by
  rw [pairShuffle_eval]
  have h1 : finCongr (Nat.add_comm 2 n) (finSumFinEquiv (Sum.inl (1 : Fin 2) : Fin 2 ⊕ Fin n)) =
      (0 : Fin (n + 1)).succ := by ext; simp
  rw [h1]
  change insertAtZero p.val.1 (insertAtZero (pairRightIdx p) 0).succ = p.val.2
  rw [insertAtZero_zero, insertAtZero_succ, succAbove_pairRightIdx]

lemma pairShuffle_inr {n : ℕ} (p : { p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2 })
    (k : Fin n) :
    finCongr (Nat.add_comm 2 n) (finSumFinEquiv (pairShuffle p (Sum.inr k))) =
      p.val.2.succAbove
        ((⟨p.val.1.val, Nat.lt_of_lt_of_le p.property (Nat.lt_succ_iff.mp p.val.2.isLt)⟩ :
          Fin (n + 1)).succAbove k) := by
  rw [pairShuffle_eval]
  have hk : finCongr (Nat.add_comm 2 n) (finSumFinEquiv (Sum.inr k : Fin 2 ⊕ Fin n)) =
      k.succ.succ := by
    ext; simp [finSumFinEquiv_apply_right]
  rw [hk]
  change p.val.1.succAbove ((pairRightIdx p).succAbove k) = _
  have hsv : ∀ {m : ℕ} (q : Fin (m + 1)) (t : Fin m),
      (q.succAbove t).val = if t.val < q.val then t.val else t.val + 1 := fun q t ↦ by
    unfold Fin.succAbove
    by_cases h : t.castSucc < q
    · rw [ite_eq_left h, ite_eq_left (by simpa [Fin.lt_def] using h)]; rfl
    · rw [ite_eq_right h, ite_eq_right (by simpa [Fin.lt_def] using h)]; rfl
  ext
  rw [hsv, hsv, hsv, hsv]
  change (if (if k.val < p.val.2.val - 1 then k.val else k.val + 1) < p.val.1.val
      then (if k.val < p.val.2.val - 1 then k.val else k.val + 1)
      else (if k.val < p.val.2.val - 1 then k.val else k.val + 1) + 1) =
    if (if k.val < p.val.1.val then k.val else k.val + 1) < p.val.2.val
      then (if k.val < p.val.1.val then k.val else k.val + 1)
      else (if k.val < p.val.1.val then k.val else k.val + 1) + 1
  have hlt : p.val.1.val < p.val.2.val := Fin.lt_def.mp p.property
  split_ifs <;> omega

/-- Bijection between sorted pairs `p.1 < p.2` in `Fin (n + 2)` and `(2, n)`-shuffles. -/
noncomputable def pairShuffleEquiv (n : ℕ) :
    { p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2 } ≃ Equiv.Perm.ModSumCongr (Fin 2) (Fin n) := by
  let f : { p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2 } →
      Equiv.Perm.ModSumCongr (Fin 2) (Fin n) := fun p ↦ Quotient.mk'' (pairShuffle p)
  have hpair_set : ∀ (p : { p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2 })
      (τ : Equiv.Perm (Fin 2 ⊕ Fin n)),
      Quotient.mk'' τ = f p →
      ∀ x ∈ ({finCongr (Nat.add_comm 2 n) (finSumFinEquiv (τ (Sum.inl 0))),
              finCongr (Nat.add_comm 2 n) (finSumFinEquiv (τ (Sum.inl 1)))} :
              Finset (Fin (n + 2))), x = p.val.1 ∨ x = p.val.2 := by
    intro p τ hq x hx
    rw [Quotient.eq] at hq
    rw [QuotientGroup.leftRel_apply] at hq
    obtain ⟨⟨sl, sr⟩, h⟩ := hq
    have hτ : τ = pairShuffle p * (Equiv.Perm.sumCongr sl sr)⁻¹ := by
      have hp : pairShuffle p = τ * Equiv.Perm.sumCongr sl sr :=
        eq_mul_of_inv_mul_eq h.symm
      rw [hp, mul_inv_cancel_right]
    have hτ' : τ = pairShuffle p * Equiv.Perm.sumCongr sl⁻¹ sr⁻¹ := by
      rw [hτ]; congr 1
    subst hτ'
    have hval : ∀ a : Fin 2,
        finCongr (Nat.add_comm 2 n) (finSumFinEquiv (pairShuffle p (Sum.inl a))) = p.val.1 ∨
        finCongr (Nat.add_comm 2 n) (finSumFinEquiv (pairShuffle p (Sum.inl a))) = p.val.2 :=
      fun a ↦ by
        fin_cases a
        · left; exact pairShuffle_inl_zero p
        · right; exact pairShuffle_inl_one p
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hval (sl⁻¹ 0)
    · exact hval (sl⁻¹ 1)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro p q heq
    have hq : Quotient.mk'' (pairShuffle p) = f q := heq
    have h0 := hpair_set q (pairShuffle p) hq
      (finCongr (Nat.add_comm 2 n) (finSumFinEquiv (pairShuffle p (Sum.inl 0)))) (by simp)
    have h1 := hpair_set q (pairShuffle p) hq
      (finCongr (Nat.add_comm 2 n) (finSumFinEquiv (pairShuffle p (Sum.inl 1)))) (by simp)
    rw [pairShuffle_inl_zero] at h0; rw [pairShuffle_inl_one] at h1
    have hp_lt := p.property; have hq_lt := q.property
    apply Subtype.ext; apply Prod.ext
    · rcases h0 with h0 | h0
      · exact h0
      · rcases h1 with h1 | h1
        · exact absurd (lt_trans hp_lt (h1 ▸ h0 ▸ hq_lt)) (lt_irrefl _)
        · exact absurd (h0.trans h1.symm) (ne_of_lt hp_lt)
    · rcases h1 with h1 | h1
      · rcases h0 with h0 | h0
        · exact absurd (h0.trans h1.symm) (ne_of_lt hp_lt)
        · exact absurd (lt_trans hp_lt (h1 ▸ h0 ▸ hq_lt)) (lt_irrefl _)
      · exact h1
  · intro σ
    induction σ using Quotient.inductionOn with | _ τ
    let e : Fin 2 ⊕ Fin n ≃ Fin (n + 2) :=
      finSumFinEquiv.trans (finCongr (Nat.add_comm 2 n))
    let a := e (τ (Sum.inl 0))
    let b := e (τ (Sum.inl 1))
    have hab : a ≠ b := fun h ↦ by
      have := τ.injective (e.injective h); cases this
    let p : { p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2 } :=
      if h : a < b then ⟨(a, b), h⟩ else ⟨(b, a), lt_of_le_of_ne (not_lt.mp h) hab.symm⟩
    refine ⟨p, ?_⟩
    have hrel : (pairShuffle p)⁻¹ * τ ∈ (Equiv.Perm.sumCongrHom (Fin 2) (Fin n)).range →
        (Quotient.mk'' (pairShuffle p) : Equiv.Perm.ModSumCongr (Fin 2) (Fin n)) =
          Quotient.mk'' τ := fun hmem ↦
      Quotient.sound (QuotientGroup.leftRel_apply.mpr hmem)
    refine hrel ?_
    let d : Equiv.Perm (Fin 2 ⊕ Fin n) := (pairShuffle p)⁻¹ * τ
    have hd_inl : ∀ x : Fin 2, ∃ y : Fin 2, d (Sum.inl x) = Sum.inl y := fun x ↦ by
      have hx : e (τ (Sum.inl x)) = p.val.1 ∨ e (τ (Sum.inl x)) = p.val.2 := by
        dsimp only [p]
        fin_cases x <;> split_ifs <;> simp [a, b]
      have hpe : ∀ y : Fin 2, e (pairShuffle p (Sum.inl y)) = if y = 0 then p.val.1 else p.val.2 :=
        fun y ↦ by
          fin_cases y
          · exact pairShuffle_inl_zero p
          · exact pairShuffle_inl_one p
      rcases hx with hx | hx
      · refine ⟨0, ?_⟩
        apply (pairShuffle p).injective
        simp [d, e.injective (hx.trans (hpe 0).symm)]
      · refine ⟨1, ?_⟩
        apply (pairShuffle p).injective
        simp [d, e.injective (hx.trans (hpe 1).symm)]
    have hsurj : Function.Bijective (fun x : Fin 2 ↦ Classical.choose (hd_inl x)) := by
      refine Finite.injective_iff_bijective.mp fun x₁ x₂ h ↦ ?_
      have heq : d (Sum.inl x₁) = d (Sum.inl x₂) :=
        (Classical.choose_spec (hd_inl x₁)).trans
          (by rw [show Classical.choose (hd_inl x₁) = Classical.choose (hd_inl x₂) from h]
              exact (Classical.choose_spec (hd_inl x₂)).symm)
      exact Sum.inl.inj (d.injective heq)
    have hd_inr : ∀ k : Fin n, ∃ l : Fin n, d (Sum.inr k) = Sum.inr l := fun k ↦ by
      cases hdk : d (Sum.inr k) with
      | inl y =>
        obtain ⟨x', hx'⟩ := hsurj.2 y
        have hspec : d (Sum.inl x') = Sum.inl y := by
          dsimp only at hx'; rw [Classical.choose_spec (hd_inl x'), hx']
        exact absurd (d.injective (hspec.trans hdk.symm)) (by simp)
      | inr l => exact ⟨l, rfl⟩
    let sl : Equiv.Perm (Fin 2) := Equiv.ofBijective (fun x ↦ Classical.choose (hd_inl x)) hsurj
    let sr : Equiv.Perm (Fin n) := Equiv.ofBijective (fun k ↦ Classical.choose (hd_inr k))
      (Finite.injective_iff_bijective.mp fun k₁ k₂ h ↦ by
        have heq : d (Sum.inr k₁) = d (Sum.inr k₂) :=
          (Classical.choose_spec (hd_inr k₁)).trans
            (by rw [show Classical.choose (hd_inr k₁) = Classical.choose (hd_inr k₂) from h]
                exact (Classical.choose_spec (hd_inr k₂)).symm)
        exact Sum.inr.inj (d.injective heq))
    refine ⟨(sl, sr), ?_⟩
    ext w; cases w with
    | inl x => exact (Classical.choose_spec (hd_inl x)).symm
    | inr k => exact (Classical.choose_spec (hd_inr k)).symm


end LieModule.Cohomology
