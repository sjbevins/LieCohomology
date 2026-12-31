/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Literature.Common

/-!
# Tirao's refined lower bound for Dani–Mainkar Lie algebras

Proves `DaniMainkar.totalBetti_ge_tirao` (Tirao 2000) over every field `k` (including graphs with
isolated vertices): `b(G, 1) ≥ 2^{|E| + ⌊(|V| + 1) / 2⌋}`.
-/

@[expose] public section

universe u

namespace DaniMainkar

open LieCohomology.Compute DaniMainkar.Literature

section TiraoBound

/-- Multiplication on Gaussian integers `ℤ × ℤ`. -/
private def gMul (a b : ℤ × ℤ) : ℤ × ℤ :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- Powers of the imaginary unit `i = (0, 1)` in `ℤ × ℤ`. -/
private def iPow : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => gMul (iPow n) (0, 1)

private lemma iPow_add (a b : ℕ) : iPow (a + b) = gMul (iPow a) (iPow b) := by
  induction b with
  | zero => simp [iPow, gMul]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, iPow, ih, iPow]
    dsimp [gMul]; ext <;> ring

private lemma iPow_norm_eq_one (w : ℕ) : |(iPow w).1| + |(iPow w).2| = 1 := by
  have hmod : ∀ n : ℕ, iPow (n + 4) = iPow n := fun n ↦ by simp [iPow, gMul]
  have haux : ∀ n : ℕ, iPow n = iPow (n % 4) := fun n ↦ by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases h : n < 4
      · rw [Nat.mod_eq_of_lt h]
      · have h1 := hmod (n - 4)
        rw [show n - 4 + 4 = n by omega] at h1
        rw [h1, ih (n - 4) (by omega), show (n - 4) % 4 = n % 4 by omega]
  rw [haux w]
  have hlt : w % 4 < 4 := Nat.mod_lt w (by decide)
  interval_cases w % 4 <;> decide

/-- Gaussian-integer power `(1 - i)^m * 2^z`. -/
private def tiraoProd : ℕ → ℕ → ℤ × ℤ
  | 0, z => ((2 : ℤ) ^ z, 0)
  | m + 1, z => gMul (tiraoProd m z) (1, -1)

private lemma tiraoProd_succ_right (m z : ℕ) :
    tiraoProd m (z + 1) = gMul (tiraoProd m z) (2, 0) := by
  induction m with
  | zero => ext <;> simp [tiraoProd, gMul, pow_succ]
  | succ m ih => rw [tiraoProd, ih, tiraoProd]; ext <;> dsimp [gMul] <;> ring

private lemma tiraoProd_l1_norm (m z : ℕ) :
    |(tiraoProd m z).1| + |(tiraoProd m z).2| = (2 : ℤ) ^ (z + (m + 1) / 2) := by
  have h4 : ∀ n : ℕ, tiraoProd (n + 4) z = gMul (tiraoProd n z) (-4, 0) := fun n ↦ by
    dsimp only [tiraoProd, gMul]; exact Prod.ext (by ring) (by ring)
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m < 4
    · have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ z := by positivity
      interval_cases m
      · simp [tiraoProd]
      · simp [tiraoProd, gMul, pow_succ]; ring
      · simp only [tiraoProd, gMul, pow_succ, Nat.reduceAdd, Nat.reduceDiv]
        have h1 : (2 ^ z * 1 - 0 * -1) * 1 - (2 ^ z * -1 + 0 * 1) * -1 = (0 : ℤ) := by ring
        have h2 : (2 ^ z * 1 - 0 * -1) * -1 + (2 ^ z * -1 + 0 * 1) * 1 = -(2 ^ z * 2) := by ring
        rw [h1, h2, abs_zero, zero_add, abs_neg, abs_of_nonneg (by positivity)]
      · simp only [tiraoProd, gMul, pow_succ, Nat.reduceAdd, Nat.reduceDiv]
        have h1 : ((2 ^ z * 1 - 0 * -1) * 1 - (2 ^ z * -1 + 0 * 1) * -1) * 1 -
            ((2 ^ z * 1 - 0 * -1) * -1 + (2 ^ z * -1 + 0 * 1) * 1) * -1 = -(2 ^ z * 2) := by ring
        have h2 : ((2 ^ z * 1 - 0 * -1) * 1 - (2 ^ z * -1 + 0 * 1) * -1) * -1 +
            ((2 ^ z * 1 - 0 * -1) * -1 + (2 ^ z * -1 + 0 * 1) * 1) * 1 = -(2 ^ z * 2) := by ring
        rw [h1, h2, abs_neg, abs_of_nonneg (by positivity)]; ring
    · rw [show m = (m - 4) + 4 by omega, h4 (m - 4)]
      have hih := ih (m - 4) (by omega)
      have heq : gMul (tiraoProd (m - 4) z) (-4, 0) =
          (-(4 * (tiraoProd (m - 4) z).1), -(4 * (tiraoProd (m - 4) z).2)) := by
        ext <;> dsimp [gMul] <;> ring
      rw [heq, abs_neg, abs_neg, abs_mul, abs_mul,
        show |(4 : ℤ)| = 4 by norm_num, ← mul_add, hih,
        show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add]
      congr 1; omega

/-- Powerset evaluation of `∑ S, (-1)^|S| * i^{wt(S)} = (1 - i)^|V| * 2^|E|`. -/
private lemma tirao_powerset_sum {V : Type u} [LinearOrder V]
    (G : SimpleGraph V) (A : Finset (V ⊕ OrderedEdge G)) :
    ∑ S ∈ A.powerset, ((-1 : ℤ) ^ S.card * (iPow (S.sum (genWeight G))).1,
                       (-1 : ℤ) ^ S.card * (iPow (S.sum (genWeight G))).2) =
    tiraoProd (A.filter (fun x ↦ x.isLeft)).card (A.filter (fun x ↦ x.isRight)).card := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [tiraoProd, iPow]
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union (Finset.disjoint_left.mpr fun S h1 h2 ↦ by
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp h2
      exact ha (Finset.mem_powerset.mp h1 (Finset.mem_insert_self a T)))]
    rw [Finset.sum_image (fun T₁ hT₁ T₂ hT₂ heq ↦ by
      have h1 : a ∉ T₁ := fun h ↦ ha (Finset.mem_powerset.mp hT₁ h)
      have h2 : a ∉ T₂ := fun h ↦ ha (Finset.mem_powerset.mp hT₂ h)
      rw [← Finset.erase_insert h1, heq, Finset.erase_insert h2])]
    have hsum_ins : ∑ T ∈ s.powerset,
        ((-1 : ℤ) ^ (insert a T).card * (iPow ((insert a T).sum (genWeight G))).1,
         (-1 : ℤ) ^ (insert a T).card * (iPow ((insert a T).sum (genWeight G))).2) =
        ∑ T ∈ s.powerset, gMul
          ((-1 : ℤ) ^ T.card * (iPow (T.sum (genWeight G))).1,
           (-1 : ℤ) ^ T.card * (iPow (T.sum (genWeight G))).2)
          (-(iPow (genWeight G a)).1, -(iPow (genWeight G a)).2) :=
      Finset.sum_congr rfl fun T hT ↦ by
        have haT : a ∉ T := fun h ↦ ha (Finset.mem_powerset.mp hT h)
        rw [Finset.card_insert_of_notMem haT, Finset.sum_insert haT, pow_succ,
          add_comm (genWeight G a), iPow_add]
        ext <;> dsimp [gMul] <;> ring
    have hlin : ∀ (t : Finset (Finset (V ⊕ OrderedEdge G)))
        (f : Finset (V ⊕ OrderedEdge G) → ℤ × ℤ) (v : ℤ × ℤ),
        ∑ T ∈ t, gMul (f T) v = gMul (∑ T ∈ t, f T) v := fun t f v ↦ by
      induction t using Finset.induction_on with
      | empty => ext <;> simp [gMul]
      | insert x t hx iht =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx, iht]; ext <;> dsimp [gMul] <;> ring
    have hadd_g : ∀ v w : ℤ × ℤ, v + gMul v w = gMul v ((1, 0) + w) := fun v w ↦ by
      ext <;> dsimp [gMul] <;> ring
    rw [hsum_ins, hlin, hadd_g, ih]
    cases a with
    | inl v =>
      rw [Finset.filter_insert, Finset.filter_insert]
      simp only [Sum.isLeft_inl, Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp [ha])]
      ext <;> simp [genWeight, iPow, gMul, tiraoProd]
    | inr e =>
      rw [Finset.filter_insert, Finset.filter_insert]
      simp only [Sum.isLeft_inr, Sum.isRight_inr, Bool.false_eq_true, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp [ha]), tiraoProd_succ_right]
      ext <;> simp [genWeight, iPow, gMul]

/-- Triangle inequality for the `L¹` norm of a Gaussian-integer sum. -/
private lemma tirao_gauss_triangle {α : Type*} (s : Finset α) (c : α → ℤ) (w : α → ℕ) :
    |(∑ x ∈ s, (c x * (iPow (w x)).1, c x * (iPow (w x)).2)).1| +
    |(∑ x ∈ s, (c x * (iPow (w x)).1, c x * (iPow (w x)).2)).2| ≤ ∑ x ∈ s, |c x| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    have h1 := abs_add_le (c x * (iPow (w x)).1)
      (∑ y ∈ s, (c y * (iPow (w y)).1, c y * (iPow (w y)).2)).1
    have h2 := abs_add_le (c x * (iPow (w x)).2)
      (∑ y ∈ s, (c y * (iPow (w y)).1, c y * (iPow (w y)).2)).2
    have hterm : |c x * (iPow (w x)).1| + |c x * (iPow (w x)).2| = |c x| := by
      rw [abs_mul, abs_mul, ← mul_add, iPow_norm_eq_one (w x), mul_one]
    change |c x * (iPow (w x)).1 + _| + |c x * (iPow (w x)).2 + _| ≤ _
    omega

/-- Weight-stratified alternating Euler characteristic identity in `ℤ × ℤ`. -/
private lemma tirao_euler_gauss_sum {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    let I := V ⊕ₗ OrderedEdge G
    let d := Fintype.card V + Fintype.card (OrderedEdge G)
    let W := Fintype.card V + 2 * Fintype.card (OrderedEdge G)
    let dimW (p : ℕ) (w : ℕ) :=
      Fintype.card { S : CochainIdx I p // subsetWeightLex G S.val = w }
    let c (w : ℕ) : ℤ := ∑ p ∈ Finset.range (d + 1), (-1 : ℤ) ^ p * (dimW p w : ℤ)
    ∑ w ∈ Finset.range (W + 1), (c w * (iPow w).1, c w * (iPow w).2) =
      tiraoProd (Fintype.card V) (Fintype.card (OrderedEdge G)) := by
  classical
  intro I d W dimW c
  have hd_eq : Fintype.card I = d := (Fintype.card_congr toLex.symm).trans Fintype.card_sum
  have hwt_le : ∀ S : Finset I, subsetWeightLex G S ≤ W := fun S ↦
    calc subsetWeightLex G S
        ≤ ∑ x : I, genWeight G (ofLex x) := Finset.sum_le_sum_of_subset (Finset.subset_univ S)
      _ = ∑ x : V ⊕ OrderedEdge G, genWeight G x :=
          (Equiv.sum_comp toLex (fun x ↦ genWeight G (ofLex x))).symm
      _ = W := by rw [Fintype.sum_sum_type]; simp [genWeight, W, mul_comm]
  have hL_card : ((Finset.univ : Finset (V ⊕ OrderedEdge G)).filter (fun x ↦ x.isLeft)).card =
      Fintype.card V := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ match x, hx with | Sum.inl v, _ => v
        invFun := fun v ↦ ⟨Sum.inl v, rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ by cases x <;> simp at hx ⊢
        right_inv := fun _ ↦ rfl }
  have hR_card : ((Finset.univ : Finset (V ⊕ OrderedEdge G)).filter (fun x ↦ x.isRight)).card =
      Fintype.card (OrderedEdge G) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ match x, hx with | Sum.inr e, _ => e
        invFun := fun e ↦ ⟨Sum.inr e, rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ by cases x <;> simp at hx ⊢
        right_inv := fun _ ↦ rfl }
  have hprod := tirao_powerset_sum G Finset.univ
  rw [hL_card, hR_card] at hprod
  rw [← hprod]
  have hterm : ∀ w ∈ Finset.range (W + 1),
      (c w * (iPow w).1, c w * (iPow w).2) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset I ↦ subsetWeightLex G S = w),
        ((-1 : ℤ) ^ S.card * (iPow (subsetWeightLex G S)).1,
         (-1 : ℤ) ^ S.card * (iPow (subsetWeightLex G S)).2) := fun w _ ↦ by
    have h1 : ∀ p : ℕ, (dimW p w : ℤ) =
        ∑ _S ∈ Finset.univ.filter (fun S : Finset I ↦ subsetWeightLex G S = w ∧ S.card = p),
          (1 : ℤ) := fun p ↦ by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]; norm_cast
      dsimp only [dimW]; rw [Fintype.card_subtype]
      exact Finset.card_bij (fun S _ ↦ S.val)
        (fun S hS ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hS).2, S.property⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun S hS ↦ let hm := (Finset.mem_filter.mp hS).2
          ⟨⟨S, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩)
    have hc_eq : c w = ∑ S ∈ Finset.univ.filter (fun S : Finset I ↦ subsetWeightLex G S = w),
        (-1 : ℤ) ^ S.card := by
      dsimp only [c]; simp_rw [h1, Finset.mul_sum, mul_one]
      have hpart : (Finset.univ.filter fun S : Finset I ↦ subsetWeightLex G S = w) =
          (Finset.range (d + 1)).biUnion fun p ↦
            Finset.univ.filter fun S : Finset I ↦ subsetWeightLex G S = w ∧ S.card = p := by
        ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_range]
        exact ⟨fun hw ↦ ⟨S.card, by have := Finset.card_le_univ S; rw [hd_eq] at this; omega,
          hw, rfl⟩, fun ⟨_, _, hw, _⟩ ↦ hw⟩
      rw [hpart, Finset.sum_biUnion (fun p₁ _ p₂ _ hne ↦ Finset.disjoint_left.mpr fun S h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2))]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun S hS ↦ by
        rw [(Finset.mem_filter.mp hS).2.2]
    rw [hc_eq]
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_mul] <;>
      exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]
  rw [Finset.sum_congr rfl hterm,
    ← Finset.sum_biUnion (fun w₁ _ w₂ _ hne ↦ Finset.disjoint_left.mpr fun S h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
  have hbi : (Finset.range (W + 1)).biUnion
      (fun w ↦ Finset.univ.filter fun S : Finset I ↦ subsetWeightLex G S = w) = Finset.univ := by
    ext S; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    exact ⟨subsetWeightLex G S, by have := hwt_le S; omega, rfl⟩
  rw [hbi, show (Finset.univ : Finset (V ⊕ OrderedEdge G)).powerset = Finset.univ by ext S; simp]
  refine Fintype.sum_equiv (Equiv.finsetCongr toLex.symm) _ _ fun S ↦ ?_
  have hc_s : ((Equiv.finsetCongr toLex.symm) S).card = S.card := by
    simp [Equiv.finsetCongr_apply, Finset.card_map]
  have hw_s : ((Equiv.finsetCongr toLex.symm) S).sum (genWeight G) = subsetWeightLex G S := by
    simp [Equiv.finsetCongr_apply, subsetWeightLex, Finset.sum_map]
  rw [hc_s, hw_s]

/-- Alternating sum of block-level Betti numbers equals the alternating sum of block dimensions. -/
private lemma tirao_weight_euler (d : ℕ) (dimW rkW : ℕ → ℕ)
    (hrd : rkW d = 0)
    (hle : ∀ p, rkW p + (match p with | 0 => 0 | q + 1 => rkW q) ≤ dimW p) :
    let betW (p : ℕ) := dimW p - rkW p - match p with | 0 => 0 | q + 1 => rkW q
    ∑ p ∈ Finset.range (d + 1), (-1 : ℤ) ^ p * (betW p : ℤ) =
      ∑ p ∈ Finset.range (d + 1), (-1 : ℤ) ^ p * (dimW p : ℤ) := by
  intro betW
  have hrel : ∀ p, (betW p : ℤ) = (dimW p : ℤ) - (rkW p : ℤ) -
      (match p with | 0 => (0 : ℤ) | q + 1 => (rkW q : ℤ)) := fun p ↦ by
    have := hle p; cases p <;> dsimp only [betW] at * <;> omega
  simp_rw [hrel]
  have h1 : ∑ p ∈ Finset.range (d + 1), (-1 : ℤ) ^ p * (rkW p : ℤ) =
      ∑ p ∈ Finset.range d, (-1 : ℤ) ^ p * (rkW p : ℤ) := by
    rw [Finset.sum_range_succ, hrd]; simp
  have h2 : ∑ p ∈ Finset.range (d + 1),
      (-1 : ℤ) ^ p * (match p with | 0 => (0 : ℤ) | q + 1 => (rkW q : ℤ)) =
      -∑ p ∈ Finset.range d, (-1 : ℤ) ^ p * (rkW p : ℤ) := by
    rw [Finset.sum_range_succ', mul_zero, add_zero, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [pow_succ]; ring
  have hsplit : ∑ p ∈ Finset.range (d + 1),
      (-1 : ℤ) ^ p * ((rkW p : ℤ) + match p with | 0 => 0 | q + 1 => (rkW q : ℤ)) = 0 := by
    simp_rw [mul_add, Finset.sum_add_distrib, h1, h2, add_neg_cancel]
  have hre : ∀ p, (-1 : ℤ) ^ p *
      ((dimW p : ℤ) - (rkW p : ℤ) - match p with | 0 => (0 : ℤ) | q + 1 => (rkW q : ℤ)) =
      (-1 : ℤ) ^ p * (dimW p : ℤ) -
        (-1 : ℤ) ^ p * ((rkW p : ℤ) + match p with | 0 => (0 : ℤ) | q + 1 => (rkW q : ℤ)) :=
    fun _ ↦ by ring
  simp_rw [hre, Finset.sum_sub_distrib, hsplit, sub_zero]

/-- Block-level rank inequality `rank(d_{p+1}|_w) + rank(d_p|_w) ≤ dimW (p + 1) w`. -/
private lemma tirao_block_rank_le {k : Type u} [Field k] {V : Type u} [Fintype V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] (p w : ℕ) :
    let I := V ⊕ₗ OrderedEdge G
    let rkW (q : ℕ) :=
      ((ceDiffMatrix (dmStructConst k G) q).submatrix
        (Subtype.val : { T : CochainIdx I (q + 1) // subsetWeightLex G T.val = w } → _)
        (Subtype.val : { S : CochainIdx I q // subsetWeightLex G S.val = w } → _)).rank
    rkW p + (match p with | 0 => 0 | q + 1 => rkW q) ≤
      Fintype.card { S : CochainIdx I p // subsetWeightLex G S.val = w } := by
  classical
  intro I rkW
  let Mp := (ceDiffMatrix (dmStructConst k G) p).submatrix
    (Subtype.val : { T : CochainIdx I (p + 1) // subsetWeightLex G T.val = w } → _)
    (Subtype.val : { S : CochainIdx I p // subsetWeightLex G S.val = w } → _)
  have hrn := LinearMap.finrank_range_add_finrank_ker Mp.mulVecLin
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi k] at hrn
  cases p with
  | zero => dsimp only [rkW, Mp] at hrn ⊢; omega
  | succ q =>
    let Mq := (ceDiffMatrix (dmStructConst k G) q).submatrix
      (Subtype.val : { T : CochainIdx I (q + 1) // subsetWeightLex G T.val = w } → _)
      (Subtype.val : { S : CochainIdx I q // subsetWeightLex G S.val = w } → _)
    have hsub : LinearMap.range Mq.mulVecLin ≤ LinearMap.ker Mp.mulVecLin := by
      rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker]; ext T
      change (∑ S : { S : CochainIdx I (q + 1) // subsetWeightLex G S.val = w },
        ceDiffMatrix (dmStructConst k G) (q + 1) T.val S.val *
          ∑ U : { U : CochainIdx I q // subsetWeightLex G U.val = w },
            ceDiffMatrix (dmStructConst k G) q S.val U.val * v U) = 0
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun U _ ↦ ?_
      have hsum_all : ∑ S : CochainIdx I (q + 1),
          ceDiffMatrix (dmStructConst k G) (q + 1) T.val S *
            ceDiffMatrix (dmStructConst k G) q S U.val = 0 :=
        congrFun (congrFun (dmDiffMatrix_mul_eq_zero (k := k) G q) T.val) U.val
      have hfilt : ∑ S : { S : CochainIdx I (q + 1) // subsetWeightLex G S.val = w },
          ceDiffMatrix (dmStructConst k G) (q + 1) T.val S.val *
            ceDiffMatrix (dmStructConst k G) q S.val U.val =
          ∑ S : CochainIdx I (q + 1),
            ceDiffMatrix (dmStructConst k G) (q + 1) T.val S *
              ceDiffMatrix (dmStructConst k G) q S U.val := by
        rw [Finset.sum_subtype (Finset.univ.filter fun S : CochainIdx I (q + 1) ↦
          subsetWeightLex G S.val = w) (fun _ ↦ by simp)
          (fun S ↦ ceDiffMatrix (dmStructConst k G) (q + 1) T.val S *
            ceDiffMatrix (dmStructConst k G) q S U.val) |>.symm]
        exact Finset.sum_subset (Finset.subset_univ _) fun S _ hnot ↦ by
          have hz : ceDiffMatrix (dmStructConst k G) (q + 1) T.val S = 0 := by
            by_contra hne
            have heq := dmDiffMatrix_wt_eq G (q + 1) T.val S hne
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ S, heq.symm.trans T.property⟩)
          rw [hz, zero_mul]
      calc ∑ S : { S : CochainIdx I (q + 1) // subsetWeightLex G S.val = w },
            ceDiffMatrix (dmStructConst k G) (q + 1) T.val S.val *
              (ceDiffMatrix (dmStructConst k G) q S.val U.val * v U)
          = (∑ S : { S : CochainIdx I (q + 1) // subsetWeightLex G S.val = w },
              ceDiffMatrix (dmStructConst k G) (q + 1) T.val S.val *
                ceDiffMatrix (dmStructConst k G) q S.val U.val) * v U := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by rw [hfilt, hsum_all, zero_mul]
    have hle_k := Submodule.finrank_mono hsub
    rw [Matrix.finrank_range_mulVecLin] at hle_k
    dsimp only [rkW, Mp, Mq] at hrn hle_k ⊢; omega

/-- Tirao's refined toral rank conjecture lower bound (Tirao 2000) specialized to any
Dani–Mainkar Lie algebra (holds even when `G` has isolated vertices):
`b(G, 1) ≥ 2^{|E| + ⌊(|V| + 1) / 2⌋}`. -/
theorem totalBetti_ge_tirao (k : Type u) [Field k] {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 ^ (Fintype.card (OrderedEdge G) + (Fintype.card V + 1) / 2) ≤
      (poincarePoly k G).eval 1 := by
  classical
  let I := V ⊕ₗ OrderedEdge G
  let d := Fintype.card V + Fintype.card (OrderedEdge G)
  let W := Fintype.card V + 2 * Fintype.card (OrderedEdge G)
  have hd_eq : Fintype.card I = d := (Fintype.card_congr toLex.symm).trans Fintype.card_sum
  have hwt_le : ∀ S : Finset I, subsetWeightLex G S ≤ W := fun S ↦
    calc subsetWeightLex G S
        ≤ ∑ x : I, genWeight G (ofLex x) := Finset.sum_le_sum_of_subset (Finset.subset_univ S)
      _ = ∑ x : V ⊕ OrderedEdge G, genWeight G x :=
          (Equiv.sum_comp toLex (fun x ↦ genWeight G (ofLex x))).symm
      _ = W := by rw [Fintype.sum_sum_type]; simp [genWeight, W, mul_comm]
  let wtIdx {p : ℕ} (S : CochainIdx I p) : ULift.{u} (Fin (W + 1)) :=
    ⟨⟨subsetWeightLex G S.val, by have := hwt_le S.val; omega⟩⟩
  let rkW (p w : ℕ) : ℕ :=
    ((ceDiffMatrix (dmStructConst k G) p).submatrix
      (Subtype.val : { T : CochainIdx I (p + 1) // subsetWeightLex G T.val = w } → _)
      (Subtype.val : { S : CochainIdx I p // subsetWeightLex G S.val = w } → _)).rank
  let dimW (p w : ℕ) : ℕ :=
    Fintype.card { S : CochainIdx I p // subsetWeightLex G S.val = w }
  let betW (p w : ℕ) : ℕ :=
    dimW p w - rkW p w - match p with | 0 => 0 | q + 1 => rkW q w
  have hrk_sum : ∀ q : ℕ, (ceDiffMatrix (dmStructConst k G) q).rank =
      ∑ w ∈ Finset.range (W + 1), rkW q w := fun q ↦ by
    rw [rank_eq_sum_blocks (ceDiffMatrix (dmStructConst k G) q) wtIdx wtIdx fun T S hne ↦ by
      by_contra hval; apply hne
      have heq := dmDiffMatrix_wt_eq G q T S hval
      exact congrArg ULift.up (Fin.ext heq)]
    have hsum_u : ∑ i : ULift.{u} (Fin (W + 1)),
        ((ceDiffMatrix (dmStructConst k G) q).submatrix
          (Subtype.val : { T : CochainIdx I (q + 1) // wtIdx T = i } → _)
          (Subtype.val : { S : CochainIdx I q // wtIdx S = i } → _)).rank =
        ∑ w : Fin (W + 1),
        ((ceDiffMatrix (dmStructConst k G) q).submatrix
          (Subtype.val : { T : CochainIdx I (q + 1) // wtIdx T = ⟨w⟩ } → _)
          (Subtype.val : { S : CochainIdx I q // wtIdx S = ⟨w⟩ } → _)).rank :=
      Finset.sum_bij (fun i _ ↦ i.down) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ ULift.ext h)
        (fun w _ ↦ ⟨⟨w⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsum_u, ← Fin.sum_univ_eq_sum_range (fun w ↦ rkW q w)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    let eR : { T : CochainIdx I (q + 1) // wtIdx T = ⟨w⟩ } ≃
        { T : CochainIdx I (q + 1) // subsetWeightLex G T.val = w.val } :=
      { toFun := fun ⟨T, ht⟩ ↦ ⟨T, congrArg (fun x ↦ x.down.val) ht⟩
        invFun := fun ⟨T, ht⟩ ↦ ⟨T, congrArg ULift.up (Fin.ext ht)⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    let eC : { S : CochainIdx I q // wtIdx S = ⟨w⟩ } ≃
        { S : CochainIdx I q // subsetWeightLex G S.val = w.val } :=
      { toFun := fun ⟨S, hs⟩ ↦ ⟨S, congrArg (fun x ↦ x.down.val) hs⟩
        invFun := fun ⟨S, hs⟩ ↦ ⟨S, congrArg ULift.up (Fin.ext hs)⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hsub : ((ceDiffMatrix (dmStructConst k G) q).submatrix
        (Subtype.val : { T : CochainIdx I (q + 1) // subsetWeightLex G T.val = w.val } → _)
        (Subtype.val : { S : CochainIdx I q // subsetWeightLex G S.val = w.val } → _)).submatrix
        eR eC =
        (ceDiffMatrix (dmStructConst k G) q).submatrix
          (Subtype.val : { T : CochainIdx I (q + 1) // wtIdx T = ⟨w⟩ } → _)
          (Subtype.val : { S : CochainIdx I q // wtIdx S = ⟨w⟩ } → _) := by ext _ _; rfl
    rw [← hsub, rank_submatrix_equiv_eq]
  have hbetti_sum_w : ∀ p : ℕ, bettiNumber k G p = ∑ w ∈ Finset.range (W + 1), betW p w :=
    fun p ↦ by
      let b := (basis k G).reindex toLex
      have h := finrank_cohomology_eq b (dmStructConst k G) (dmStructConst_spec k G) p
      have hdim_sum : Nat.choose (Fintype.card I) p = ∑ w ∈ Finset.range (W + 1), dimW p w := by
        have hc : Nat.choose (Fintype.card I) p = Fintype.card (CochainIdx I p) := by
          rw [Fintype.card_subtype]
          have : Finset.univ.filter (fun s : Finset I ↦ s.card = p) =
              Finset.univ.powersetCard p := by ext s; simp [Finset.mem_powersetCard]
          rw [this, Finset.card_powersetCard, Finset.card_univ]
        rw [hc]
        have heq := Fintype.card_congr
          { toFun := fun S : CochainIdx I p ↦ (⟨wtIdx S, ⟨S, rfl⟩⟩ : Σ w, { S // wtIdx S = w })
            invFun := fun x ↦ x.2.val
            left_inv := fun _ ↦ rfl
            right_inv := fun ⟨_, ⟨_, h'⟩⟩ ↦ by subst h'; rfl }
        have hsum_u : ∑ i : ULift.{u} (Fin (W + 1)),
            Fintype.card { S : CochainIdx I p // wtIdx S = i } =
            ∑ w : Fin (W + 1), Fintype.card { S : CochainIdx I p // wtIdx S = ⟨w⟩ } :=
          Finset.sum_bij (fun i _ ↦ i.down) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ ULift.ext h)
            (fun w _ ↦ ⟨⟨w⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [heq, Fintype.card_sigma, hsum_u, ← Fin.sum_univ_eq_sum_range (fun w ↦ dimW p w)]
        exact Finset.sum_congr rfl fun w _ ↦ Fintype.card_congr
          { toFun := fun ⟨S, hs⟩ ↦ ⟨S, congrArg (fun x ↦ x.down.val) hs⟩
            invFun := fun ⟨S, hs⟩ ↦ ⟨S, congrArg ULift.up (Fin.ext hs)⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      change Module.finrank k _ = _
      rw [h]
      cases p with
      | zero =>
        rw [hdim_sum, hrk_sum 0]; dsimp only
        have hadd : (∑ w ∈ Finset.range (W + 1), betW 0 w) +
            (∑ w ∈ Finset.range (W + 1), rkW 0 w) =
            ∑ w ∈ Finset.range (W + 1), dimW 0 w := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun w _ ↦ by
            have hle0 : rkW 0 w ≤ dimW 0 w := by
              simpa [rkW, dimW] using tirao_block_rank_le (k := k) G 0 w
            dsimp only [betW]; omega
        omega
      | succ q =>
        rw [hdim_sum, hrk_sum (q + 1)]
        dsimp only
        rw [hrk_sum q]
        have hadd : (∑ w ∈ Finset.range (W + 1), betW (q + 1) w) +
            (∑ w ∈ Finset.range (W + 1), rkW (q + 1) w) +
            (∑ w ∈ Finset.range (W + 1), rkW q w) =
            ∑ w ∈ Finset.range (W + 1), dimW (q + 1) w := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun w _ ↦ by
            have hleq : rkW (q + 1) w + rkW q w ≤ dimW (q + 1) w := by
              simpa [rkW, dimW] using tirao_block_rank_le (k := k) G (q + 1) w
            dsimp only [betW]; omega
        omega
  let c (w : ℕ) : ℤ := ∑ p ∈ Finset.range (d + 1), (-1 : ℤ) ^ p * (dimW p w : ℤ)
  have hnorm_le : (2 : ℤ) ^ (Fintype.card (OrderedEdge G) + (Fintype.card V + 1) / 2) ≤
      ∑ w ∈ Finset.range (W + 1), |c w| := by
    rw [← tiraoProd_l1_norm (Fintype.card V) (Fintype.card (OrderedEdge G)),
      ← tirao_euler_gauss_sum G]
    exact tirao_gauss_triangle (Finset.range (W + 1)) c id
  have hc_le_bet : ∀ w : ℕ, |c w| ≤ ∑ p ∈ Finset.range (d + 1), (betW p w : ℤ) := fun w ↦ by
    have hrd : rkW d w = 0 := by
      have hemp : IsEmpty { T : CochainIdx I (d + 1) // subsetWeightLex G T.val = w } :=
        ⟨fun ⟨T, _⟩ ↦ by
          have := Finset.card_le_univ T.val; rw [T.property, hd_eq] at this; omega⟩
      have hle := Matrix.rank_le_card_height ((ceDiffMatrix (dmStructConst k G) d).submatrix
        (Subtype.val : { T : CochainIdx I (d + 1) // subsetWeightLex G T.val = w } → _)
        (Subtype.val : { S : CochainIdx I d // subsetWeightLex G S.val = w } → _))
      rw [@Fintype.card_eq_zero _ _ hemp] at hle; exact Nat.eq_zero_of_le_zero hle
    have heul := tirao_weight_euler d (fun p ↦ dimW p w) (fun p ↦ rkW p w) hrd
      (fun p ↦ tirao_block_rank_le (k := k) G p w)
    rw [show c w = _ from heul.symm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [abs_mul, abs_pow, show |(-1 : ℤ)| = 1 by norm_num, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
  have htot_eq : (((poincarePoly k G).eval 1 : ℕ) : ℤ) =
      ∑ w ∈ Finset.range (W + 1), ∑ p ∈ Finset.range (d + 1), (betW p w : ℤ) := by
    have hnat : (poincarePoly k G).eval 1 = ∑ p ∈ Finset.range (d + 1), bettiNumber k G p := by
      unfold poincarePoly
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, d]
    rw [hnat]; push_cast; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ by rw [hbetti_sum_w p]; push_cast; rfl
  have hineq_int : ((2 ^ (Fintype.card (OrderedEdge G) + (Fintype.card V + 1) / 2) : ℕ) : ℤ) ≤
      (((poincarePoly k G).eval 1 : ℕ) : ℤ) := by
    push_cast; rw [htot_eq]
    exact hnorm_le.trans (Finset.sum_le_sum fun w _ ↦ hc_le_bet w)
  exact_mod_cast hineq_int

end TiraoBound

end DaniMainkar
