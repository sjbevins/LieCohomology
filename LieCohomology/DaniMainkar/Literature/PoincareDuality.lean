/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Literature.Common

/-!
# Poincaré duality for Dani–Mainkar Lie algebras

Proves `DaniMainkar.bettiNumber_poincare_duality`:
`b_p(G) = b_{d - p}(G)` for `d = |V| + |E|` and every finite simple graph `G` over any field `k`,
via signed-transpose duality of `ceDiffMatrix (dmStructConst k G)`.
-/

@[expose] public section

universe u

namespace DaniMainkar

open LieCohomology.Compute DaniMainkar.Literature

section PoincareDuality

/-- Sum of 0-based positions of elements of `A` in the canonical linear order on
`V ⊕ₗ OrderedEdge G`. -/
private noncomputable def dmPosSum {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (A : Finset (V ⊕ₗ OrderedEdge G)) : ℕ :=
  let _ := Classical.decRel G.Adj
  ∑ x ∈ A, dmLtCount Finset.univ x

/-- Parity relation for removing `a < b` from `T` and inserting `l` to form `S` versus the
complementary move from `Sc` (the complement of `S`) to `Tc` (the complement of `T`). -/
private lemma parity_compl_move {I : Type*} [Fintype I] [LinearOrder I]
    (T S Sc Tc : Finset I) (a b l : I)
    (hSc : ∀ x, x ∈ Sc ↔ x ∉ S) (hTc : ∀ x, x ∈ Tc ↔ x ∉ T)
    (haT : a ∈ T) (hbT : b ∈ T) (hab : a < b)
    (hlS : l ∈ S) (hla : l ≠ a) (hlb : l ≠ b)
    (hrest : ∀ x, (x ∈ T ∧ x ≠ a ∧ x ≠ b) ↔ (x ∈ S ∧ x ≠ l)) :
    ((T.filter (· < a)).card + (T.filter (· < b)).card + (S.filter (· < l)).card +
      ((Sc.filter (· < a)).card + (Sc.filter (· < b)).card + (Tc.filter (· < l)).card)) % 2 =
      ((∑ x ∈ T, (Finset.univ.filter (· < x)).card) +
       (∑ x ∈ S, (Finset.univ.filter (· < x)).card) + 1) % 2 := by
  let R := S.erase l
  let p (x : I) : ℕ := (Finset.univ.filter (· < x)).card
  have hcomp : ∀ (A Ac : Finset I), (∀ x, x ∈ Ac ↔ x ∉ A) → ∀ x : I,
      (A.filter (· < x)).card + (Ac.filter (· < x)).card = p x := fun A Ac hAc x ↦ by
    have hdisj : Disjoint (A.filter (· < x)) (Ac.filter (· < x)) :=
      Finset.disjoint_left.mpr fun y h1 h2 ↦
        (hAc y).mp (Finset.mem_filter.mp h2).1 (Finset.mem_filter.mp h1).1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hAc]
    tauto
  have ha_not_R : a ∉ R := fun h ↦
    ((hrest a).mpr ⟨(Finset.mem_erase.mp h).2, (Finset.mem_erase.mp h).1⟩).2.1 rfl
  have hb_not_R : b ∉ R := fun h ↦
    ((hrest b).mpr ⟨(Finset.mem_erase.mp h).2, (Finset.mem_erase.mp h).1⟩).2.2 rfl
  have hl_not_R : l ∉ R := Finset.notMem_erase l S
  have hS_eq : S = insert l R := (Finset.insert_erase hlS).symm
  have hT_eq : T = insert a (insert b R) := by
    ext x; simp only [R, Finset.mem_insert, Finset.mem_erase]
    have hx := hrest x
    constructor
    · intro hxT
      by_cases h1 : x = a; · exact Or.inl h1
      · by_cases h2 : x = b; · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ((hx.mp ⟨hxT, h1, h2⟩).symm))
    · rintro (rfl | rfl | ⟨hxl, hxS⟩)
      · exact haT
      · exact hbT
      · exact (hx.mpr ⟨hxS, hxl⟩).1
  have hpos_sum : (∑ x ∈ T, p x) + (∑ x ∈ S, p x) =
      2 * (∑ x ∈ R, p x) + p a + p b + p l := by
    rw [hT_eq, hS_eq, Finset.sum_insert (by simp [ne_of_lt hab, ha_not_R]),
      Finset.sum_insert hb_not_R, Finset.sum_insert hl_not_R]
    omega
  have hcard_ins : ∀ (A : Finset I) (y x : I), y ∉ A →
      ((insert y A).filter (· < x)).card = (A.filter (· < x)).card + if y < x then 1 else 0 :=
    fun A y x hy ↦ by
      rw [Finset.filter_insert]; split_ifs with hlt
      · rw [Finset.card_insert_of_notMem (by simp [hy])]
      · rfl
  have hTa : (T.filter (· < a)).card = (R.filter (· < a)).card := by
    rw [hT_eq, hcard_ins _ a a (by simp [ne_of_lt hab, ha_not_R]),
      hcard_ins _ b a hb_not_R, ite_eq_right (lt_irrefl a),
      ite_eq_right (not_lt.mpr hab.le), add_zero, add_zero]
  have hTb : (T.filter (· < b)).card = (R.filter (· < b)).card + 1 := by
    rw [hT_eq, hcard_ins _ a b (by simp [ne_of_lt hab, ha_not_R]),
      hcard_ins _ b b hb_not_R, ite_eq_left hab, ite_eq_right (lt_irrefl b), add_zero]
  have hSl : (S.filter (· < l)).card = (R.filter (· < l)).card := by
    rw [hS_eq, hcard_ins _ l l hl_not_R, ite_eq_right (lt_irrefl l), add_zero]
  have hTl : (T.filter (· < l)).card = (R.filter (· < l)).card +
      (if a < l then 1 else 0) + (if b < l then 1 else 0) := by
    rw [hT_eq, hcard_ins _ a l (by simp [ne_of_lt hab, ha_not_R]),
      hcard_ins _ b l hb_not_R]; omega
  have hSa : (S.filter (· < a)).card = (R.filter (· < a)).card + if l < a then 1 else 0 :=
    hS_eq ▸ hcard_ins R l a hl_not_R
  have hSb : (S.filter (· < b)).card = (R.filter (· < b)).card + if l < b then 1 else 0 :=
    hS_eq ▸ hcard_ins R l b hl_not_R
  have hcTl := hcomp T Tc hTc l
  have hcSa := hcomp S Sc hSc a
  have hcSb := hcomp S Sc hSc b
  have hal : (if a < l then 1 else 0) + (if l < a then 1 else 0) = 1 := by
    rcases lt_or_gt_of_ne hla.symm with h | h <;> simp [h, not_lt.mpr h.le]
  have hbl : (if b < l then 1 else 0) + (if l < b then 1 else 0) = 1 := by
    rcases lt_or_gt_of_ne hlb.symm with h | h <;> simp [h, not_lt.mpr h.le]
  change _ % 2 = ((∑ x ∈ T, p x) + (∑ x ∈ S, p x) + 1) % 2
  omega

/-- Signed-transpose duality for `ceDiffMatrix (dmStructConst k G)`. -/
private lemma ceDiffMatrix_compl_eq {k : Type u} [Field k] {V : Type u} [Fintype V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (hq : q < Fintype.card (V ⊕ₗ OrderedEdge G))
    (T : CochainIdx (V ⊕ₗ OrderedEdge G) (q + 1))
    (S : CochainIdx (V ⊕ₗ OrderedEdge G) q) :
    let d := Fintype.card (V ⊕ₗ OrderedEdge G)
    let Sc : CochainIdx (V ⊕ₗ OrderedEdge G) (d - 1 - q + 1) :=
      ⟨S.valᶜ, by rw [Finset.card_compl, S.property]; omega⟩
    let Tc : CochainIdx (V ⊕ₗ OrderedEdge G) (d - 1 - q) :=
      ⟨T.valᶜ, by rw [Finset.card_compl, T.property]; omega⟩
    ceDiffMatrix (dmStructConst k G) (d - 1 - q) Sc Tc =
      (-1 : k) ^ (dmPosSum G T.val + dmPosSum G S.val + 1) *
        ceDiffMatrix (dmStructConst k G) q T S := by
  intro d Sc Tc
  have hneg1 : ∀ a b : ℕ, a % 2 = b % 2 → (-1 : k) ^ a = (-1 : k) ^ b := fun a b h ↦ by
    have h1 : ∀ n : ℕ, (-1 : k) ^ n = (-1 : k) ^ (n % 2) := fun n ↦ by
      conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul]; norm_num
    rw [h1 a, h1 b, h]
  have hiff_c : ∀ (e : OrderedEdge G)
      (h1 : toLex (Sum.inl e.val.1) ∈ T.val) (h2 : toLex (Sum.inl e.val.2) ∈ T.val)
      (he : toLex (Sum.inr e) ∈ S.val)
      (hrest : ∀ x, (x ∈ T.val ∧ x ≠ toLex (Sum.inl e.val.1) ∧ x ≠ toLex (Sum.inl e.val.2)) ↔
        (x ∈ S.val ∧ x ≠ toLex (Sum.inr e))),
      ∀ x, (x ∈ Sc.val ∧ x ≠ toLex (Sum.inl e.val.1) ∧ x ≠ toLex (Sum.inl e.val.2)) ↔
        (x ∈ Tc.val ∧ x ≠ toLex (Sum.inr e)) := fun e h1 h2 he hrest x ↦ by
    have hx := hrest x; simp only [Sc, Tc, Finset.mem_compl]
    by_cases hxl : x = toLex (Sum.inr e)
    · subst hxl; simp only [ne_eq, not_true_eq_false, and_false, iff_false, not_and]
      intro hnotS _ _; exact hnotS he
    · by_cases hxa : x = toLex (Sum.inl e.val.1)
      · subst hxa; constructor <;> rintro ⟨hA, hB⟩
        · exact (hB.1 rfl).elim
        · exact (hA h1).elim
      · by_cases hxb : x = toLex (Sum.inl e.val.2)
        · subst hxb; constructor <;> rintro ⟨hA, hB⟩
          · exact (hB.2 rfl).elim
          · exact (hA h2).elim
        · simp only [hxa, hxb, hxl, ne_eq, not_false_eq_true, and_true] at hx ⊢
          exact not_congr hx.symm
  have hiff_c' : ∀ (e : OrderedEdge G)
      (h1 : toLex (Sum.inl e.val.1) ∈ Sc.val) (h2 : toLex (Sum.inl e.val.2) ∈ Sc.val)
      (he : toLex (Sum.inr e) ∈ Tc.val)
      (hrest : ∀ x, (x ∈ Sc.val ∧ x ≠ toLex (Sum.inl e.val.1) ∧ x ≠ toLex (Sum.inl e.val.2)) ↔
        (x ∈ Tc.val ∧ x ≠ toLex (Sum.inr e))),
      ∀ x, (x ∈ T.val ∧ x ≠ toLex (Sum.inl e.val.1) ∧ x ≠ toLex (Sum.inl e.val.2)) ↔
        (x ∈ S.val ∧ x ≠ toLex (Sum.inr e)) := fun e h1 h2 he hrest x ↦ by
    have hx := hrest x; simp only [Sc, Tc, Finset.mem_compl] at h1 h2 he hx
    by_cases hxl : x = toLex (Sum.inr e)
    · subst hxl; simp only [ne_eq, not_true_eq_false, and_false, iff_false, not_and]
      intro hT _ _; exact he hT
    · by_cases hxa : x = toLex (Sum.inl e.val.1)
      · subst hxa; constructor <;> rintro ⟨hA, hB⟩
        · exact (hB.1 rfl).elim
        · exact (h1 hA).elim
      · by_cases hxb : x = toLex (Sum.inl e.val.2)
        · subst hxb; constructor <;> rintro ⟨hA, hB⟩
          · exact (hB.2 rfl).elim
          · exact (h2 hA).elim
        · simp only [hxa, hxb, hxl, ne_eq, not_false_eq_true, and_true] at hx ⊢
          exact not_iff_not.mp hx.symm
  by_cases hnz : ceDiffMatrix (dmStructConst k G) q T S ≠ 0
  · obtain ⟨e, h1, h2, he, hrest⟩ := (dmDiffMatrix_ne_zero_iff G q T S).mp hnz
    have ha_nS : toLex (Sum.inl e.val.1) ∉ S.val := fun hS ↦
      ((hrest _).mpr ⟨hS, fun h ↦ by cases congrArg ofLex h⟩).2.1 rfl
    have hb_nS : toLex (Sum.inl e.val.2) ∉ S.val := fun hS ↦
      ((hrest _).mpr ⟨hS, fun h ↦ by cases congrArg ofLex h⟩).2.2 rfl
    have hl_nT : toLex (Sum.inr e) ∉ T.val := fun hT ↦
      ((hrest _).mp ⟨hT, (fun h ↦ by cases congrArg ofLex h),
        (fun h ↦ by cases congrArg ofLex h)⟩).2 rfl
    rw [dmDiffMatrix_apply_eq G (d - 1 - q) Sc Tc e
        (Finset.mem_compl.mpr ha_nS) (Finset.mem_compl.mpr hb_nS)
        (Finset.mem_compl.mpr hl_nT) (hiff_c e h1 h2 he hrest),
      dmDiffMatrix_apply_eq G q T S e h1 h2 he hrest, ← pow_add]
    refine hneg1 _ _ ?_
    let lo : LinearOrder (V ⊕ₗ OrderedEdge G) := inferInstance
    have hab : @LT.lt (V ⊕ₗ OrderedEdge G) lo.toLT
        (toLex (Sum.inl e.val.1)) (toLex (Sum.inl e.val.2)) := Sum.Lex.inl e.property.1
    have hp := @parity_compl_move (V ⊕ₗ OrderedEdge G) inferInstance lo T.val S.val Sc.val Tc.val
      (toLex (Sum.inl e.val.1)) (toLex (Sum.inl e.val.2)) (toLex (Sum.inr e))
      (fun x ↦ Finset.mem_compl) (fun x ↦ Finset.mem_compl)
      h1 h2 hab he (fun h ↦ by cases congrArg ofLex h) (fun h ↦ by cases congrArg ofLex h) hrest
    have hps_eq : ∀ A : Finset (V ⊕ₗ OrderedEdge G),
        dmPosSum G A = ∑ x ∈ A, (@Finset.filter _ (fun y ↦ @LT.lt _ lo.toLT y x)
          (Classical.decPred _) (@Finset.univ _ inferInstance)).card := fun A ↦ by
      dsimp only [dmPosSum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [dmLtCount]; congr 1
      refine Finset.ext fun y ↦ by simp
    rw [hps_eq T.val, hps_eq S.val]
    have hf : ∀ (A : Finset (V ⊕ₗ OrderedEdge G)) (x : V ⊕ₗ OrderedEdge G)
        (i1 i2 : DecidablePred (fun y ↦ @LT.lt _ lo.toLT y x)),
        (@Finset.filter _ (fun y ↦ @LT.lt _ lo.toLT y x) i1 A).card =
        (@Finset.filter _ (fun y ↦ @LT.lt _ lo.toLT y x) i2 A).card :=
      fun _ _ _ _ ↦ by congr 1; ext y; simp only [Finset.mem_filter]
    have hs : ∀ (A : Finset (V ⊕ₗ OrderedEdge G))
        (f1 f2 : Fintype (V ⊕ₗ OrderedEdge G))
        (i1 i2 : ∀ x, DecidablePred (fun y ↦ @LT.lt _ lo.toLT y x)),
        (∑ x ∈ A, (@Finset.filter _ (fun y ↦ @LT.lt _ lo.toLT y x)
          (i1 x) (@Finset.univ _ f1)).card) =
        (∑ x ∈ A, (@Finset.filter _ (fun y ↦ @LT.lt _ lo.toLT y x)
          (i2 x) (@Finset.univ _ f2)).card) :=
      fun A f1 f2 i1 i2 ↦ Finset.sum_congr rfl fun x _ ↦ by
        congr 1; ext y; simp only [Finset.mem_filter, @Finset.mem_univ _ f1,
          @Finset.mem_univ _ f2, true_and]
    have hL : (dmLtCount T.val (toLex (Sum.inl e.val.1)) +
          dmLtCount T.val (toLex (Sum.inl e.val.2)) +
          dmLtCount S.val (toLex (Sum.inr e))) +
        (dmLtCount Sc.val (toLex (Sum.inl e.val.1)) +
          dmLtCount Sc.val (toLex (Sum.inl e.val.2)) +
          dmLtCount Tc.val (toLex (Sum.inr e))) =
        (@Finset.filter _ (fun y ↦ @LT.lt _ lo.toLT y (toLex (Sum.inl e.val.1)))
            (Classical.decPred _) T.val).card +
          (@Finset.filter _ (fun y ↦ @LT.lt _ lo.toLT y (toLex (Sum.inl e.val.2)))
            (Classical.decPred _) T.val).card +
          (@Finset.filter _ (fun y ↦ @LT.lt _ lo.toLT y (toLex (Sum.inr e)))
            (Classical.decPred _) S.val).card +
        ((@Finset.filter _ (fun y ↦ @LT.lt _ lo.toLT y (toLex (Sum.inl e.val.1)))
            (Classical.decPred _) Sc.val).card +
          (@Finset.filter _ (fun y ↦ @LT.lt _ lo.toLT y (toLex (Sum.inl e.val.2)))
            (Classical.decPred _) Sc.val).card +
          (@Finset.filter _ (fun y ↦ @LT.lt _ lo.toLT y (toLex (Sum.inr e)))
            (Classical.decPred _) Tc.val).card) := by
      simp only [dmLtCount]
    have hhp : ((@Finset.filter _ (fun y ↦ @LT.lt _ lo.toLT y (toLex (Sum.inl e.val.1)))
            (Classical.decPred _) T.val).card +
          (@Finset.filter _ (fun y ↦ @LT.lt _ lo.toLT y (toLex (Sum.inl e.val.2)))
            (Classical.decPred _) T.val).card +
          (@Finset.filter _ (fun y ↦ @LT.lt _ lo.toLT y (toLex (Sum.inr e)))
            (Classical.decPred _) S.val).card +
        ((@Finset.filter _ (fun y ↦ @LT.lt _ lo.toLT y (toLex (Sum.inl e.val.1)))
            (Classical.decPred _) Sc.val).card +
          (@Finset.filter _ (fun y ↦ @LT.lt _ lo.toLT y (toLex (Sum.inl e.val.2)))
            (Classical.decPred _) Sc.val).card +
          (@Finset.filter _ (fun y ↦ @LT.lt _ lo.toLT y (toLex (Sum.inr e)))
            (Classical.decPred _) Tc.val).card)) % 2 =
        ((∑ x ∈ T.val, (@Finset.filter _ (fun y ↦ @LT.lt _ lo.toLT y x)
            (Classical.decPred _) (@Finset.univ _ inferInstance)).card) +
         (∑ x ∈ S.val, (@Finset.filter _ (fun y ↦ @LT.lt _ lo.toLT y x)
            (Classical.decPred _) (@Finset.univ _ inferInstance)).card) + 1) % 2 := by
      refine (congrArg (· % 2) ?_).trans (hp.trans (congrArg (· % 2) ?_))
      · congr 1
        · congr 1
          · congr 1 <;> exact hf _ _ _ _
          · exact hf _ _ _ _
        · congr 1
          · congr 1 <;> exact hf _ _ _ _
          · exact hf _ _ _ _
      · congr 1; congr 1 <;> exact hs _ _ _ _ _
    rw [← hL] at hhp
    omega
  · push Not at hnz; rw [hnz, mul_zero]
    by_contra hLHS
    obtain ⟨e, h1, h2, he, hrest_c⟩ := (dmDiffMatrix_ne_zero_iff G (d - 1 - q) Sc Tc).mp hLHS
    have ha_nTc : toLex (Sum.inl e.val.1) ∉ Tc.val := fun hT ↦
      ((hrest_c _).mpr ⟨hT, fun h ↦ by cases congrArg ofLex h⟩).2.1 rfl
    have hb_nTc : toLex (Sum.inl e.val.2) ∉ Tc.val := fun hT ↦
      ((hrest_c _).mpr ⟨hT, fun h ↦ by cases congrArg ofLex h⟩).2.2 rfl
    have hl_nSc : toLex (Sum.inr e) ∉ Sc.val := fun hS ↦
      ((hrest_c _).mp ⟨hS, (fun h ↦ by cases congrArg ofLex h),
        (fun h ↦ by cases congrArg ofLex h)⟩).2 rfl
    exact ((dmDiffMatrix_ne_zero_iff G q T S).mpr
      ⟨e, by simpa [Tc] using ha_nTc, by simpa [Tc] using hb_nTc,
        by simpa [Sc] using hl_nSc, hiff_c' e h1 h2 he hrest_c⟩) hnz

/-- Poincaré duality for finite-dimensional nilpotent (hence unimodular) Dani–Mainkar Lie
algebras: `b_p(G) = b_{d - p}(G)` where `d = |V| + |E|`. -/
theorem bettiNumber_poincare_duality (k : Type u) [Field k] {V : Type u} [Fintype V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ)
    (hp : p ≤ Fintype.card V + Fintype.card (OrderedEdge G)) :
    bettiNumber k G p =
      bettiNumber k G (Fintype.card V + Fintype.card (OrderedEdge G) - p) := by
  classical
  let I := V ⊕ₗ OrderedEdge G
  let b := (basis k G).reindex toLex
  let d := Fintype.card I
  have hd : d = Fintype.card V + Fintype.card (OrderedEdge G) :=
    (Fintype.card_congr toLex.symm).trans Fintype.card_sum
  have hrk_eq : ∀ q : ℕ, q < d →
      (ceDiffMatrix (dmStructConst k G) q).rank =
        (ceDiffMatrix (dmStructConst k G) (d - 1 - q)).rank := fun q hq ↦ by
    let eR : CochainIdx I (q + 1) ≃ CochainIdx I (d - (q + 1)) := complIdx (by omega)
    let eC : CochainIdx I q ≃ CochainIdx I (d - q) := complIdx (by omega)
    let eR' : CochainIdx I q ≃ CochainIdx I (d - 1 - q + 1) :=
      eC.trans (Equiv.cast (by congr 1; omega))
    let eC' : CochainIdx I (q + 1) ≃ CochainIdx I (d - 1 - q) :=
      eR.trans (Equiv.cast (by congr 1; omega))
    let DL : Matrix (CochainIdx I q) (CochainIdx I q) k :=
      Matrix.diagonal fun S ↦ (-1 : k) ^ (dmPosSum G S.val + 1)
    let DR : Matrix (CochainIdx I (q + 1)) (CochainIdx I (q + 1)) k :=
      Matrix.diagonal fun T ↦ (-1 : k) ^ dmPosSum G T.val
    have hDL : DL * DL = 1 := by
      rw [Matrix.diagonal_mul_diagonal]; ext S₁ S₂; by_cases h : S₁ = S₂
      · subst h; simp [← pow_add, ← two_mul, pow_mul]
      · simp [h]
    have hDR : DR * DR = 1 := by
      rw [Matrix.diagonal_mul_diagonal]; ext T₁ T₂; by_cases h : T₁ = T₂
      · subst h; simp [← pow_add, ← two_mul, pow_mul]
      · simp [h]
    have hmat : (ceDiffMatrix (dmStructConst k G) (d - 1 - q)).submatrix eR' eC' =
        DL * Matrix.transpose (ceDiffMatrix (dmStructConst k G) q) * DR := by
      ext S T
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.transpose_apply, DL, DR, ite_mul, zero_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hcast_val : ∀ {a b : ℕ} (h : a = b) (x : CochainIdx I a),
          (cast (congrArg (CochainIdx I) h) x).val = x.val := fun h x ↦ by subst h; rfl
      have hR_sub : eR' S = ⟨S.valᶜ, by rw [Finset.card_compl, S.property]; omega⟩ :=
        Subtype.ext (hcast_val (by omega) (eC S))
      have hC_sub : eC' T = ⟨T.valᶜ, by rw [Finset.card_compl, T.property]; omega⟩ :=
        Subtype.ext (hcast_val (by omega) (eR T))
      rw [hR_sub, hC_sub, ceDiffMatrix_compl_eq (k := k) G hq T S]; ring
    calc (ceDiffMatrix (dmStructConst k G) q).rank
        = (Matrix.transpose (ceDiffMatrix (dmStructConst k G) q)).rank :=
          (Matrix.rank_transpose _).symm
      _ = (DL * Matrix.transpose (ceDiffMatrix (dmStructConst k G) q)).rank :=
          (rank_mul_of_sq_eq_one_left DL hDL _).symm
      _ = (DL * Matrix.transpose (ceDiffMatrix (dmStructConst k G) q) * DR).rank :=
          (rank_mul_of_sq_eq_one_right _ DR hDR).symm
      _ = ((ceDiffMatrix (dmStructConst k G) (d - 1 - q)).submatrix eR' eC').rank := by rw [hmat]
      _ = (ceDiffMatrix (dmStructConst k G) (d - 1 - q)).rank :=
          rank_submatrix_equiv_eq _ eR' eC'
  have hrk_d : (ceDiffMatrix (dmStructConst k G) d).rank = 0 := by
    have : IsEmpty (CochainIdx I (d + 1)) := ⟨fun T ↦ by
      have := Finset.card_le_univ T.val; rw [T.property] at this; omega⟩
    have hle := Matrix.rank_le_card_height (ceDiffMatrix (dmStructConst k G) d)
    rw [Fintype.card_eq_zero] at hle; omega
  have h1 := finrank_cohomology_eq b (dmStructConst k G) (dmStructConst_spec k G) p
  have h2 := finrank_cohomology_eq b (dmStructConst k G) (dmStructConst_spec k G) (d - p)
  have hp' : p ≤ d := by omega
  change Module.finrank k _ = Module.finrank k _
  rw [← hd, h1, h2]
  rw [Nat.choose_symm hp']
  by_cases hp0 : p = 0
  · subst hp0; simp only [Nat.sub_zero, hrk_d]
    cases hd0 : d with
    | zero =>
      have hr0 : (ceDiffMatrix (dmStructConst k G) 0).rank = 0 := hd0 ▸ hrk_d
      rw [hr0]; simp
    | succ m =>
      have := hrk_eq 0 (by omega)
      rw [hd0, Nat.sub_zero, show m + 1 - 1 = m from rfl] at this
      rw [this]; simp
  · by_cases hpd : p = d
    · subst hpd; simp only [Nat.sub_self, hrk_d]
      cases hd0 : d with
      | zero => exact absurd hd0 hp0
      | succ m =>
        have := hrk_eq m (by omega)
        rw [hd0, show m + 1 - 1 - m = 0 by omega] at this
        rw [show Fintype.card (V ⊕ₗ OrderedEdge G) = m + 1 from hd0, Nat.sub_self]
        change (m + 1).choose (m + 1) - 0 - (ceDiffMatrix (dmStructConst k G) m).rank =
          (m + 1).choose (m + 1) - (ceDiffMatrix (dmStructConst k G) 0).rank - 0
        rw [this]; simp
    · have hp_lt : p < d := lt_of_le_of_ne (hd ▸ hp) hpd
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp0
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (show d - (q + 1) ≠ 0 by omega)
      rw [hr]
      have hA := hrk_eq (q + 1) hp_lt
      have hB := hrk_eq q (by omega)
      rw [show d - 1 - (q + 1) = r by omega] at hA
      rw [show d - 1 - q = r + 1 by omega] at hB
      change d.choose (q + 1) - (ceDiffMatrix (dmStructConst k G) (q + 1)).rank -
          (ceDiffMatrix (dmStructConst k G) q).rank =
        d.choose (q + 1) - (ceDiffMatrix (dmStructConst k G) (r + 1)).rank -
          (ceDiffMatrix (dmStructConst k G) r).rank
      rw [hA, hB, Nat.sub_sub, Nat.sub_sub, add_comm (ceDiffMatrix (dmStructConst k G) r).rank]

end PoincareDuality

end DaniMainkar
