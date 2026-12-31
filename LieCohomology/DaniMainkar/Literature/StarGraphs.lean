/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Literature.StarBool
public import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Betti numbers and essential cohomology of star graphs

Proves (over any field `k₀ : Type` of characteristic zero):

* `DaniMainkar.bettiNumber_starGraph`: `b_p(S_n) = choose (n + 1) ⌈p / 2⌉ * choose n ⌊p / 2⌋`.
* `DaniMainkar.totalBetti_starGraph`: `b(S_n, 1) = 2 * choose (2n + 1) n` (for all `n : ℕ`).
* `DaniMainkar.essentialBetti_starGraph_diag`: `β_n(S_n) = choose n ⌊n / 2⌋ - 1` for `0 < n`.
-/

@[expose] public section

namespace DaniMainkar

open LieCohomology.Compute DaniMainkar.Literature
section StarDifferential
/-- Entry equality between a `starDiffMatrix` block and `-boolRaise k₀ J s`. -/
private lemma starDiffMatrix_mkSet_eq (k₀ : Type) [CommRing k₀] {n p s : ℕ}
    {I J : Finset (Fin n)} (hdisj : Disjoint I J) (hcard_p : 2 * I.card + J.card = p)
    (B : CochainIdx J (s + 1)) (A : CochainIdx J s) :
    let hpB := starMkSet_props hdisj B.val
    let hpA := starMkSet_props hdisj A.val
    ceDiffMatrix (starStructConst k₀ n) p
      ⟨insert StarIdx.center (starMkSet I J B.val), by
        rw [Finset.card_insert_of_notMem hpB.1, hpB.2.2.2.2, hcard_p]⟩
      ⟨starMkSet I J A.val, by rw [hpA.2.2.2.2, hcard_p]⟩ =
      -boolRaise k₀ J s B A := by
  intro hpB hpA
  simp only [boolRaise]
  rw [starDiffMatrix_apply]
  by_cases hAB : A.val ⊆ B.val
  · rw [ite_eq_left hAB]
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show (B.val \ A.val).card = 1 by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAB, B.property, A.property]; omega)
    have hjB : j ∈ B.val := (Finset.mem_sdiff.mp (hj ▸ Finset.mem_singleton_self j)).1
    have hjA : j ∉ A.val := (Finset.mem_sdiff.mp (hj ▸ Finset.mem_singleton_self j)).2
    have hB_eq : B.val = insert j A.val := by
      rw [← Finset.union_sdiff_of_subset hAB, hj]; ext z; simp
    refine ite_eq_left ⟨hpA.1, Finset.mem_insert_self _ _, j.val,
      (starMkSet_mem_true j.val).mpr (Or.inr ⟨j.property, fun ⟨_, hA⟩ ↦ hjA hA⟩),
      fun h ↦ by rcases (starMkSet_mem_false j.val).mp h with hi | ⟨_, hA⟩
                 · exact Finset.disjoint_right.mp hdisj j.property hi
                 · exact hjA hA,
      ?_⟩
    ext x; cases x with
    | center => simp
    | leaf q =>
      simp only [Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_erase]
      cases hb : (ofLex q).2
      · have hq : q = toLex ((ofLex q).1, false) :=
          (toLex_ofLex q).symm.trans (congrArg toLex (Prod.ext rfl hb))
        rw [hq, starMkSet_mem_false, starMkSet_mem_false]
        simp only [ne_eq, StarIdx.leaf.injEq, toLex.injective.eq_iff, Prod.mk.injEq,
          Bool.false_eq_true, and_false, not_false_eq_true, and_true, true_and,
          hB_eq, Finset.mem_insert]
        exact ⟨by rintro (hi | ⟨hJ, heq | hA⟩)
                  · exact Or.inr (Or.inl hi)
                  · exact Or.inl (congrArg Subtype.val heq)
                  · exact Or.inr (Or.inr ⟨hJ, hA⟩),
          by rintro (heq | hi | ⟨hJ, hA⟩)
             · exact Or.inr ⟨heq ▸ j.property, Or.inl (Subtype.ext heq)⟩
             · exact Or.inl hi
             · exact Or.inr ⟨hJ, Or.inr hA⟩⟩
      · have hq : q = toLex ((ofLex q).1, true) :=
          (toLex_ofLex q).symm.trans (congrArg toLex (Prod.ext rfl hb))
        rw [hq, starMkSet_mem_true, starMkSet_mem_true]
        simp only [ne_eq, StarIdx.leaf.injEq, toLex.injective.eq_iff, Prod.mk.injEq,
          Bool.true_eq_false, and_false, false_or, and_true, hB_eq, Finset.mem_insert]
        constructor
        · rintro (hi | ⟨hJ, hnot⟩)
          · exact ⟨fun h ↦ Finset.disjoint_right.mp hdisj j.property (h ▸ hi), Or.inl hi⟩
          · exact ⟨fun h ↦ hnot ⟨h ▸ j.property, Or.inl (Subtype.ext h)⟩,
              Or.inr ⟨hJ, fun ⟨h, hA⟩ ↦ hnot ⟨h, Or.inr hA⟩⟩⟩
        · rintro ⟨hne, hi | ⟨hJ, hnot⟩⟩
          · exact Or.inl hi
          · exact Or.inr ⟨hJ, fun ⟨h, hB⟩ ↦ hB.elim (fun heq ↦ hne (congrArg Subtype.val heq))
              fun hA ↦ hnot ⟨h, hA⟩⟩
  · rw [ite_eq_right hAB, neg_zero]
    refine ite_eq_right fun ⟨_, _, _, _, _, hEq⟩ ↦ hAB fun x hxA ↦ ?_
    have hm : StarIdx.leaf (toLex (x.val, false)) ∈
        insert StarIdx.center (starMkSet I J B.val) := by
      dsimp only at hEq; rw [hEq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨by simp,
          (starMkSet_mem_false x.val).mpr (Or.inr ⟨x.property, hxA⟩)⟩))
    simp only [Finset.mem_insert, reduceCtorEq, false_or, starMkSet_mem_false] at hm
    exact hm.elim (fun hi ↦ absurd hi (Finset.disjoint_right.mp hdisj x.property))
      (fun ⟨_, hB⟩ ↦ hB)

/-- Rank of a valid `(I, J, s)` block of `ceDiffMatrix (starStructConst k₀ n) p`. -/
private lemma starBlock_rank_valid (k₀ : Type) [Field k₀] [CharZero k₀] {n p s : ℕ}
    {I J : Finset (Fin n)} (hdisj : Disjoint I J) (hcard_p : 2 * I.card + J.card = p)
    (hs_lt : s < n + 1) :
    let gR (T : CochainIdx (StarIdx n) (p + 1)) :=
      (starBlockI T.val, starBlockJ T.val,
        (⟨starBlockS T.val - 1, by
          unfold starBlockS
          have := Finset.card_le_univ ((starBlockJ T.val).filter fun j ↦
            StarIdx.leaf (toLex (j, false)) ∈ T.val)
          simp only [Fintype.card_fin] at this; omega⟩ : Fin (n + 1)))
    let gC (S : CochainIdx (StarIdx n) p) :=
      (starBlockI S.val, starBlockJ S.val,
        (⟨starBlockS S.val, by
          unfold starBlockS
          have := Finset.card_le_univ ((starBlockJ S.val).filter fun j ↦
            StarIdx.leaf (toLex (j, false)) ∈ S.val)
          simp only [Fintype.card_fin] at this; omega⟩ : Fin (n + 1)))
    ((ceDiffMatrix (starStructConst k₀ n) p).submatrix
      (Subtype.val : { T // gR T = (I, J, ⟨s, hs_lt⟩) } → _)
      (Subtype.val : { S // gC S = (I, J, ⟨s, hs_lt⟩) } → _)).rank =
      min (Nat.choose J.card s) (Nat.choose J.card (s + 1)) := by
  intro gR gC
  let M := (ceDiffMatrix (starStructConst k₀ n) p).submatrix
    (Subtype.val : { T // gR T = (I, J, ⟨s, hs_lt⟩) } → _)
    (Subtype.val : { S // gC S = (I, J, ⟨s, hs_lt⟩) } → _)
  let encC (A : CochainIdx J s) : { S // gC S = (I, J, ⟨s, hs_lt⟩) } :=
    ⟨⟨starMkSet I J A.val, by rw [(starMkSet_props hdisj A.val).2.2.2.2, hcard_p]⟩,
      let hp := starMkSet_props hdisj A.val
      Prod.ext hp.2.1 (Prod.ext hp.2.2.1 (Fin.ext (hp.2.2.2.1.trans A.property)))⟩
  let encR (B : CochainIdx J (s + 1)) : { T // gR T = (I, J, ⟨s, hs_lt⟩) } :=
    ⟨⟨insert StarIdx.center (starMkSet I J B.val), by
        rw [Finset.card_insert_of_notMem (starMkSet_props hdisj B.val).1,
          (starMkSet_props hdisj B.val).2.2.2.2, hcard_p]⟩,
      let hp := starMkSet_props hdisj B.val
      Prod.ext (by dsimp only [gR]; rw [starBlockI_insert_none, hp.2.1])
        (Prod.ext (by dsimp only [gR]; rw [starBlockJ_insert_none, hp.2.2.1])
          (Fin.ext (by
            dsimp only [gR]; rw [starBlockS_insert_none, hp.2.2.2.1, B.property]; omega)))⟩
  have hM_eq : M.submatrix encR encC = -boolRaise k₀ J s := by
    ext B A; exact starDiffMatrix_mkSet_eq k₀ hdisj hcard_p B A
  have heC_inj : Function.Injective encC := fun A₁ A₂ h ↦ Subtype.ext <| by
    ext j
    have hv := Finset.ext_iff.mp (congrArg (fun S ↦ S.val.val) h)
      (StarIdx.leaf (toLex (j.val, false)))
    simp only [encC, starMkSet_mem_false, Finset.disjoint_right.mp hdisj j.property,
      false_or, j.property, exists_true_left] at hv
    exact hv
  have heR_inj : Function.Injective encR := fun B₁ B₂ h ↦ Subtype.ext <| by
    ext j
    have hv := Finset.ext_iff.mp (congrArg (fun T ↦ T.val.val) h)
      (StarIdx.leaf (toLex (j.val, false)))
    simp only [encR, Finset.mem_insert, reduceCtorEq, false_or, starMkSet_mem_false,
      Finset.disjoint_right.mp hdisj j.property, false_or, j.property, exists_true_left] at hv
    exact hv
  have hcol_zero : ∀ S, S ∉ Set.range encC → ∀ T, M T S = 0 := fun S hnot T ↦ by
    dsimp only [M, Matrix.submatrix_apply]; rw [starDiffMatrix_apply]
    refine ite_eq_right fun ⟨hnS, _⟩ ↦ hnot ?_
    have hI : starBlockI S.val.val = I := congrArg Prod.fst S.property
    have hJ : starBlockJ S.val.val = J := congrArg (Prod.fst ∘ Prod.snd) S.property
    have hS : starBlockS S.val.val = s := congrArg (Fin.val ∘ Prod.snd ∘ Prod.snd) S.property
    let A : CochainIdx J s :=
      ⟨(J.filter fun j ↦ StarIdx.leaf (toLex (j, false)) ∈ S.val.val).subtype (· ∈ J), by
        rw [Finset.card_subtype]
        have : ((J.filter fun j ↦ StarIdx.leaf (toLex (j, false)) ∈ S.val.val).filter
            (· ∈ J)) = J.filter fun j ↦ StarIdx.leaf (toLex (j, false)) ∈ S.val.val := by
          ext j; simp only [Finset.mem_filter, and_iff_left_iff_imp, and_imp]
          exact fun h _ ↦ h
        rw [this]; rw [starBlockS, hJ] at hS; exact hS⟩
    refine ⟨A, Subtype.ext (Subtype.ext ?_)⟩
    have heq := (star_eq_mkSet S.val.val hnS).symm
    dsimp only [encC, A]
    refine Eq.trans ?_ heq
    have : ∀ (I₁ I₂ J₁ J₂ : Finset (Fin n)) (hI' : I₁ = I₂) (hJ' : J₁ = J₂),
        starMkSet I₂ J₂
          ((J₂.filter fun j ↦ StarIdx.leaf (toLex (j, false)) ∈ S.val.val).subtype (· ∈ J₂)) =
        starMkSet I₁ J₁
          ((J₁.filter fun j ↦ StarIdx.leaf (toLex (j, false)) ∈ S.val.val).subtype (· ∈ J₁)) :=
      fun _ _ _ _ h1 h2 ↦ by subst h1; subst h2; rfl
    exact this _ _ _ _ hI hJ
  have hrow_zero : ∀ T, T ∉ Set.range encR → ∀ S, M T S = 0 := fun T hnot S ↦ by
    dsimp only [M, Matrix.submatrix_apply]; rw [starDiffMatrix_apply]
    refine ite_eq_right fun ⟨_, hnT, j, hjT, hjF, hTeq⟩ ↦ hnot ?_
    have hI : starBlockI T.val.val = I := congrArg Prod.fst T.property
    have hJ : starBlockJ T.val.val = J := congrArg (Prod.fst ∘ Prod.snd) T.property
    have hS_pos : 0 < starBlockS T.val.val := by
      have h1 : StarIdx.leaf (toLex (j, false)) ∈ T.val.val := by
        rw [hTeq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have h2 : StarIdx.leaf (toLex (j, true)) ∉ T.val.val := by
        rw [hTeq]; simp [StarIdx.leaf.injEq]
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h1, h2]⟩, h1⟩⟩
    have hS : starBlockS T.val.val = s + 1 := by
      have := congrArg (Fin.val ∘ Prod.snd ∘ Prod.snd) T.property
      change starBlockS T.val.val - 1 = s at this; omega
    let B : CochainIdx J (s + 1) :=
      ⟨(J.filter fun i ↦ StarIdx.leaf (toLex (i, false)) ∈ T.val.val).subtype (· ∈ J), by
        rw [Finset.card_subtype]
        have : ((J.filter fun i ↦ StarIdx.leaf (toLex (i, false)) ∈ T.val.val).filter
            (· ∈ J)) = J.filter fun i ↦ StarIdx.leaf (toLex (i, false)) ∈ T.val.val := by
          ext i; simp only [Finset.mem_filter, and_iff_left_iff_imp, and_imp]
          exact fun h _ ↦ h
        rw [this]; rw [starBlockS, hJ] at hS; exact hS⟩
    refine ⟨B, Subtype.ext (Subtype.ext ?_)⟩
    have heq := star_eq_mkSet (T.val.val.erase StarIdx.center) (Finset.notMem_erase _ _)
    have hTeq' : T.val.val = insert StarIdx.center (T.val.val.erase StarIdx.center) :=
      (Finset.insert_erase hnT).symm
    have hIe : starBlockI (T.val.val.erase StarIdx.center) = I :=
      (by ext i; simp [starBlockI] : starBlockI (T.val.val.erase StarIdx.center) =
        starBlockI T.val.val).trans hI
    have hJe : starBlockJ (T.val.val.erase StarIdx.center) = J :=
      (by ext i; simp [starBlockJ] : starBlockJ (T.val.val.erase StarIdx.center) =
        starBlockJ T.val.val).trans hJ
    change insert StarIdx.center (starMkSet I J B.val) = T.val.val
    conv_rhs => rw [hTeq', heq]
    congr 1; dsimp only [B]
    have : ∀ (I₁ I₂ J₁ J₂ : Finset (Fin n)) (h1 : I₁ = I₂) (h2 : J₁ = J₂),
        starMkSet I₂ J₂
          ((J₂.filter fun i ↦ StarIdx.leaf (toLex (i, false)) ∈ T.val.val).subtype (· ∈ J₂)) =
        starMkSet I₁ J₁ ((J₁.filter fun i ↦
          StarIdx.leaf (toLex (i, false)) ∈ T.val.val.erase StarIdx.center).subtype (· ∈ J₁)) :=
      fun _ _ _ _ h1 h2 ↦ by subst h1; subst h2; congr 1; ext ⟨i, _⟩; simp
    exact this _ _ _ _ hIe hJe
  have hM_rk := rank_eq_submatrix_of_zero_outside M encR encC heR_inj heC_inj hcol_zero hrow_zero
  have hneg_rk : (-boolRaise k₀ J s).rank = (boolRaise k₀ J s).rank := by
    rw [show -boolRaise k₀ J s = (-1 : Matrix _ _ k₀) * boolRaise k₀ J s by simp]
    exact rank_mul_of_sq_eq_one_left _ (by simp) _
  rw [hM_rk, hM_eq, hneg_rk, boolRaise_rank, Fintype.card_coe]

/-- Exact rank of `ceDiffMatrix (starStructConst k₀ n) p` in characteristic zero. -/
private lemma starDiffMatrix_rank (k₀ : Type) [Field k₀] [CharZero k₀] (n p : ℕ) :
    (ceDiffMatrix (starStructConst k₀ n) p).rank =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset,
        ∑ J ∈ (Finset.univ \ I).powerset.filter (fun J ↦ 2 * I.card + J.card = p),
          ∑ s ∈ Finset.range J.card,
            min (Nat.choose J.card s) (Nat.choose J.card (s + 1)) := by
  let BlkF := Finset (Fin n) × Finset (Fin n) × Fin (n + 1)
  have hS_le : ∀ A : Finset (StarIdx n), starBlockS A < n + 1 := fun A ↦ by
    unfold starBlockS
    have := Finset.card_le_univ ((starBlockJ A).filter fun j ↦ StarIdx.leaf (toLex (j, false)) ∈ A)
    simp only [Fintype.card_fin] at this; omega
  let gR : CochainIdx (StarIdx n) (p + 1) → BlkF := fun T ↦
    (starBlockI T.val, starBlockJ T.val, ⟨starBlockS T.val - 1, by have := hS_le T.val; omega⟩)
  let gC : CochainIdx (StarIdx n) p → BlkF := fun S ↦
    (starBlockI S.val, starBlockJ S.val, ⟨starBlockS S.val, hS_le S.val⟩)
  have hblk_zero : ∀ T S, gR T ≠ gC S → ceDiffMatrix (starStructConst k₀ n) p T S = 0 := by
    intro T S hne; rw [starDiffMatrix_apply]; split_ifs with hcond
    · exfalso; apply hne; obtain ⟨_, _, j, hjT, hjF, hTeq⟩ := hcond
      obtain ⟨hI, hJ, hSeq⟩ := starBlock_step hjT hjF hTeq
      exact Prod.ext hI (Prod.ext hJ (Fin.ext (by dsimp only [gR, gC]; rw [hSeq]; omega)))
    · rfl
  rw [rank_eq_sum_blocks (ceDiffMatrix (starStructConst k₀ n) p) gR gC hblk_zero]
  have hblk_rk : ∀ b : BlkF,
      ((ceDiffMatrix (starStructConst k₀ n) p).submatrix
        (Subtype.val : { T // gR T = b } → _)
        (Subtype.val : { S // gC S = b } → _)).rank =
        if Disjoint b.1 b.2.1 ∧ 2 * b.1.card + b.2.1.card = p ∧ b.2.2.val < b.2.1.card
        then min (Nat.choose b.2.1.card b.2.2.val) (Nat.choose b.2.1.card (b.2.2.val + 1))
        else 0 := by
    rintro ⟨I, J, ⟨s, hs_lt⟩⟩; dsimp only
    by_cases hv : Disjoint I J ∧ 2 * I.card + J.card = p ∧ s < J.card
    · rw [ite_eq_left hv]; exact starBlock_rank_valid k₀ hv.1 hv.2.1 hs_lt
    · rw [ite_eq_right hv]
      have hM0 : (ceDiffMatrix (starStructConst k₀ n) p).submatrix
          (Subtype.val : { T // gR T = (I, J, ⟨s, hs_lt⟩) } → _)
          (Subtype.val : { S // gC S = (I, J, ⟨s, hs_lt⟩) } → _) = 0 := by
        ext T S; dsimp only [Matrix.submatrix_apply]; rw [starDiffMatrix_apply]
        refine ite_eq_right fun ⟨hnS, _, j, hjT, hjF, _⟩ ↦ hv ?_
        have hp := star_card_invariants S.val hnS
        have hI : starBlockI S.val.val = I := congrArg Prod.fst S.property
        have hJ : starBlockJ S.val.val = J := congrArg (Prod.fst ∘ Prod.snd) S.property
        have hS : starBlockS S.val.val = s := congrArg (Fin.val ∘ Prod.snd ∘ Prod.snd) S.property
        rw [hI, hJ] at hp
        refine ⟨hp.1, hp.2.1, ?_⟩
        have hjJ : j ∈ J := by rw [← hJ]; simp [starBlockJ, hjF, hjT]
        have hlt : (J.filter fun i ↦
            StarIdx.leaf (toLex (i, false)) ∈ S.val.val).card < J.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.filter_subset _ _, fun heq ↦ (by simp [hjF] : j ∉ _) (heq ▸ hjJ)⟩)
        have hs' : (J.filter fun i ↦
            StarIdx.leaf (toLex (i, false)) ∈ S.val.val).card = s := by
          have hf : ∀ (K : Finset (Fin n)), K = J →
              (K.filter fun i ↦ StarIdx.leaf (toLex (i, false)) ∈ S.val.val).card =
              (J.filter fun i ↦ StarIdx.leaf (toLex (i, false)) ∈ S.val.val).card :=
            fun _ hk ↦ by subst hk; rfl
          exact (hf _ hJ).symm.trans hS
        omega
      rw [hM0, Matrix.rank_zero]
  simp_rw [hblk_rk]; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_filter,
    ← Finset.sum_subset (Finset.subset_univ ((Finset.univ \ I).powerset))]
  · refine Finset.sum_congr rfl fun J hJ ↦ ?_
    have hdisj : Disjoint I J := Finset.disjoint_right.mpr fun j hj ↦
      (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hJ hj)).2
    by_cases hp : 2 * I.card + J.card = p
    · rw [ite_eq_left hp]
      have hJle : J.card ≤ n := by simpa using Finset.card_le_univ J
      rw [Fin.sum_univ_eq_sum_range (fun s ↦
        if Disjoint I J ∧ 2 * I.card + J.card = p ∧ s < J.card
        then min (Nat.choose J.card s) (Nat.choose J.card (s + 1)) else 0) (n + 1)]
      symm; rw [← Finset.sum_subset (Finset.range_mono (by omega : J.card ≤ n + 1))]
      · exact Finset.sum_congr rfl fun s hs ↦ by simp [hdisj, hp, Finset.mem_range.mp hs]
      · intro s _ hn; simp [show ¬(s < J.card) from fun h ↦ hn (Finset.mem_range.mpr h)]
    · rw [ite_eq_right hp]
      exact Finset.sum_eq_zero fun s _ ↦ ite_eq_right fun ⟨_, hp', _⟩ ↦ hp hp'
  · intro J _ hn; exact Finset.sum_eq_zero fun s _ ↦ ite_eq_right fun ⟨hdisj, _, _⟩ ↦
      hn (Finset.mem_powerset.mpr fun j hj ↦
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, Finset.disjoint_right.mp hdisj hj⟩)
end StarDifferential
section StarTheorems
/-- Counting subsets of `StarIdx n` omitting `none` grouped by `(I, J)`. -/
private lemma star_card_omit_none (n r : ℕ) :
    ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset,
      ∑ J ∈ (Finset.univ \ I).powerset.filter (fun J ↦ 2 * I.card + J.card = r),
        2 ^ J.card =
    Fintype.card { S : CochainIdx (StarIdx n) r // StarIdx.center ∉ S.val } := by
  let Dom := Σ I : Finset (Fin n),
    Σ J : { J : Finset (Fin n) // J ∈ (Finset.univ \ I).powerset.filter
      fun J ↦ 2 * I.card + J.card = r }, Finset J.val
  have hL : Fintype.card Dom = ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset,
      ∑ J ∈ (Finset.univ \ I).powerset.filter (fun J ↦ 2 * I.card + J.card = r), 2 ^ J.card := by
    rw [Fintype.card_sigma, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_finset, Fintype.card_coe]
    exact Finset.sum_coe_sort ((Finset.univ \ I).powerset.filter fun J ↦ 2 * I.card + J.card = r)
      (fun J ↦ 2 ^ J.card)
  rw [← hL]
  refine Fintype.card_congr
    { toFun := fun ⟨I, ⟨J, hJ⟩, A⟩ ↦
        have hdisj : Disjoint I J := Finset.disjoint_right.mpr fun j hj ↦
          (Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1 hj)).2
        let hp := starMkSet_props hdisj A
        ⟨⟨starMkSet I J A, hp.2.2.2.2.trans (Finset.mem_filter.mp hJ).2⟩, hp.1⟩
      invFun := fun ⟨S, hnS⟩ ↦
        have hinv := star_card_invariants S hnS
        let I := starBlockI S.val; let J := starBlockJ S.val
        have hJmem : J ∈ (Finset.univ \ I).powerset.filter (fun J ↦ 2 * I.card + J.card = r) :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun j hj ↦
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hinv.1 hj⟩,
            hinv.2.1⟩
        ⟨I, ⟨J, hJmem⟩, (J.filter fun j ↦ StarIdx.leaf (toLex (j, false)) ∈ S.val).subtype (· ∈ J)⟩
      left_inv := fun ⟨I, ⟨J, hJ⟩, A⟩ ↦ by
        have hdisj : Disjoint I J := Finset.disjoint_right.mpr fun j hj ↦
          (Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1 hj)).2
        have hp := starMkSet_props hdisj A
        have hIeq : starBlockI (starMkSet I J A) = I := hp.2.1
        have hJeq : starBlockJ (starMkSet I J A) = J := hp.2.2.1
        have hEq : ∀ (I' J' : Finset (Fin n)) (hI' : I' = I) (hJ' : J' = J)
            (hm' : J' ∈ (Finset.univ \ I').powerset.filter (fun K ↦ 2 * I'.card + K.card = r))
            (B : Finset J'), (∀ j (hj : j ∈ J'), ⟨j, hj⟩ ∈ B ↔ ⟨j, hJ' ▸ hj⟩ ∈ A) →
            (⟨I', ⟨J', hm'⟩, B⟩ : Dom) = ⟨I, ⟨J, hJ⟩, A⟩ :=
          fun _ _ h1 h2 hm' B hB ↦ by
            subst h1; subst h2; congr 1; congr 1; ext ⟨j, hj⟩; exact hB j hj
        exact hEq _ _ hIeq hJeq _ _ fun j hj ↦ by
          simp only [Finset.mem_subtype, Finset.mem_filter, starMkSet_mem_false]
          have hjJ : j ∈ J := hJeq ▸ hj
          simp [hj, hjJ, Finset.disjoint_right.mp hdisj hjJ]
      right_inv := fun ⟨S, hnS⟩ ↦ Subtype.ext (Subtype.ext (star_eq_mkSet S.val hnS).symm) }

/-- Explicit Betti numbers for star graphs `S_n = K_{1,n}` (Armstrong–Cairns–Jessup 1997;
ABGGLP 2025) over any field of characteristic zero:
`b_p(S_n) = choose (n + 1) ⌈p / 2⌉ * choose n ⌊p / 2⌋`. -/
theorem bettiNumber_starGraph (k₀ : Type) [Field k₀] [CharZero k₀] (n p : ℕ) :
    bettiNumber k₀ (starGraph n) p =
      Nat.choose (n + 1) ((p + 1) / 2) * Nat.choose n (p / 2) := by
  let b := (basis k₀ (starGraph n)).reindex (starIdxEquiv n).symm
  have h := finrank_cohomology_eq b (starStructConst k₀ n) (starStructConst_spec k₀ n) p
  have hcard : Fintype.card (StarIdx n) = 2 * n + 1 := card_starIdx n
  let f (q : ℕ) : ℕ :=
    ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset,
      ∑ J ∈ (Finset.univ \ I).powerset.filter (fun J ↦ 2 * I.card + J.card = q), 2 ^ J.card
  have hdim_split : ∀ q : ℕ,
      f q + (match q with | 0 => 0 | q' + 1 => f q') = Nat.choose (2 * n + 1) q := fun q ↦ by
    dsimp only [f]; rw [star_card_omit_none n q]
    cases q with
    | zero =>
      rw [add_zero, Nat.choose_zero_right]
      exact Fintype.card_eq_one_iff.mpr ⟨⟨⟨∅, rfl⟩, by simp⟩, fun ⟨S, _⟩ ↦
        Subtype.ext (Subtype.ext (Finset.card_eq_zero.mp S.property))⟩
    | succ q' =>
      dsimp only; rw [star_card_omit_none n q']
      have htot : Fintype.card (CochainIdx (StarIdx n) (q' + 1)) =
          Nat.choose (2 * n + 1) (q' + 1) := by
        rw [Fintype.card_subtype]
        have : Finset.univ.filter (fun s : Finset (StarIdx n) ↦ s.card = q' + 1) =
            Finset.univ.powersetCard (q' + 1) := by ext s; simp [Finset.mem_powersetCard]
        rw [this, Finset.card_powersetCard, Finset.card_univ, hcard]
      rw [← htot, ← Fintype.card_sum]
      exact Fintype.card_congr
        { toFun := fun x ↦ match x with
            | Sum.inl S => S.val
            | Sum.inr S => ⟨insert StarIdx.center S.val.val, by
                rw [Finset.card_insert_of_notMem S.property, S.val.property]⟩
          invFun := fun T ↦
            if ht : StarIdx.center ∈ T.val then
              Sum.inr ⟨⟨T.val.erase StarIdx.center,
                by rw [Finset.card_erase_of_mem ht, T.property]; omega⟩,
                Finset.notMem_erase _ _⟩
            else Sum.inl ⟨T, ht⟩
          left_inv := fun x ↦ by cases x with
            | inl S => simp [S.property]
            | inr S => simp [Finset.erase_insert S.property]
          right_inv := fun T ↦ by
            dsimp only; split_ifs with ht
            · exact Subtype.ext (Finset.insert_erase ht)
            · rfl }
  have hrk_le : ∀ q : ℕ, (ceDiffMatrix (starStructConst k₀ n) q).rank ≤ f q := fun q ↦ by
    rw [starDiffMatrix_rank k₀ n q]
    exact Finset.sum_le_sum fun I _ ↦ Finset.sum_le_sum fun J _ ↦ by
      rw [← Nat.sum_range_choose J.card, Finset.sum_range_succ]
      exact (Finset.sum_le_sum fun s _ ↦ min_le_left _ _).trans (Nat.le_add_right _ _)
  have hdiff_eq : ∀ q : ℕ,
      f q - (ceDiffMatrix (starStructConst k₀ n) q).rank =
        Nat.choose n ((q + 1) / 2) * Nat.choose n (q / 2) := fun q ↦ by
    rw [starDiffMatrix_rank k₀ n q, ← sum_middle_choose_eq_pair n q]; dsimp only [f]
    have hsum_add :
        (∑ I ∈ (Finset.univ : Finset (Fin n)).powerset,
          ∑ J ∈ (Finset.univ \ I).powerset.filter (fun J ↦ 2 * I.card + J.card = q),
            Nat.choose J.card (J.card / 2)) +
        (∑ I ∈ (Finset.univ : Finset (Fin n)).powerset,
          ∑ J ∈ (Finset.univ \ I).powerset.filter (fun J ↦ 2 * I.card + J.card = q),
            ∑ s ∈ Finset.range J.card, min (Nat.choose J.card s) (Nat.choose J.card (s + 1))) =
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset,
          ∑ J ∈ (Finset.univ \ I).powerset.filter (fun J ↦ 2 * I.card + J.card = q),
            2 ^ J.card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      have hJsum := sum_choose_sub_min_eq J.card
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self J.card),
        min_eq_right (Nat.zero_le _), Nat.sub_zero, Nat.choose_self] at hJsum
      have htot := Nat.sum_range_choose J.card
      rw [Finset.sum_range_succ, Nat.choose_self] at htot
      have hcomb : (∑ s ∈ Finset.range J.card,
          (Nat.choose J.card s - min (Nat.choose J.card s) (Nat.choose J.card (s + 1)))) +
          ∑ s ∈ Finset.range J.card, min (Nat.choose J.card s) (Nat.choose J.card (s + 1)) =
          ∑ s ∈ Finset.range J.card, Nat.choose J.card s := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ Nat.sub_add_cancel (min_le_left _ _)
      omega
    omega
  change Module.finrank k₀ _ = _
  rw [h, hcard, ← hdim_split p]
  cases p with
  | zero => simpa using hdiff_eq 0
  | succ q =>
    have h1 := hdiff_eq (q + 1); have h2 := hdiff_eq q
    have hl1 := hrk_le (q + 1); have hl2 := hrk_le q
    have hpascal : Nat.choose n ((q + 2) / 2) * Nat.choose n ((q + 1) / 2) +
        Nat.choose n ((q + 1) / 2) * Nat.choose n (q / 2) =
        Nat.choose (n + 1) ((q + 2) / 2) * Nat.choose n ((q + 1) / 2) := by
      by_cases hev : q % 2 = 0
      · rw [show (q + 2) / 2 = q / 2 + 1 by omega, show (q + 1) / 2 = q / 2 by omega,
          Nat.choose_succ_succ]; ring
      · rw [show (q + 2) / 2 = q / 2 + 1 by omega, show (q + 1) / 2 = q / 2 + 1 by omega,
          Nat.choose_succ_succ]; ring
    have hq_eq : f (q + 1) + f q - (ceDiffMatrix (starStructConst k₀ n) (q + 1)).rank -
        (ceDiffMatrix (starStructConst k₀ n) q).rank =
        (f (q + 1) - (ceDiffMatrix (starStructConst k₀ n) (q + 1)).rank) +
        (f q - (ceDiffMatrix (starStructConst k₀ n) q).rank) := by omega
    have hsub_eq := hq_eq.trans (by rw [h1, h2, hpascal])
    exact hsub_eq

/-- Total cohomology dimension of star graphs (ABGGLP 2025) over any field of characteristic
zero: `b(S_n, 1) = 2 * choose (2n + 1) n`. -/
theorem totalBetti_starGraph (k₀ : Type) [Field k₀] [CharZero k₀] (n : ℕ) :
    (poincarePoly k₀ (starGraph n)).eval 1 = 2 * Nat.choose (2 * n + 1) n := by
  have hd : Fintype.card (Fin (n + 1)) + Fintype.card (OrderedEdge (starGraph n)) = 2 * n + 1 := by
    have h := Fintype.card_congr (starIdxEquiv n)
    rw [card_starIdx, Fintype.card_sum] at h; exact h.symm
  rw [poincarePoly, hd, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, one_pow, mul_one,
    bettiNumber_starGraph]
  have hpair : ∀ m : ℕ, ∑ p ∈ Finset.range (2 * m),
        Nat.choose (n + 1) ((p + 1) / 2) * Nat.choose n (p / 2) =
      (∑ l ∈ Finset.range m, Nat.choose (n + 1) l * Nat.choose n l) +
      (∑ l ∈ Finset.range m, Nat.choose (n + 1) (l + 1) * Nat.choose n l) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ,
        show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
        show 2 * m / 2 = m by omega]; ring
  have hv1 : ∑ l ∈ Finset.range (n + 1), Nat.choose (n + 1) l * Nat.choose n l =
      Nat.choose (2 * n + 1) n := by
    have hv := Nat.add_choose_eq (n + 1) n n
    rw [show n + 1 + n = 2 * n + 1 by omega,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ Nat.choose (n + 1) i * Nat.choose n j) n] at hv
    rw [hv]
    exact Finset.sum_congr rfl fun l hl ↦ by
      rw [Nat.choose_symm (by rw [Finset.mem_range] at hl; omega : l ≤ n)]
  have hv2 : ∑ l ∈ Finset.range (n + 1), Nat.choose (n + 1) (l + 1) * Nat.choose n l =
      Nat.choose (2 * n + 1) (n + 1) := by
    have hv := Nat.add_choose_eq (n + 1) n (n + 1)
    rw [show n + 1 + n = 2 * n + 1 by omega,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ Nat.choose (n + 1) i * Nat.choose n j) (n + 1),
      Finset.sum_range_succ', Nat.sub_zero, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
      mul_zero, add_zero] at hv
    rw [hv]
    exact Finset.sum_congr rfl fun l hl ↦ by
      rw [← Nat.choose_symm (by rw [Finset.mem_range] at hl; omega : l ≤ n),
        show n + 1 - (l + 1) = n - l by omega]
  have hsym : Nat.choose (2 * n + 1) (n + 1) = Nat.choose (2 * n + 1) n := by
    rw [← Nat.choose_symm (by omega : n + 1 ≤ 2 * n + 1), show 2 * n + 1 - (n + 1) = n by omega]
  rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, hpair (n + 1), hv1, hv2, hsym, ← two_mul]

/-- Characterization of essential `(m + 1)`-subsets of `StarIdx (m + 1)`. -/
private lemma star_ess_mid_iff {m : ℕ} (S : CochainIdx (StarIdx (m + 1)) (m + 1)) :
    S.val.biUnion (fun x ↦ genSupport (starGraph (m + 1)) (starIdxEquiv (m + 1) x)) =
      Finset.univ ↔
      StarIdx.center ∉ S.val ∧ starBlockI S.val = ∅ ∧ starBlockJ S.val = Finset.univ ∧
        starBlockS S.val < m + 1 := by
  have hbi : S.val.biUnion (fun x ↦ genSupport (starGraph (m + 1)) (starIdxEquiv (m + 1) x)) =
      S.val.biUnion (starSupport (m + 1)) :=
    Finset.biUnion_congr rfl fun x _ ↦ (starSupport_eq (m + 1) x).symm
  rw [hbi]
  have hleaf : ∀ j : Fin (m + 1),
      j.succ ∈ S.val.biUnion (starSupport (m + 1)) ↔
        StarIdx.leaf (toLex (j, false)) ∈ S.val ∨
          StarIdx.leaf (toLex (j, true)) ∈ S.val := fun j ↦ by
    simp only [Finset.mem_biUnion]; constructor
    · rintro ⟨x, hx, hj⟩; cases x with
      | center => simp [starSupport, Fin.succ_ne_zero] at hj
      | leaf p =>
        cases hb : (ofLex p).2 <;> simp [starSupport, hb, Fin.succ_ne_zero] at hj
        · have hp : p = toLex (j, false) :=
            (toLex_ofLex p).symm.trans (congrArg toLex (Prod.ext hj.symm hb))
          exact Or.inl (hp ▸ hx)
        · have hp : p = toLex (j, true) :=
            (toLex_ofLex p).symm.trans (congrArg toLex (Prod.ext hj.symm hb))
          exact Or.inr (hp ▸ hx)
    · rintro (hF | hT)
      · exact ⟨_, hF, by simp [starSupport]⟩
      · exact ⟨_, hT, by simp [starSupport]⟩
  have hhub : (0 : Fin (m + 2)) ∈ S.val.biUnion (starSupport (m + 1)) ↔
      StarIdx.center ∈ S.val ∨ ∃ j : Fin (m + 1), StarIdx.leaf (toLex (j, true)) ∈ S.val := by
    simp only [Finset.mem_biUnion]; constructor
    · rintro ⟨x, hx, h0⟩; cases x with
      | center => exact Or.inl hx
      | leaf p =>
        cases hb : (ofLex p).2
        · simp [starSupport, hb] at h0; exact absurd h0.symm (Fin.succ_ne_zero _)
        · have hp : p = toLex ((ofLex p).1, true) :=
            (toLex_ofLex p).symm.trans (congrArg toLex (Prod.ext rfl hb))
          exact Or.inr ⟨(ofLex p).1, hp ▸ hx⟩
    · rintro (hn | ⟨j, hT⟩)
      · exact ⟨StarIdx.center, hn, by simp [starSupport]⟩
      · exact ⟨_, hT, by simp [starSupport]⟩
  constructor
  · intro hall
    have hcov : ∀ j : Fin (m + 1),
        StarIdx.leaf (toLex (j, false)) ∈ S.val ∨ StarIdx.leaf (toLex (j, true)) ∈ S.val :=
      fun j ↦ (hleaf j).mp (hall.symm ▸ Finset.mem_univ _)
    have hcnt : ∀ j : Fin (m + 1),
        1 ≤ (if StarIdx.leaf (toLex (j, false)) ∈ S.val then 1 else 0) +
            (if StarIdx.leaf (toLex (j, true)) ∈ S.val then 1 else 0) := fun j ↦ by
      rcases hcov j with h | h <;> simp [h]
    have hsum : S.val.card = (if StarIdx.center ∈ S.val then 1 else 0) + ∑ j : Fin (m + 1),
        ((if StarIdx.leaf (toLex (j, false)) ∈ S.val then 1 else 0) +
         (if StarIdx.leaf (toLex (j, true)) ∈ S.val then 1 else 0)) := by
      calc S.val.card = ∑ x : StarIdx (m + 1), if x ∈ S.val then 1 else 0 := by
            rw [← Finset.card_filter]; congr 1; ext x; simp
        _ = _ := by
          rw [← Equiv.sum_comp (starIdxOptionEquiv (m + 1)).symm, Fintype.sum_option,
            show (starIdxOptionEquiv (m + 1)).symm none = StarIdx.center from rfl,
            show (∑ x : Fin (m + 1) ×ₗ Bool,
              if (starIdxOptionEquiv (m + 1)).symm (some x) ∈ S.val then 1 else 0) =
              ∑ x : Fin (m + 1) ×ₗ Bool, if StarIdx.leaf x ∈ S.val then 1 else 0 from rfl,
            show (Finset.univ : Finset (Fin (m + 1) ×ₗ Bool)) = Finset.univ.image toLex from by
              ext x; simp,
            Finset.sum_image (f := fun x : Fin (m + 1) ×ₗ Bool ↦
              if StarIdx.leaf x ∈ S.val then 1 else 0) (fun _ _ _ _ h ↦ toLex.injective h),
            Fintype.sum_prod_type]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [Fintype.sum_bool, add_comm]
    have hge_sum : m + 1 ≤ ∑ j : Fin (m + 1),
        ((if StarIdx.leaf (toLex (j, false)) ∈ S.val then 1 else 0) +
         (if StarIdx.leaf (toLex (j, true)) ∈ S.val then 1 else 0)) :=
      (by simp : m + 1 = ∑ _j : Fin (m + 1), 1).trans_le (Finset.sum_le_sum fun j _ ↦ hcnt j)
    rw [S.property] at hsum
    have hnS : StarIdx.center ∉ S.val := fun hn ↦ by simp [hn] at hsum; omega
    have hsum_eq : ∑ j : Fin (m + 1),
        ((if StarIdx.leaf (toLex (j, false)) ∈ S.val then 1 else 0) +
         (if StarIdx.leaf (toLex (j, true)) ∈ S.val then 1 else 0)) = ∑ _j : Fin (m + 1), 1 := by
      simp only [hnS, ↓reduceIte, zero_add] at hsum
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      omega
    have heq1 : ∀ j : Fin (m + 1),
        (if StarIdx.leaf (toLex (j, false)) ∈ S.val then 1 else 0) +
        (if StarIdx.leaf (toLex (j, true)) ∈ S.val then 1 else 0) = 1 :=
      fun j ↦ (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hcnt i)).mp hsum_eq.symm j (Finset.mem_univ j)
        |>.symm
    have hI : starBlockI S.val = ∅ := by
      ext j; simp only [starBlockI, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      rintro ⟨hF, hT⟩; have := heq1 j; simp [hF, hT] at this
    have hJ : starBlockJ S.val = Finset.univ := by
      ext j; simp only [starBlockJ, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have := heq1 j; by_cases hF : StarIdx.leaf (toLex (j, false)) ∈ S.val <;>
        by_cases hT : StarIdx.leaf (toLex (j, true)) ∈ S.val <;> simp [hF, hT] at this ⊢
    obtain ⟨j₀, hj₀⟩ := (hhub.mp (hall.symm ▸ Finset.mem_univ _)).resolve_left hnS
    have hj₀F : StarIdx.leaf (toLex (j₀, false)) ∉ S.val := fun hF ↦ by
      have := heq1 j₀; simp [hF, hj₀] at this
    have hSlt : starBlockS S.val < m + 1 := by
      rw [starBlockS, hJ]
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun heq ↦
          (by simp [hj₀F] : j₀ ∉ Finset.univ.filter fun j ↦ StarIdx.leaf (toLex (j, false)) ∈ S.val)
            (heq ▸ Finset.mem_univ j₀)⟩)
      simpa using hlt
    exact ⟨hnS, hI, hJ, hSlt⟩
  · rintro ⟨_, _, hJ, hSlt⟩; ext v; simp only [Finset.mem_univ, iff_true]
    refine Fin.cases ?_ (fun j ↦ ?_) v
    · rw [hhub]; right; by_contra hall; push Not at hall
      have hfeq : (Finset.univ.filter fun j : Fin (m + 1) ↦
          StarIdx.leaf (toLex (j, false)) ∈ S.val) =
          Finset.univ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hne := (Finset.mem_filter.mp (hJ ▸ Finset.mem_univ j : j ∈ starBlockJ S.val)).2
        by_contra hF; exact hne (by simp [hF, hall j])
      have : starBlockS S.val = m + 1 := by rw [starBlockS, hJ, hfeq]; simp
      omega
    · rw [hleaf]
      have hne := (Finset.mem_filter.mp (hJ ▸ Finset.mem_univ j : j ∈ starBlockJ S.val)).2
      by_cases hF : StarIdx.leaf (toLex (j, false)) ∈ S.val
      · exact Or.inl hF
      · right; by_contra hT; exact hne (by simp [hF, hT])

/-- No `m`-subset of `StarIdx (m + 1)` has full vertex support. -/
private lemma star_ess_prev_empty (m : ℕ) :
    IsEmpty (EssIdxOf (starGraph (m + 1)) (starIdxEquiv (m + 1)) m) := ⟨fun S ↦ by
  have hbi : S.val.val.biUnion (fun x ↦ genSupport (starGraph (m + 1)) (starIdxEquiv (m + 1) x)) =
      S.val.val.biUnion (starSupport (m + 1)) :=
    Finset.biUnion_congr rfl fun x _ ↦ (starSupport_eq (m + 1) x).symm
  have hcov : m + 2 ≤ (S.val.val.biUnion (starSupport (m + 1))).card := by
    rw [← hbi, S.property, Finset.card_univ, Fintype.card_fin]
  have hsub : S.val.val.biUnion (starSupport (m + 1)) ⊆
      {0} ∪ S.val.val.biUnion (fun x ↦ match x with
        | .center => ∅ | .leaf p => {(ofLex p).1.succ}) := by
    intro v hv; obtain ⟨x, hx, hvx⟩ := Finset.mem_biUnion.mp hv
    cases x with
    | center => exact Finset.mem_union_left _ (by simpa [starSupport] using hvx)
    | leaf p =>
      cases hb : (ofLex p).2 <;>
        simp only [starSupport, hb, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton,
          Finset.mem_insert] at hvx
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, hx, by simp [hvx]⟩)
      · rcases hvx with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_singleton_self 0)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, hx, by simp⟩)
  let g : StarIdx (m + 1) → Finset (Fin (m + 2)) := fun x ↦
    match x with | .center => ∅ | .leaf p => {(ofLex p).1.succ}
  have hsum_le : (S.val.val.biUnion g).card ≤ S.val.val.card :=
    Finset.card_biUnion_le.trans (calc
      ∑ x ∈ S.val.val, (g x).card
        ≤ ∑ _ ∈ S.val.val, (1 : ℕ) :=
          Finset.sum_le_sum (f := fun x ↦ (g x).card) (g := fun _ ↦ 1)
            fun x _ ↦ by dsimp only [g]; cases x <;> simp
      _ = S.val.val.card := by simp)
  have hle' : (S.val.val.biUnion (starSupport (m + 1))).card ≤ S.val.val.card + 1 :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by
      rw [Finset.card_singleton, add_comm 1 _]; exact Nat.add_le_add_right hsum_le 1))
  rw [S.val.property] at hle'; omega⟩

/-- Equivalence identifying middle essential indices of `S_{m+1}` with proper subsets of
`Fin (m + 1)`. -/
private def starEssMidEquiv (m : ℕ) :
    { A : Finset (Fin (m + 1)) // A.card < m + 1 } ≃
      EssIdxOf (starGraph (m + 1)) (starIdxEquiv (m + 1)) (m + 1) where
  toFun := fun ⟨A, hA⟩ ↦
    let A' : Finset (Finset.univ : Finset (Fin (m + 1))) := A.subtype (· ∈ Finset.univ)
    let hp := starMkSet_props (Finset.disjoint_empty_left (Finset.univ : Finset (Fin (m + 1)))) A'
    have hcard : (starMkSet ∅ Finset.univ A').card = m + 1 := by rw [hp.2.2.2.2]; simp
    ⟨⟨starMkSet ∅ Finset.univ A', hcard⟩,
      (star_ess_mid_iff ⟨starMkSet ∅ Finset.univ A', hcard⟩).mpr
        ⟨hp.1, hp.2.1, hp.2.2.1, by rw [hp.2.2.2.1, Finset.card_subtype]; simpa using hA⟩⟩
  invFun := fun S ↦
    have hs := (star_ess_mid_iff S.val).mp S.property
    ⟨Finset.univ.filter fun j ↦ StarIdx.leaf (toLex (j, false)) ∈ S.val.val,
      by simpa [starBlockS, hs.2.2.1] using hs.2.2.2⟩
  left_inv := fun ⟨A, _⟩ ↦ Subtype.ext <| by
    ext j; simp [starMkSet_mem_false, Finset.mem_subtype]
  right_inv := fun S ↦ Subtype.ext <| Subtype.ext <| by
    have hs := (star_ess_mid_iff S.val).mp S.property
    have heq := star_eq_mkSet S.val.val hs.1
    change starMkSet ∅ Finset.univ _ = S.val.val
    refine Eq.trans ?_ heq.symm
    have : ∀ (I' J' : Finset (Fin (m + 1))) (h1 : I' = ∅) (h2 : J' = Finset.univ),
        starMkSet ∅ Finset.univ ((Finset.univ.filter fun j ↦
          StarIdx.leaf (toLex (j, false)) ∈ S.val.val).subtype (· ∈ Finset.univ)) =
        starMkSet I' J'
          ((J'.filter fun j ↦ StarIdx.leaf (toLex (j, false)) ∈ S.val.val).subtype (· ∈ J')) :=
      fun _ _ h1 h2 ↦ by subst h1; subst h2; rfl
    exact this _ _ hs.2.1 hs.2.2.1

/-- Rank of the middle essential differential of `S_{m+1}` in characteristic zero. -/
private lemma star_ess_mid_rank (k₀ : Type) [Field k₀] [CharZero k₀] (m : ℕ) :
    (essDiffMatrixOf (starGraph (m + 1)) (starIdxEquiv (m + 1))
      (starStructConst k₀ (m + 1)) (m + 1)).rank =
    ∑ s ∈ Finset.range (m + 1),
      min (Nat.choose (m + 1) s) (Nat.choose (m + 1) (s + 1)) := by
  classical
  let Ess := EssIdxOf (starGraph (m + 1)) (starIdxEquiv (m + 1))
  let M := essDiffMatrixOf (starGraph (m + 1)) (starIdxEquiv (m + 1))
    (starStructConst k₀ (m + 1)) (m + 1)
  let gC (S : Ess (m + 1)) : Option (Fin (m + 1)) :=
    some ⟨starBlockS S.val.val, ((star_ess_mid_iff S.val).mp S.property).2.2.2⟩
  let gR (T : Ess (m + 2)) : Option (Fin (m + 1)) :=
    if h : StarIdx.center ∈ T.val.val ∧ starBlockI T.val.val = ∅ ∧
        starBlockJ T.val.val = Finset.univ ∧
        0 < starBlockS T.val.val ∧ starBlockS T.val.val ≤ m + 1
    then some ⟨starBlockS T.val.val - 1, by have := h.2.2.2.2; omega⟩ else none
  rw [rank_eq_sum_blocks M gR gC fun T S hne ↦ by
    change ceDiffMatrix (starStructConst k₀ (m + 1)) (m + 1) T.val S.val = 0
    rw [starDiffMatrix_apply]; refine ite_eq_right fun ⟨_, hnT, _, hjT, hjF, hTeq⟩ ↦ hne ?_
    have hs := (star_ess_mid_iff S.val).mp S.property
    obtain ⟨hI, hJ, hSeq⟩ := starBlock_step hjT hjF hTeq
    have hcond : StarIdx.center ∈ T.val.val ∧ starBlockI T.val.val = ∅ ∧
        starBlockJ T.val.val = Finset.univ ∧ 0 < starBlockS T.val.val ∧
        starBlockS T.val.val ≤ m + 1 :=
      ⟨hnT, hI.trans hs.2.1, hJ.trans hs.2.2.1, by omega, by have := hs.2.2.2; omega⟩
    simp only [gR, gC, dite_eq_left hcond, Option.some.injEq]
    exact Fin.ext (by change starBlockS T.val.val - 1 = starBlockS S.val.val; omega)]
  rw [Fintype.sum_option]
  have hnone : (M.submatrix (Subtype.val : { T // gR T = none } → _)
      (Subtype.val : { S // gC S = none } → _)).rank = 0 := by
    have hemp : IsEmpty { S // gC S = none } := ⟨fun ⟨_, h⟩ ↦ by simp [gC] at h⟩
    have hle := Matrix.rank_le_card_width (M.submatrix (Subtype.val : { T // gR T = none } → _)
      (Subtype.val : { S // gC S = none } → _))
    rw [@Fintype.card_eq_zero _ _ hemp] at hle; exact Nat.eq_zero_of_le_zero hle
  rw [hnone, zero_add, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  let equivC : CochainIdx (Fin (m + 1)) s.val ≃ { S // gC S = some s } :=
    { toFun := fun A ↦
        ⟨starEssMidEquiv m ⟨A.val, by rw [A.property]; exact s.isLt⟩, by
          have hp := starMkSet_props
            (Finset.disjoint_empty_left (Finset.univ : Finset (Fin (m + 1))))
            (A.val.subtype (· ∈ Finset.univ))
          simp only [gC, starEssMidEquiv, Equiv.coe_fn_mk, Option.some.injEq]
          exact Fin.ext (show starBlockS (starMkSet ∅ Finset.univ
              (A.val.subtype (· ∈ Finset.univ))) = s.val by
            rw [hp.2.2.2.1, Finset.card_subtype]; simpa using A.property)⟩
      invFun := fun ⟨S, hS⟩ ↦
        ⟨((starEssMidEquiv m).symm S).val, by
          have hv := congrArg Fin.val (Option.some.inj hS)
          simpa [starEssMidEquiv, gC, starBlockS,
            ((star_ess_mid_iff S.val).mp S.property).2.2.1] using hv⟩
      left_inv := fun A ↦ Subtype.ext (congrArg (·.val) ((starEssMidEquiv m).symm_apply_apply _))
      right_inv := fun ⟨S, _⟩ ↦ Subtype.ext ((starEssMidEquiv m).apply_symm_apply S) }
  let equivR : CochainIdx (Fin (m + 1)) (s.val + 1) ≃ { T // gR T = some s } :=
    { toFun := fun B ↦
        let B' : Finset (Finset.univ : Finset (Fin (m + 1))) := B.val.subtype (· ∈ Finset.univ)
        let hp := starMkSet_props
          (Finset.disjoint_empty_left (Finset.univ : Finset (Fin (m + 1)))) B'
        have hcard : (insert StarIdx.center (starMkSet ∅ Finset.univ B')).card = m + 2 := by
          rw [Finset.card_insert_of_notMem hp.1, hp.2.2.2.2]; simp
        have hess : (insert StarIdx.center (starMkSet ∅ Finset.univ B')).biUnion
            (fun x ↦ genSupport (starGraph (m + 1)) (starIdxEquiv (m + 1) x)) = Finset.univ := by
          rw [Finset.biUnion_congr rfl fun x _ ↦ (starSupport_eq (m + 1) x).symm]
          ext v; simp only [Finset.mem_univ, iff_true, Finset.mem_biUnion]
          refine Fin.cases ⟨StarIdx.center, Finset.mem_insert_self _ _,
            by simp [starSupport]⟩ (fun j ↦ ?_) v
          by_cases hj : j ∈ B.val
          · exact ⟨_, Finset.mem_insert_of_mem ((starMkSet_mem_false j).mpr
              (Or.inr ⟨Finset.mem_univ j, by simpa [B', Finset.mem_subtype] using hj⟩)),
              by simp [starSupport]⟩
          · exact ⟨_, Finset.mem_insert_of_mem ((starMkSet_mem_true j).mpr
              (Or.inr ⟨Finset.mem_univ j, by simpa [B', Finset.mem_subtype] using hj⟩)),
              by simp [starSupport]⟩
        have hS' : starBlockS (insert StarIdx.center (starMkSet ∅ Finset.univ B')) = s.val + 1 := by
          rw [starBlockS_insert_none, hp.2.2.2.1, Finset.card_subtype]; simpa using B.property
        ⟨⟨⟨insert StarIdx.center (starMkSet ∅ Finset.univ B'), hcard⟩, hess⟩, by
          have hcond : StarIdx.center ∈ insert StarIdx.center (starMkSet ∅ Finset.univ B') ∧
              starBlockI (insert StarIdx.center (starMkSet ∅ Finset.univ B')) = ∅ ∧
              starBlockJ (insert StarIdx.center (starMkSet ∅ Finset.univ B')) = Finset.univ ∧
              0 < starBlockS (insert StarIdx.center (starMkSet ∅ Finset.univ B')) ∧
              starBlockS (insert StarIdx.center (starMkSet ∅ Finset.univ B')) ≤ m + 1 :=
            ⟨Finset.mem_insert_self _ _, (starBlockI_insert_none _).trans hp.2.1,
              (starBlockJ_insert_none _).trans hp.2.2.1, by omega, by have := s.isLt; omega⟩
          simp only [gR, dite_eq_left hcond, Option.some.injEq]
          exact Fin.ext (by change starBlockS _ - 1 = s.val; omega)⟩
      invFun := fun ⟨T, hT⟩ ↦
        have hc : StarIdx.center ∈ T.val.val ∧ starBlockI T.val.val = ∅ ∧
            starBlockJ T.val.val = Finset.univ ∧ 0 < starBlockS T.val.val ∧
            starBlockS T.val.val ≤ m + 1 := by
          by_contra hnot; simp [gR, hnot] at hT
        have hv : starBlockS T.val.val = s.val + 1 := by
          simp only [gR, dite_eq_left hc, Option.some.injEq] at hT
          have hv' : starBlockS T.val.val - 1 = s.val := congrArg Fin.val hT
          have := hc.2.2.2.1; omega
        ⟨Finset.univ.filter fun j ↦ StarIdx.leaf (toLex (j, false)) ∈ T.val.val, by
          simpa [starBlockS, hc.2.2.1] using hv⟩
      left_inv := fun B ↦ Subtype.ext <| by ext j; simp [starMkSet_mem_false, Finset.mem_subtype]
      right_inv := fun ⟨T, hT⟩ ↦ Subtype.ext <| Subtype.ext <| Subtype.ext <| by
        have hc : StarIdx.center ∈ T.val.val ∧ starBlockI T.val.val = ∅ ∧
            starBlockJ T.val.val = Finset.univ ∧ 0 < starBlockS T.val.val ∧
            starBlockS T.val.val ≤ m + 1 := by
          by_contra hnot; simp [gR, hnot] at hT
        have heq := star_eq_mkSet (T.val.val.erase StarIdx.center) (Finset.notMem_erase _ _)
        have hTeq : T.val.val = insert StarIdx.center (T.val.val.erase StarIdx.center) :=
          (Finset.insert_erase hc.1).symm
        change insert StarIdx.center (starMkSet ∅ Finset.univ _) = T.val.val
        conv_rhs => rw [hTeq, heq]
        have hI' : starBlockI (T.val.val.erase StarIdx.center) = ∅ := by
          rw [← hc.2.1]; ext i; simp [starBlockI]
        have hJ' : starBlockJ (T.val.val.erase StarIdx.center) = Finset.univ := by
          rw [← hc.2.2.1]; ext i; simp [starBlockJ]
        generalize hIa : starBlockI (T.val.val.erase StarIdx.center) = Ia at hI' ⊢
        generalize hJa : starBlockJ (T.val.val.erase StarIdx.center) = Ja at hJ' ⊢
        subst hI'; subst hJ'; congr 2; ext ⟨j, _⟩; simp }
  let eU : CochainIdx (Fin (m + 1)) s.val ≃
      CochainIdx (Finset.univ : Finset (Fin (m + 1))) s.val :=
    { toFun := fun A ↦ ⟨A.val.subtype (· ∈ Finset.univ), by
        rw [Finset.card_subtype]; simpa using A.property⟩
      invFun := fun A' ↦ ⟨A'.val.image Subtype.val, by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, A'.property]⟩
      left_inv := fun A ↦ Subtype.ext <| by ext j; simp
      right_inv := fun A' ↦ Subtype.ext <| by ext ⟨j, _⟩; simp }
  let eU' : CochainIdx (Fin (m + 1)) (s.val + 1) ≃
      CochainIdx (Finset.univ : Finset (Fin (m + 1))) (s.val + 1) :=
    { toFun := fun B ↦ ⟨B.val.subtype (· ∈ Finset.univ), by
        rw [Finset.card_subtype]; simpa using B.property⟩
      invFun := fun B' ↦ ⟨B'.val.image Subtype.val, by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, B'.property]⟩
      left_inv := fun B ↦ Subtype.ext <| by ext j; simp
      right_inv := fun B' ↦ Subtype.ext <| by ext ⟨j, _⟩; simp }
  have hmat : ((M.submatrix (Subtype.val : { T // gR T = some s } → _)
      (Subtype.val : { S // gC S = some s } → _)).submatrix equivR equivC) =
      (-boolRaise k₀ (Finset.univ : Finset (Fin (m + 1))) s.val).submatrix eU' eU := by
    ext B A
    exact starDiffMatrix_mkSet_eq k₀
      (Finset.disjoint_empty_left (Finset.univ : Finset (Fin (m + 1)))) (by simp) (eU' B) (eU A)
  rw [← rank_submatrix_equiv_eq _ equivR equivC, hmat,
    rank_submatrix_equiv_eq _ eU' eU,
    show -boolRaise k₀ (Finset.univ : Finset (Fin (m + 1))) s.val =
      (-1 : Matrix _ _ k₀) * boolRaise k₀ (Finset.univ : Finset (Fin (m + 1))) s.val by
      ext i j; simp [Matrix.neg_apply, Matrix.mul_apply, Matrix.one_apply],
    rank_mul_of_sq_eq_one_left _ (by simp) _, boolRaise_rank, Fintype.card_coe, Finset.card_fin]

/-- Middle essential Betti number of star graphs (ABGGLP 2025) over any field of characteristic
zero: `β_n(S_n) = choose n ⌊n / 2⌋ - 1` for `n > 0`. -/
theorem essentialBetti_starGraph_diag (k₀ : Type) [Field k₀] [CharZero k₀] (n : ℕ) (hn : 0 < n) :
    essentialBetti k₀ (starGraph n) n = Nat.choose n (n / 2) - 1 := by
  cases n with
  | zero => omega
  | succ m =>
    let b := (basis k₀ (starGraph (m + 1))).reindex (starIdxEquiv (m + 1)).symm
    have hb : ∀ i, b i = genElem k₀ (starGraph (m + 1)) (starIdxEquiv (m + 1) i) := fun i ↦ by
      simp only [b, Module.Basis.reindex_apply, Equiv.symm_symm]
      cases starIdxEquiv (m + 1) i <;> simp [basis_inl, basis_inr, genElem]
    rw [essentialBetti_eq_rank_formula_of_equiv (starGraph (m + 1)) (starIdxEquiv (m + 1))
      b hb (starStructConst k₀ (m + 1)) (starStructConst_spec k₀ (m + 1)) (m + 1)]
    have hd_prev : (essDiffMatrixOf (starGraph (m + 1)) (starIdxEquiv (m + 1))
        (starStructConst k₀ (m + 1)) m).rank = 0 := by
      have hle := Matrix.rank_le_card_width
        (essDiffMatrixOf (starGraph (m + 1)) (starIdxEquiv (m + 1))
          (starStructConst k₀ (m + 1)) m)
      rw [@Fintype.card_eq_zero _ _ (star_ess_prev_empty m)] at hle
      exact Nat.eq_zero_of_le_zero hle
    have hcard_n : Fintype.card (EssIdxOf (starGraph (m + 1)) (starIdxEquiv (m + 1)) (m + 1)) =
        2 ^ (m + 1) - 1 := by
      rw [← Fintype.card_congr (starEssMidEquiv m), Fintype.card_subtype]
      have : Finset.univ.filter (fun A : Finset (Fin (m + 1)) ↦ A.card < m + 1) =
          Finset.univ.erase Finset.univ := by
        ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        exact ⟨fun h heq ↦ by rw [heq] at h; simp at h, fun hne ↦ by
          have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ A, hne⟩)
          simpa using this⟩
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_finset, Fintype.card_fin]
    dsimp only
    rw [hd_prev, Nat.sub_zero, hcard_n, star_ess_mid_rank k₀ m]
    have hsum := sum_choose_sub_min_eq (m + 1)
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self (m + 1)),
      min_eq_right (Nat.zero_le _), Nat.sub_zero, Nat.choose_self] at hsum
    have htot := Nat.sum_range_choose (m + 1)
    rw [Finset.sum_range_succ, Nat.choose_self] at htot
    have hadd : (∑ s ∈ Finset.range (m + 1),
        (Nat.choose (m + 1) s - min (Nat.choose (m + 1) s) (Nat.choose (m + 1) (s + 1)))) +
        ∑ s ∈ Finset.range (m + 1),
          min (Nat.choose (m + 1) s) (Nat.choose (m + 1) (s + 1)) =
        ∑ s ∈ Finset.range (m + 1), Nat.choose (m + 1) s := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ Nat.sub_add_cancel (min_le_left _ _)
    omega
end StarTheorems
end DaniMainkar
