/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Literature.MultidegreeGranular

/-!
# Granularity of star graphs (Hanlon–Moon–Park 2026)

Proves that every star graph `S_n` is granular over any field `k₀ : Type` of characteristic zero
(`DaniMainkar.Literature.isGranular_starGraph`), using the `ℕ^V`-multidegree block rank formula from
`LieCohomology.DaniMainkar.Literature.MultidegreeGranular` and the Boolean raising rank theorem
`boolRaise_rank`.

Note: Hanlon–Moon–Park's spider and path granularity theorems are deferred as follow-up work.
-/

@[expose] public section

namespace DaniMainkar.Literature

open LieModule.Cohomology LieCohomology.Compute

section StarGranular

private noncomputable def starGenWt {n : ℕ} : StarIdx n → Fin (n + 1) →₀ ℕ
  | StarIdx.center => Finsupp.single 0 1
  | StarIdx.leaf q =>
      if (ofLex q).2 then Finsupp.single 0 1 + Finsupp.single (ofLex q).1.succ 1
      else Finsupp.single (ofLex q).1.succ 1

private lemma starSetMultideg_eq {n : ℕ} (S : Finset (StarIdx n)) :
    setMultideg (starGraph n) (S.image (starIdxEquiv n)) = ∑ x ∈ S, starGenWt x := by
  unfold setMultideg
  rw [Finset.sum_image (fun _ _ _ _ h ↦ (starIdxEquiv n).injective h)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  cases x with
  | center => rfl
  | leaf q => cases hb : (ofLex q).2 <;> simp [starIdxEquiv, genMultideg, starGenWt, hb]

private lemma starWeight_eq_iff {n : ℕ} (μ : Fin (n + 1) →₀ ℕ) (S : Finset (StarIdx n))
    (I J : Finset (Fin n)) (hI : I = Finset.univ.filter fun j ↦ μ j.succ = 2)
    (hJ : J = Finset.univ.filter fun j ↦ μ j.succ = 1) :
    setMultideg (starGraph n) (S.image (starIdxEquiv n)) = μ ↔
      (∀ j : Fin n, μ j.succ ≤ 2) ∧ starBlockI S = I ∧ starBlockJ S = J ∧
      μ 0 = (if StarIdx.center ∈ S then 1 else 0) + I.card + (J.card - starBlockS S) := by
  classical
  have hdisj : Disjoint I J := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    rw [hI] at h1; rw [hJ] at h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hleaf : ∀ j : Fin n,
      setMultideg (starGraph n) (S.image (starIdxEquiv n)) j.succ =
        (if StarIdx.leaf (toLex (j, false)) ∈ S then 1 else 0) +
        (if StarIdx.leaf (toLex (j, true)) ∈ S then 1 else 0) := fun j ↦ by
    rw [starSetMultideg_eq, sum_apply]
    trans ∑ x ∈ S, ((if x = StarIdx.leaf (toLex (j, false)) then 1 else 0) +
        (if x = StarIdx.leaf (toLex (j, true)) then 1 else 0))
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      cases x with
      | center => simp [starGenWt, Fin.succ_ne_zero]
      | leaf q =>
        cases hb : (ofLex q).2
        · have hq : q = toLex ((ofLex q).1, false) :=
            (toLex_ofLex q).symm.trans (congrArg toLex (Prod.ext rfl hb))
          rw [hq]; by_cases hj : (ofLex q).1 = j <;> simp [starGenWt, hj]
        · have hq : q = toLex ((ofLex q).1, true) :=
            (toLex_ofLex q).symm.trans (congrArg toLex (Prod.ext rfl hb))
          rw [hq]; by_cases hj : (ofLex q).1 = j <;>
            simp [starGenWt, hj, Fin.succ_ne_zero]
    · rw [Finset.sum_add_distrib]; simp [Finset.sum_ite_eq']
  have h0_val : starBlockI S = I → starBlockJ S = J →
      setMultideg (starGraph n) (S.image (starIdxEquiv n)) 0 =
        (if StarIdx.center ∈ S then 1 else 0) + I.card + (J.card - starBlockS S) := by
    intro hIeq hJeq; rw [starSetMultideg_eq, sum_apply]
    have hterm : ∀ x ∈ S, starGenWt x 0 =
        (if x = StarIdx.center then 1 else 0) +
        (match x with | StarIdx.center => 0 | StarIdx.leaf q => if (ofLex q).2 then 1 else 0) :=
      fun x _ ↦ by
        cases x with
        | center => simp [starGenWt]
        | leaf q => cases hb : (ofLex q).2 <;> simp [starGenWt, hb, Ne.symm (Fin.succ_ne_zero _)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
    let pT : StarIdx n → Bool := fun
      | StarIdx.center => false | StarIdx.leaf q => (ofLex q).2
    have htr : (∑ x ∈ S, match x with
        | StarIdx.center => 0 | StarIdx.leaf q => if (ofLex q).2 then 1 else 0) =
        (Finset.univ.filter fun j : Fin n ↦ StarIdx.leaf (toLex (j, true)) ∈ S).card := by
      have hc1 : (∑ x ∈ S, match x with
          | StarIdx.center => 0 | StarIdx.leaf q => if (ofLex q).2 then 1 else 0) =
          (S.filter fun x ↦ pT x = true).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_congr rfl fun x _ ↦ by
          cases x with | center => simp [pT] | leaf q => cases (ofLex q).2 <;> simp [pT]
      rw [hc1]
      refine Finset.card_bij (fun x _ ↦ match x with
          | StarIdx.center => ⟨0, by cases x <;> simp_all [pT]⟩
          | StarIdx.leaf q => (ofLex q).1) ?_ ?_ ?_
      · intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxS, hb⟩
        cases x with
        | center => simp [pT] at hb
        | leaf q =>
          have hq : q = toLex ((ofLex q).1, true) :=
            (toLex_ofLex q).symm.trans (congrArg toLex (Prod.ext rfl (by simpa [pT] using hb)))
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq ▸ hxS⟩
      · intro x₁ h1 x₂ h2 heq
        rcases Finset.mem_filter.mp h1 with ⟨_, hb1⟩
        rcases Finset.mem_filter.mp h2 with ⟨_, hb2⟩
        cases x₁ with
        | center => simp [pT] at hb1
        | leaf q₁ => cases x₂ with
          | center => simp [pT] at hb2
          | leaf q₂ =>
            have hq1 : q₁ = toLex ((ofLex q₁).1, true) :=
              (toLex_ofLex q₁).symm.trans (congrArg toLex (Prod.ext rfl (by simpa [pT] using hb1)))
            have hq2 : q₂ = toLex ((ofLex q₂).1, true) :=
              (toLex_ofLex q₂).symm.trans (congrArg toLex (Prod.ext rfl (by simpa [pT] using hb2)))
            rw [hq1, hq2]; exact congrArg (fun j ↦ StarIdx.leaf (toLex (j, true))) heq
      · intro j hj
        exact ⟨StarIdx.leaf (toLex (j, true)),
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, rfl⟩, rfl⟩
    rw [htr]
    have hpart : (Finset.univ.filter fun j : Fin n ↦ StarIdx.leaf (toLex (j, true)) ∈ S) =
        I ∪ (J.filter fun j ↦ StarIdx.leaf (toLex (j, false)) ∉ S) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        ← hIeq, ← hJeq, starBlockI, starBlockJ]
      by_cases h1 : StarIdx.leaf (toLex (j, false)) ∈ S <;>
        by_cases h2 : StarIdx.leaf (toLex (j, true)) ∈ S <;> simp [h1, h2]
    have hJcard : (J.filter fun j ↦ StarIdx.leaf (toLex (j, false)) ∉ S).card =
        J.card - starBlockS S := by
      have hadd := Finset.card_filter_add_card_filter_not
        (s := J) (p := fun j ↦ StarIdx.leaf (toLex (j, false)) ∈ S)
      have hs : (J.filter fun j ↦ StarIdx.leaf (toLex (j, false)) ∈ S).card = starBlockS S := by
        unfold starBlockS; rw [hJeq]
      omega
    rw [hpart, Finset.card_union_of_disjoint (hdisj.mono_right (Finset.filter_subset _ _)),
      hJcard]; omega
  constructor
  · intro hμ
    have hIeq : starBlockI S = I := by
      rw [hI]; ext j; simp only [starBlockI, Finset.mem_filter, Finset.mem_univ, true_and,
        ← hμ, hleaf j]
      by_cases hF : StarIdx.leaf (toLex (j, false)) ∈ S <;>
        by_cases hT : StarIdx.leaf (toLex (j, true)) ∈ S <;> simp [hF, hT]
    have hJeq : starBlockJ S = J := by
      rw [hJ]; ext j; simp only [starBlockJ, Finset.mem_filter, Finset.mem_univ, true_and,
        ← hμ, hleaf j]
      by_cases hF : StarIdx.leaf (toLex (j, false)) ∈ S <;>
        by_cases hT : StarIdx.leaf (toLex (j, true)) ∈ S <;> simp [hF, hT]
    exact ⟨fun j ↦ by rw [← hμ, hleaf j]; split_ifs <;> omega, hIeq, hJeq,
      by rw [← hμ]; exact h0_val hIeq hJeq⟩
  · rintro ⟨hle, hIeq, hJeq, h0⟩
    ext v; cases v using Fin.cases with
    | zero => rw [h0_val hIeq hJeq, h0]
    | succ j =>
      rw [hleaf j]
      have h1 : j ∈ starBlockI S ↔ μ j.succ = 2 := by rw [hIeq, hI]; simp
      have h2 : j ∈ starBlockJ S ↔ μ j.succ = 1 := by rw [hJeq, hJ]; simp
      have := hle j
      by_cases hF : StarIdx.leaf (toLex (j, false)) ∈ S <;>
        by_cases hT : StarIdx.leaf (toLex (j, true)) ∈ S <;>
        simp [starBlockI, starBlockJ, hF, hT] at h1 h2 ⊢ <;> omega

private lemma starDiff_enc_eq (k₀ : Type) [Field k₀] {n s : ℕ}
    {I J : Finset (Fin n)} (hdisj : Disjoint I J) {p₀ : ℕ}
    (encC : CochainIdx J s → CochainIdx (StarIdx n) p₀)
    (encR : CochainIdx J (s + 1) → CochainIdx (StarIdx n) (p₀ + 1))
    (hC : ∀ A, (encC A).val = starMkSet I J A.val)
    (hR : ∀ B, (encR B).val = insert StarIdx.center (starMkSet I J B.val))
    (B : CochainIdx J (s + 1)) (A : CochainIdx J s) :
    ceDiffMatrix (starStructConst k₀ n) p₀ (encR B) (encC A) = (-boolRaise k₀ J s) B A := by
  rw [starDiffMatrix_apply, Matrix.neg_apply]
  dsimp only [boolRaise]
  by_cases hAB : A.val ⊆ B.val
  · rw [ite_eq_left hAB]
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show (B.val \ A.val).card = 1 by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAB, B.property, A.property]; omega)
    have hjB : j ∈ B.val := (Finset.mem_sdiff.mp (hj ▸ Finset.mem_singleton_self j)).1
    have hjA : j ∉ A.val := (Finset.mem_sdiff.mp (hj ▸ Finset.mem_singleton_self j)).2
    have hB_eq : B.val = insert j A.val := by
      rw [← Finset.union_sdiff_of_subset hAB, hj]; ext z; simp
    refine ite_eq_left ⟨by rw [hC]; exact (starMkSet_props hdisj A.val).1,
      by rw [hR]; exact Finset.mem_insert_self _ _, j.val,
      by rw [hC]; exact (starMkSet_mem_true j.val).mpr (Or.inr ⟨j.property, fun ⟨_, hA⟩ ↦ hjA hA⟩),
      by rw [hC]; exact fun h ↦ by
           rcases (starMkSet_mem_false j.val).mp h with hi | ⟨_, hA⟩
           · exact Finset.disjoint_right.mp hdisj j.property hi
           · exact hjA hA, ?_⟩
    rw [hR, hC]; ext x; cases x with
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
          · exact Or.inr ⟨hJ, fun ⟨h, hB⟩ ↦ hB.elim
              (fun heq ↦ hne (congrArg Subtype.val heq)) fun hA ↦ hnot ⟨h, hA⟩⟩
  · rw [ite_eq_right hAB, neg_zero]
    refine ite_eq_right fun ⟨_, _, j, _, _, hEq⟩ ↦ hAB fun x hxA ↦ ?_
    have hm : StarIdx.leaf (toLex (x.val, false)) ∈ insert StarIdx.center (starMkSet I J B.val) :=
      by rw [← hR, hEq, hC]
         exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
           (Finset.mem_erase.mpr ⟨by simp,
             (starMkSet_mem_false x.val).mpr (Or.inr ⟨x.property, hxA⟩)⟩))
    simp only [Finset.mem_insert, reduceCtorEq, false_or, starMkSet_mem_false] at hm
    exact hm.elim (fun hi ↦ absurd hi (Finset.disjoint_right.mp hdisj x.property))
      (fun ⟨_, hB⟩ ↦ hB)

private lemma starBlock_mkSet_congr {n : ℕ} {I J : Finset (Fin n)} {S : Finset (StarIdx n)}
    (hI : starBlockI S = I) (hJ : starBlockJ S = J) :
    starMkSet I J ((J.filter fun j ↦ StarIdx.leaf (toLex (j, false)) ∈ S).subtype (· ∈ J)) =
      starMkSet (starBlockI S) (starBlockJ S)
        ((starBlockJ S |>.filter fun j ↦ StarIdx.leaf (toLex (j, false)) ∈ S).subtype
          (· ∈ starBlockJ S)) := by
  subst hI; subst hJ; rfl

private lemma starBlock_subtype_card {n : ℕ} {J : Finset (Fin n)} {S : Finset (StarIdx n)}
    (hJ : starBlockJ S = J) :
    ((J.filter fun j ↦ StarIdx.leaf (toLex (j, false)) ∈ S).subtype (· ∈ J)).card =
      starBlockS S := by
  rw [Finset.card_subtype, show (J.filter fun j ↦ _).filter (· ∈ J) =
    J.filter fun j ↦ StarIdx.leaf (toLex (j, false)) ∈ S by
      ext j; simp only [Finset.mem_filter, and_iff_left_iff_imp, and_imp]; exact fun h _ ↦ h,
    starBlockS, hJ]

/-- **Hanlon–Moon–Park (2026), `arXiv:2612.37901v1`**: every star graph `S_n` is granular over
any field `k₀ : Type` of characteristic zero. -/
theorem isGranular_starGraph (k₀ : Type) [Field k₀] [CharZero k₀] (n : ℕ) :
    IsGranular k₀ (starGraph n) := by
  intro μ
  let I : Finset (Fin n) := Finset.univ.filter fun j ↦ μ j.succ = 2
  let J : Finset (Fin n) := Finset.univ.filter fun j ↦ μ j.succ = 1
  have hdisj : Disjoint I J := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  let wt {q : ℕ} (S : CochainIdx (StarIdx n) q) : Fin (n + 1) →₀ ℕ :=
    setMultideg (starGraph n) (S.val.image (starIdxEquiv n))
  have hwt_iff := fun S ↦ starWeight_eq_iff μ S I J rfl rfl
  have hzero_of_empty : ∀ q : ℕ, IsEmpty { S : CochainIdx (StarIdx n) q // wt S = μ } →
      multidegBetti k₀ (starGraph n) μ q = 0 := fun q _ ↦ by
    rw [(multidegBetti_eq_block_sub_rank k₀ (starGraph n) (starIdxEquiv n)
      (starStructConst k₀ n) (starStructConst_spec k₀ n) μ q).2, Fintype.card_eq_zero]; simp
  let p₀ := 2 * I.card + J.card
  by_cases hgood : (∀ j : Fin n, μ j.succ ≤ 2) ∧ I.card ≤ μ 0 ∧ μ 0 ≤ I.card + J.card + 1
  · by_cases htop : μ 0 = I.card + J.card + 1
    · refine ⟨p₀ + 1, fun q hq ↦ hzero_of_empty q ⟨fun ⟨S, hS⟩ ↦ ?_⟩⟩
      obtain ⟨_, hIeq, hJeq, h0⟩ := (hwt_iff S.val).mp hS
      by_cases hc : StarIdx.center ∈ S.val
      · have hS0 : starBlockS (S.val.erase StarIdx.center) = starBlockS S.val := by
          unfold starBlockS; congr 1; ext j; simp [starBlockJ]
        have hinv := star_card_invariants ⟨S.val.erase StarIdx.center, by
          rw [Finset.card_erase_of_mem hc, S.property]⟩ (by simp)
        rw [show starBlockI (S.val.erase StarIdx.center) = I by
              ext j; simpa [starBlockI] using congrArg (j ∈ ·) hIeq,
            show starBlockJ (S.val.erase StarIdx.center) = J by
              ext j; simpa [starBlockJ] using congrArg (j ∈ ·) hJeq, hS0] at hinv
        have hSpos : 1 ≤ q := by rw [← S.property]; exact Finset.card_pos.mpr ⟨_, hc⟩
        have := hinv.2.1; omega
      · simp [hc] at h0; omega
    · let s := I.card + J.card - μ 0
      have hcard_empty : ∀ q : ℕ, q ≠ p₀ → q ≠ p₀ + 1 →
          IsEmpty { S : CochainIdx (StarIdx n) q // wt S = μ } := fun q h1 h2 ↦
        ⟨fun ⟨S, hS⟩ ↦ by
          obtain ⟨_, hIeq, hJeq, _⟩ := (hwt_iff S.val).mp hS
          by_cases hc : StarIdx.center ∈ S.val
          · have hinv := star_card_invariants ⟨S.val.erase StarIdx.center, by
              rw [Finset.card_erase_of_mem hc, S.property]⟩ (by simp)
            rw [show starBlockI (S.val.erase StarIdx.center) = I by
                  ext j; simpa [starBlockI] using congrArg (j ∈ ·) hIeq,
                show starBlockJ (S.val.erase StarIdx.center) = J by
                  ext j; simpa [starBlockJ] using congrArg (j ∈ ·) hJeq] at hinv
            have hSpos : 1 ≤ q := by rw [← S.property]; exact Finset.card_pos.mpr ⟨_, hc⟩
            have := hinv.2.1; omega
          · have hinv := star_card_invariants S hc
            rw [hIeq, hJeq] at hinv; exact h1 hinv.2.1.symm⟩
      let encC (A : CochainIdx J s) : { S : CochainIdx (StarIdx n) p₀ // wt S = μ } :=
        have hp := starMkSet_props hdisj A.val
        ⟨⟨starMkSet I J A.val, hp.2.2.2.2⟩,
          (hwt_iff _).mpr ⟨hgood.1, hp.2.1, hp.2.2.1, by
            have hsc : starBlockS (starMkSet I J A.val) = s := hp.2.2.2.1.trans A.property
            have hle_a : s ≤ J.card := by
              rw [← A.property]; exact A.val.card_le_univ.trans_eq (Fintype.card_coe J)
            have hnc : StarIdx.center ∉ starMkSet I J A.val := hp.1
            change μ 0 = (if StarIdx.center ∈ starMkSet I J A.val then 1 else 0) +
              I.card + (J.card - starBlockS (starMkSet I J A.val))
            rw [hsc, ite_eq_right hnc]; omega⟩⟩
      let encR (B : CochainIdx J (s + 1)) :
          { T : CochainIdx (StarIdx n) (p₀ + 1) // wt T = μ } :=
        have hp := starMkSet_props hdisj B.val
        ⟨⟨insert StarIdx.center (starMkSet I J B.val), by
            rw [Finset.card_insert_of_notMem hp.1, hp.2.2.2.2]⟩,
          (hwt_iff _).mpr ⟨hgood.1,
            by rw [starBlockI_insert_none, hp.2.1],
            by rw [starBlockJ_insert_none, hp.2.2.1],
            by have hsc : starBlockS (insert StarIdx.center (starMkSet I J B.val)) = s + 1 := by
                 rw [starBlockS_insert_none, hp.2.2.2.1, B.property]
               have hle_b : s + 1 ≤ J.card := by
                 rw [← B.property]; exact B.val.card_le_univ.trans_eq (Fintype.card_coe J)
               change μ 0 = (if StarIdx.center ∈ insert StarIdx.center (starMkSet I J B.val)
                 then 1 else 0) + I.card +
                 (J.card - starBlockS (insert StarIdx.center (starMkSet I J B.val)))
               rw [ite_eq_left (Finset.mem_insert_self _ _), hsc]; omega⟩⟩
      have heC_bij : Function.Bijective encC := ⟨fun A₁ A₂ h ↦ Subtype.ext <| by
        ext j; have hv := Finset.ext_iff.mp (congrArg (fun S ↦ S.val.val) h)
          (StarIdx.leaf (toLex (j.val, false)))
        simp only [encC, starMkSet_mem_false, Finset.disjoint_right.mp hdisj j.property,
          false_or, j.property, exists_true_left] at hv; exact hv,
        fun ⟨S, hS⟩ ↦ by
          obtain ⟨_, hIeq, hJeq, h0⟩ := (hwt_iff S.val).mp hS
          have hnc : StarIdx.center ∉ S.val := fun hc ↦ by
            have hinv := star_card_invariants ⟨S.val.erase StarIdx.center, by
              rw [Finset.card_erase_of_mem hc, S.property]⟩ (by simp)
            rw [show starBlockI (S.val.erase StarIdx.center) = I by
                  ext j; simpa [starBlockI] using congrArg (j ∈ ·) hIeq,
                show starBlockJ (S.val.erase StarIdx.center) = J by
                  ext j; simpa [starBlockJ] using congrArg (j ∈ ·) hJeq] at hinv
            have hSpos : 1 ≤ p₀ := by rw [← S.property]; exact Finset.card_pos.mpr ⟨_, hc⟩
            have := hinv.2.1; omega
          have hSc : starBlockS S.val = s := by
            have hle_s : starBlockS S.val ≤ J.card := by
              have := (star_card_invariants S hnc).2.2; rwa [hJeq] at this
            rw [ite_eq_right hnc] at h0; omega
          refine ⟨⟨(J.filter fun j ↦ StarIdx.leaf (toLex (j, false)) ∈ S.val).subtype (· ∈ J),
            (starBlock_subtype_card hJeq).trans hSc⟩, Subtype.ext (Subtype.ext <|
            (starBlock_mkSet_congr hIeq hJeq).trans (star_eq_mkSet S.val hnc).symm)⟩⟩
      have heR_bij : Function.Bijective encR := ⟨fun B₁ B₂ h ↦ Subtype.ext <| by
        ext j; have hv := Finset.ext_iff.mp (congrArg (fun T ↦ T.val.val) h)
          (StarIdx.leaf (toLex (j.val, false)))
        simp only [encR, Finset.mem_insert, reduceCtorEq, false_or, starMkSet_mem_false,
          Finset.disjoint_right.mp hdisj j.property, false_or, j.property, exists_true_left] at hv
        exact hv,
        fun ⟨T, hT⟩ ↦ by
          obtain ⟨_, hIeq, hJeq, h0⟩ := (hwt_iff T.val).mp hT
          have hc : StarIdx.center ∈ T.val := by
            by_contra hnc; have hinv := star_card_invariants T hnc
            rw [hIeq, hJeq] at hinv; have := hinv.2.1; omega
          let T' := T.val.erase StarIdx.center
          have hIe : starBlockI T' = I := by
            ext i; simpa [T', starBlockI] using congrArg (i ∈ ·) hIeq
          have hJe : starBlockJ T' = J := by
            ext i; simpa [T', starBlockJ] using congrArg (i ∈ ·) hJeq
          have hTc : starBlockS T.val = s + 1 := by
            have hinv := star_card_invariants ⟨T', by
              rw [Finset.card_erase_of_mem hc, T.property]⟩ (by simp [T'])
            have hS0 : starBlockS T' = starBlockS T.val := by
              unfold starBlockS; congr 1; ext j; simp [T', starBlockJ]
            have hle_t : starBlockS T.val ≤ J.card := by
              have := hinv.2.2; rwa [hS0, hJe] at this
            rw [ite_eq_left hc] at h0; omega
          refine ⟨⟨(J.filter fun j ↦ StarIdx.leaf (toLex (j, false)) ∈ T.val).subtype (· ∈ J),
            (starBlock_subtype_card hJeq).trans hTc⟩, Subtype.ext (Subtype.ext ?_)⟩
          change insert StarIdx.center (starMkSet I J
            ((J.filter fun j ↦ StarIdx.leaf (toLex (j, false)) ∈ T.val).subtype (· ∈ J))) = T.val
          have hsub_eq :
              (J.filter fun j ↦ StarIdx.leaf (toLex (j, false)) ∈ T.val).subtype (· ∈ J) =
              (J.filter fun j ↦ StarIdx.leaf (toLex (j, false)) ∈ T').subtype (· ∈ J) := by
            ext j; simp [T']
          conv_rhs => rw [← Finset.insert_erase hc]
          congr 1; rw [hsub_eq]
          exact (starBlock_mkSet_congr hIe hJe).trans (star_eq_mkSet T' (by simp [T'])).symm⟩
      let Mblk := (ceDiffMatrix (starStructConst k₀ n) p₀).submatrix
        (Subtype.val : { T : CochainIdx (StarIdx n) (p₀ + 1) // wt T = μ } → _)
        (Subtype.val : { S : CochainIdx (StarIdx n) p₀ // wt S = μ } → _)
      have hM_eq : Mblk.submatrix encR encC = -boolRaise k₀ J s := by
        ext B A; exact starDiff_enc_eq k₀ hdisj (fun A ↦ (encC A).val) (fun B ↦ (encR B).val)
          (fun _ ↦ rfl) (fun _ ↦ rfl) B A
      have hM_rk : Mblk.rank = min (J.card.choose s) (J.card.choose (s + 1)) := by
        have hsub_rk := rank_eq_submatrix_of_zero_outside Mblk encR encC heR_bij.1 heC_bij.1
          (fun S hnot _ ↦ absurd (heC_bij.2 S) hnot) (fun T hnot _ ↦ absurd (heR_bij.2 T) hnot)
        have hneg : (-boolRaise k₀ J s).rank = (boolRaise k₀ J s).rank := by
          rw [show -boolRaise k₀ J s = (-1 : Matrix _ _ k₀) * boolRaise k₀ J s by simp]
          exact rank_mul_of_sq_eq_one_left _ (by simp) _
        rw [hsub_rk, hM_eq, hneg, boolRaise_rank, Fintype.card_coe]
      have hcard_C : Fintype.card { S : CochainIdx (StarIdx n) p₀ // wt S = μ } =
          J.card.choose s := by
        rw [← Fintype.card_congr (Equiv.ofBijective encC heC_bij), Fintype.card_subtype,
          show (Finset.univ.filter fun t : Finset J ↦ t.card = s) = Finset.univ.powersetCard s by
            ext t; simp [Finset.mem_powersetCard],
          Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe]
      have hcard_R : Fintype.card { T : CochainIdx (StarIdx n) (p₀ + 1) // wt T = μ } =
          J.card.choose (s + 1) := by
        rw [← Fintype.card_congr (Equiv.ofBijective encR heR_bij), Fintype.card_subtype,
          show (Finset.univ.filter fun t : Finset J ↦ t.card = s + 1) =
            Finset.univ.powersetCard (s + 1) by ext t; simp [Finset.mem_powersetCard],
          Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe]
      have hb_p0 : multidegBetti k₀ (starGraph n) μ p₀ =
          J.card.choose s - min (J.card.choose s) (J.card.choose (s + 1)) := by
        have hb := (multidegBetti_eq_block_sub_rank k₀ (starGraph n) (starIdxEquiv n)
          (starStructConst k₀ n) (starStructConst_spec k₀ n) μ p₀).2
        dsimp only at hb; rw [hb, hcard_C, hM_rk]
        cases hp0 : p₀ with
        | zero => simp
        | succ q =>
          have hE := hcard_empty q (by omega) (by omega)
          change _ - ((ceDiffMatrix (starStructConst k₀ n) q).submatrix
            (Subtype.val : { T : CochainIdx (StarIdx n) (q + 1) // wt T = μ } → _)
            (Subtype.val : { S : CochainIdx (StarIdx n) q // wt S = μ } → _)).rank = _
          rw [show (ceDiffMatrix (starStructConst k₀ n) q).submatrix
              (Subtype.val : { T : CochainIdx (StarIdx n) (q + 1) // wt T = μ } → _)
              (Subtype.val : { S : CochainIdx (StarIdx n) q // wt S = μ } → _) = 0 from
              by ext _ S; exact isEmptyElim S, Matrix.rank_zero, Nat.sub_zero]
      have hb_p1 : multidegBetti k₀ (starGraph n) μ (p₀ + 1) =
          J.card.choose (s + 1) - min (J.card.choose s) (J.card.choose (s + 1)) := by
        have hb := (multidegBetti_eq_block_sub_rank k₀ (starGraph n) (starIdxEquiv n)
          (starStructConst k₀ n) (starStructConst_spec k₀ n) μ (p₀ + 1)).2
        dsimp only at hb; rw [hb, hcard_R]
        change J.card.choose (s + 1) - _ - Mblk.rank = _
        have hE := hcard_empty (p₀ + 2) (by omega) (by omega)
        rw [show (ceDiffMatrix (starStructConst k₀ n) (p₀ + 1)).submatrix
            (Subtype.val : { T : CochainIdx (StarIdx n) (p₀ + 2) // wt T = μ } → _)
            (Subtype.val : { S : CochainIdx (StarIdx n) (p₀ + 1) // wt S = μ } → _) = 0 from
            by ext T _; exact isEmptyElim T, Matrix.rank_zero, Nat.sub_zero, hM_rk]
      by_cases hcmp : J.card.choose s ≤ J.card.choose (s + 1)
      · refine ⟨p₀ + 1, fun q hq ↦ ?_⟩
        by_cases hqp : q = p₀
        · subst hqp; rw [hb_p0, min_eq_left hcmp, Nat.sub_self]
        · exact hzero_of_empty q (hcard_empty q hqp hq)
      · refine ⟨p₀, fun q hq ↦ ?_⟩
        by_cases hqp : q = p₀ + 1
        · subst hqp; rw [hb_p1, min_eq_right (le_of_not_ge hcmp), Nat.sub_self]
        · exact hzero_of_empty q (hcard_empty q hq hqp)
  · refine ⟨0, fun q _ ↦ hzero_of_empty q ⟨fun ⟨S, hS⟩ ↦ hgood ?_⟩⟩
    obtain ⟨hle, hIeq, hJeq, h0⟩ := (hwt_iff S.val).mp hS
    have hle_s : starBlockS S.val ≤ J.card := by
      have : starBlockS S.val ≤ (starBlockJ S.val).card := Finset.card_filter_le _ _
      rwa [hJeq] at this
    refine ⟨hle, by split_ifs at h0 <;> omega, by split_ifs at h0 <;> omega⟩

end StarGranular

end DaniMainkar.Literature
