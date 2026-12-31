/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Literature.Common
public import Mathlib.Tactic.LinearCombination

/-!
# Boolean-lattice sl₂ rank formula

Proves the characteristic-zero rank formula oolRaise_rank and the telescoping identity
sum_choose_sub_min_eq for the covering-relation matrix on a finite Boolean lattice, used by
LieCohomology.DaniMainkar.Literature.StarGraphs.
-/

@[expose] public section

namespace DaniMainkar.Literature

open LieCohomology.Compute

section BooleanLattice

/-- Raising (covering-relation) matrix on the Boolean lattice of `α` from size `s` to `s + 1`. -/
def boolRaise (k : Type*) [CommRing k] (α : Type*) [DecidableEq α] (s : ℕ) :
    Matrix (CochainIdx α (s + 1)) (CochainIdx α s) k :=
  fun T' T ↦ if T.val ⊆ T'.val then 1 else 0

/-- Lowering matrix on the Boolean lattice of `α`: transpose of `boolRaise`. -/
private def boolLower (k : Type*) [CommRing k] (α : Type*) [DecidableEq α] (s : ℕ) :
    Matrix (CochainIdx α s) (CochainIdx α (s + 1)) k :=
  Matrix.transpose (boolRaise k α s)

/-- `sl₂` commutator identity on the Boolean lattice of `α` (`s = 0`). -/
private lemma boolLower_mul_boolRaise_zero {k : Type*} [CommRing k] {α : Type*} [Fintype α]
    [DecidableEq α] :
    boolLower k α 0 * boolRaise k α 0 =
      (Fintype.card α : k) • (1 : Matrix (CochainIdx α 0) (CochainIdx α 0) k) := by
  ext T₁ T₂
  have h1 : T₁ = T₂ := Subtype.ext (by
    rw [Finset.card_eq_zero.mp T₁.property, Finset.card_eq_zero.mp T₂.property])
  subst h1
  simp only [Matrix.mul_apply, boolLower, Matrix.transpose_apply, boolRaise, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hsub : ∀ U : CochainIdx α 1, T₁.val ⊆ U.val := fun U ↦ by
    rw [Finset.card_eq_zero.mp T₁.property]; exact Finset.empty_subset _
  simp only [hsub, ↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : Fintype.card (CochainIdx α 1) = Fintype.card α := by
    rw [Fintype.card_subtype]
    have : Finset.univ.filter (fun s : Finset α ↦ s.card = 1) = Finset.univ.powersetCard 1 := by
      ext s; simp [Finset.mem_powersetCard]
    rw [this, Finset.card_powersetCard, Finset.card_univ, Nat.choose_one_right]
  rw [hc]

/-- `sl₂` commutator identity on the Boolean lattice of `α` (`s + 1`). -/
private lemma boolLower_mul_boolRaise_sub {k : Type*} [CommRing k] {α : Type*} [Fintype α]
    [DecidableEq α] (s : ℕ) :
    boolLower k α (s + 1) * boolRaise k α (s + 1) - boolRaise k α s * boolLower k α s =
      ((Fintype.card α : k) - 2 * ((s + 1 : ℕ) : k)) •
        (1 : Matrix (CochainIdx α (s + 1)) (CochainIdx α (s + 1)) k) := by
  ext A B
  simp only [Matrix.sub_apply, Matrix.mul_apply, boolLower, Matrix.transpose_apply, boolRaise,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hLHS1 : (∑ U : CochainIdx α (s + 2), if B.val ⊆ U.val then
      (if A.val ⊆ U.val then (1 : k) else 0) else 0) =
      ((Finset.univ.filter fun U : CochainIdx α (s + 2) ↦
        A.val ⊆ U.val ∧ B.val ⊆ U.val).card : k) := by
    simp only [← ite_and, and_comm (a := B.val ⊆ _), Finset.sum_boole]
  have hLHS2 : (∑ V : CochainIdx α s, if V.val ⊆ B.val then
      (if V.val ⊆ A.val then (1 : k) else 0) else 0) =
      ((Finset.univ.filter fun V : CochainIdx α s ↦
        V.val ⊆ A.val ∧ V.val ⊆ B.val).card : k) := by
    simp only [← ite_and, and_comm (a := _ ⊆ B.val), Finset.sum_boole]
  rw [hLHS1, hLHS2]
  by_cases hAB : A = B
  · subst hAB; rw [ite_eq_left rfl]
    have hc1 : (Finset.univ.filter fun U : CochainIdx α (s + 2) ↦
        A.val ⊆ U.val ∧ A.val ⊆ U.val).card = (Finset.univ \ A.val).card := by
      refine Finset.card_bij (fun U hU ↦ (Finset.card_eq_one.mp (by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_filter.mp hU).2.1,
            U.property, A.property]; omega)).choose) ?_ ?_ ?_
      · intro U hU
        have h1 : (U.val \ A.val).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_filter.mp hU).2.1,
            U.property, A.property]; omega
        have hs := (Finset.card_eq_one.mp h1).choose_spec
        generalize (Finset.card_eq_one.mp h1).choose = x at hs ⊢
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
        have hmem : x ∈ U.val \ A.val := by rw [hs]; exact Finset.mem_singleton_self x
        exact (Finset.mem_sdiff.mp hmem).2
      · intro U₁ hU₁ U₂ hU₂ heq
        have h1 : (U₁.val \ A.val).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_filter.mp hU₁).2.1,
            U₁.property, A.property]; omega
        have h2 : (U₂.val \ A.val).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_filter.mp hU₂).2.1,
            U₂.property, A.property]; omega
        have hs1 := (Finset.card_eq_one.mp h1).choose_spec
        have hs2 := (Finset.card_eq_one.mp h2).choose_spec
        exact Subtype.ext <| by
          rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hU₁).2.1,
            ← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hU₂).2.1, hs1, hs2, heq]
      · intro x hx
        have hxA : x ∉ A.val := (Finset.mem_sdiff.mp hx).2
        let U : CochainIdx α (s + 2) := ⟨insert x A.val, by
          rw [Finset.card_insert_of_notMem hxA, A.property]⟩
        refine ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_insert _ _,
          Finset.subset_insert _ _⟩, ?_⟩
        have hsd : U.val \ A.val = {x} := by
          ext y; simp only [U, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hy, hne⟩ ↦ hy.resolve_right hne, fun hy ↦ ⟨Or.inl hy, hy ▸ hxA⟩⟩
        have h1 : (U.val \ A.val).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_insert x A.val),
            U.property, A.property]; omega
        have hs := (Finset.card_eq_one.mp h1).choose_spec
        exact Finset.singleton_injective (hs.symm.trans hsd)
    have hc2 : (Finset.univ.filter fun V : CochainIdx α s ↦
        V.val ⊆ A.val ∧ V.val ⊆ A.val).card = A.val.card := by
      refine Finset.card_bij (fun V hV ↦ (Finset.card_eq_one.mp (by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_filter.mp hV).2.1,
            A.property, V.property]; omega : (A.val \ V.val).card = 1)).choose) ?_ ?_ ?_
      · intro V hV
        have h1 : (A.val \ V.val).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_filter.mp hV).2.1,
            A.property, V.property]; omega
        have hs := (Finset.card_eq_one.mp h1).choose_spec
        generalize (Finset.card_eq_one.mp h1).choose = x at hs ⊢
        have hmem : x ∈ A.val \ V.val := by rw [hs]; exact Finset.mem_singleton_self x
        exact (Finset.mem_sdiff.mp hmem).1
      · intro V₁ hV₁ V₂ hV₂ heq
        have h1 : (A.val \ V₁.val).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_filter.mp hV₁).2.1,
            A.property, V₁.property]; omega
        have h2 : (A.val \ V₂.val).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_filter.mp hV₂).2.1,
            A.property, V₂.property]; omega
        have hs1 := (Finset.card_eq_one.mp h1).choose_spec
        have hs2 := (Finset.card_eq_one.mp h2).choose_spec
        apply Subtype.ext; ext x
        have hx := Finset.ext_iff.mp (hs1.trans (heq ▸ hs2.symm)) x
        simp only [Finset.mem_sdiff] at hx
        exact ⟨fun h1 ↦ by
            by_contra h2; exact (hx.mpr ⟨(Finset.mem_filter.mp hV₁).2.1 h1, h2⟩).2 h1,
          fun h2 ↦ by by_contra h1; exact (hx.mp ⟨(Finset.mem_filter.mp hV₂).2.1 h2, h1⟩).2 h2⟩
      · intro x hx
        let V : CochainIdx α s := ⟨A.val.erase x, by
          rw [Finset.card_erase_of_mem hx, A.property]; omega⟩
        refine ⟨V, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.erase_subset _ _,
          Finset.erase_subset _ _⟩, ?_⟩
        have hsd : A.val \ V.val = {x} := by
          ext y; simp only [V, Finset.mem_sdiff, Finset.mem_erase, not_and, Finset.mem_singleton]
          exact ⟨fun ⟨hyA, h⟩ ↦ by by_contra hne; exact h hne hyA,
            fun hy ↦ ⟨hy ▸ hx, fun h _ ↦ h hy⟩⟩
        have h1 : (A.val \ V.val).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.erase_subset x A.val),
            A.property, V.property]; omega
        have hs := (Finset.card_eq_one.mp h1).choose_spec
        exact Finset.singleton_injective (hs.symm.trans hsd)
    rw [hc1, hc2, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, A.property]
    have hle : s + 1 ≤ Fintype.card α := by
      have := Finset.card_le_univ A.val; rwa [A.property] at this
    rw [Nat.cast_sub hle]; ring
  · rw [ite_eq_right hAB]
    have hne_set : A.val ≠ B.val := fun h ↦ hAB (Subtype.ext h)
    by_cases hcard_u : (A.val ∪ B.val).card = s + 2
    · have hc_u : (Finset.univ.filter fun U : CochainIdx α (s + 2) ↦
          A.val ⊆ U.val ∧ B.val ⊆ U.val).card = 1 :=
        Finset.card_eq_one.mpr ⟨⟨A.val ∪ B.val, hcard_u⟩, by
          ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun ⟨hA, hB⟩ ↦ Subtype.ext (Finset.eq_of_subset_of_card_le
              (Finset.union_subset hA hB) (by rw [U.property, hcard_u])).symm,
            fun h ↦ h ▸ ⟨Finset.subset_union_left, Finset.subset_union_right⟩⟩⟩
      have hcard_i : (A.val ∩ B.val).card = s := by
        have := Finset.card_union_add_card_inter A.val B.val
        rw [A.property, B.property, hcard_u] at this; omega
      have hc_i : (Finset.univ.filter fun V : CochainIdx α s ↦
          V.val ⊆ A.val ∧ V.val ⊆ B.val).card = 1 :=
        Finset.card_eq_one.mpr ⟨⟨A.val ∩ B.val, hcard_i⟩, by
          ext V; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun ⟨hA, hB⟩ ↦ Subtype.ext (Finset.eq_of_subset_of_card_le
              (Finset.subset_inter hA hB) (by rw [V.property, hcard_i])),
            fun h ↦ h ▸ ⟨Finset.inter_subset_left, Finset.inter_subset_right⟩⟩⟩
      rw [hc_u, hc_i, sub_self]
    · have hgt : s + 2 < (A.val ∪ B.val).card := by
        have hlt : A.val ⊂ A.val ∪ B.val :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq ↦
            hne_set (Finset.eq_of_subset_of_card_le
              (heq ▸ Finset.subset_union_right) (by rw [A.property, B.property])).symm⟩
        have := Finset.card_lt_card hlt; rw [A.property] at this; omega
      have hlt_i : (A.val ∩ B.val).card < s := by
        have := Finset.card_union_add_card_inter A.val B.val
        rw [A.property, B.property] at this; omega
      have hc_u : (Finset.univ.filter fun U : CochainIdx α (s + 2) ↦
          A.val ⊆ U.val ∧ B.val ⊆ U.val).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro U _ ⟨hA, hB⟩; have := Finset.card_le_card (Finset.union_subset hA hB)
        rw [U.property] at this; omega
      have hc_i : (Finset.univ.filter fun V : CochainIdx α s ↦
          V.val ⊆ A.val ∧ V.val ⊆ B.val).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro V _ ⟨hA, hB⟩; have := Finset.card_le_card (Finset.subset_inter hA hB)
        rw [V.property] at this; omega
      rw [hc_u, hc_i, sub_self]

/-- Iterated lowering operator on the Boolean lattice. -/
private def boolDown {k : Type*} [CommRing k] {α : Type*} [Fintype α] [DecidableEq α]
    (t : ℕ) (v : CochainIdx α t → k) : ∀ r : ℕ, CochainIdx α (t - r) → k
  | 0 => v
  | r + 1 =>
    if h : r < t then
      let u := boolDown t v r
      (boolLower k α (t - (r + 1))).mulVec (fun S ↦ u ⟨S.val, by rw [S.property]; omega⟩)
    else 0

/-- Iterated `sl₂` commutator identity for a vector annihilated by `boolRaise` (`r + 1 ≤ s`). -/
private lemma boolRaise_boolDown_succ {k : Type*} [Field k] {α : Type*} [Fintype α]
    [DecidableEq α] {s : ℕ} (v : CochainIdx α s → k) (hv : (boolRaise k α s).mulVec v = 0)
    (r : ℕ) (hr : r + 1 ≤ s) :
    (boolRaise k α (s - (r + 1))).mulVec
      (fun S ↦ boolDown s v (r + 1) ⟨S.val, by rw [S.property]⟩) =
      (((r + 1 : ℕ) : k) * (2 * (s : k) - (Fintype.card α : k) - (r : k))) •
        (fun T ↦ boolDown s v r ⟨T.val, by rw [T.property]; omega⟩) := by
  let m := Fintype.card α
  induction r with
  | zero =>
    let u : CochainIdx α (s - 1 + 1) → k := fun S ↦ v ⟨S.val, by rw [S.property]; omega⟩
    have hd_eq : boolDown s v 1 = (boolLower k α (s - 1)).mulVec u := by
      simp [boolDown, show 0 < s by omega, u]
    have hmul := congrArg (fun M ↦ M.mulVec u)
      (boolLower_mul_boolRaise_sub (k := k) (α := α) (s - 1))
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    have hu_raise : (boolRaise k α (s - 1 + 1)).mulVec u = 0 := by
      have heq : s - 1 + 1 = s := by omega
      ext T
      have := congrFun hv ⟨T.val, by rw [T.property, heq]⟩
      simp only [Pi.zero_apply] at this
      change ∑ S : CochainIdx α (s - 1 + 1), boolRaise k α (s - 1 + 1) T S * u S = 0
      rw [← this]
      exact Finset.sum_bij (fun S _ ↦ ⟨S.val, by rw [S.property, heq]⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : CochainIdx α s ↦ z.val) h))
        (fun S _ ↦ ⟨⟨S.val, by rw [S.property, heq]⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    ext T
    have ht := congrFun hmul T
    have h1 : (boolRaise k α (s - 1)).mulVec ((boolLower k α (s - 1)).mulVec u) T =
        ((boolRaise k α (s - 1) * boolLower k α (s - 1)).mulVec u) T :=
      congrFun (Matrix.mulVec_mulVec u (boolRaise k α (s - 1)) (boolLower k α (s - 1))) T
    have h2 : ((boolLower k α (s - 1 + 1) * boolRaise k α (s - 1 + 1)).mulVec u) T = 0 := by
      rw [← Matrix.mulVec_mulVec, hu_raise, Matrix.mulVec_zero]; rfl
    rw [hd_eq, h1]
    dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ht ⊢
    rw [h2, zero_sub] at ht
    have hsub_cast : ((s - 1 + 1 : ℕ) : k) = (s : k) := congrArg Nat.cast (by omega)
    rw [hsub_cast] at ht
    simp only [Nat.cast_zero, sub_zero]
    change (boolRaise k α (s - 1) * boolLower k α (s - 1)).mulVec u T = _
    dsimp only [u, boolDown] at ht ⊢
    linear_combination -ht
  | succ r ih =>
    let u : CochainIdx α (s - (r + 1 + 1) + 1) → k :=
      fun S ↦ boolDown s v (r + 1) ⟨S.val, by rw [S.property]; omega⟩
    have hd_eq : boolDown s v (r + 1 + 1) = (boolLower k α (s - (r + 1 + 1))).mulVec u := by
      simp [boolDown, show r + 1 < s by omega, u]
    have hmul := congrArg (fun M ↦ M.mulVec u)
      (boolLower_mul_boolRaise_sub (k := k) (α := α) (s - (r + 1 + 1)))
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    have hprev := ih (by omega)
    have heq_idx : s - (r + 1 + 1) + 1 = s - (r + 1) := by omega
    have hu_raise : (boolRaise k α (s - (r + 1 + 1) + 1)).mulVec u =
        (((r + 1 : ℕ) : k) * (2 * (s : k) - (m : k) - (r : k))) •
          (fun T ↦ boolDown s v r ⟨T.val, by rw [T.property]; omega⟩) := by
      ext T
      have ht := congrFun hprev ⟨T.val, by rw [T.property, heq_idx]⟩
      simp only [Pi.smul_apply, smul_eq_mul] at ht ⊢
      change ∑ S : CochainIdx α (s - (r + 1 + 1) + 1),
          boolRaise k α (s - (r + 1 + 1) + 1) T S * u S = _
      rw [← ht]
      exact Finset.sum_bij (fun S _ ↦ ⟨S.val, by rw [S.property, heq_idx]⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : CochainIdx α (s - (r + 1)) ↦ z.val) h))
        (fun S _ ↦ ⟨⟨S.val, by rw [S.property, heq_idx]⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have hFE : (boolLower k α (s - (r + 1 + 1) + 1)).mulVec
        (fun T ↦ boolDown s v r ⟨T.val, by rw [T.property]; omega⟩) = u := by
      ext S
      change ∑ T : CochainIdx α (s - (r + 1 + 1) + 1 + 1),
          boolLower k α (s - (r + 1 + 1) + 1) S T *
            boolDown s v r ⟨T.val, by rw [T.property]; omega⟩ =
        boolDown s v (r + 1) ⟨S.val, by rw [S.property]; omega⟩
      have hd_r : boolDown s v (r + 1) = (boolLower k α (s - (r + 1))).mulVec
          (fun T ↦ boolDown s v r ⟨T.val, by rw [T.property]; omega⟩) := by
        simp [boolDown, show r < s by omega]
      rw [hd_r]
      exact Finset.sum_bij (fun T _ ↦ ⟨T.val, by rw [T.property]; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : CochainIdx α (s - (r + 1) + 1) ↦ z.val) h))
        (fun T _ ↦ ⟨⟨T.val, by rw [T.property]; omega⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    ext T
    have ht := congrFun hmul T
    have h1 : (boolRaise k α (s - (r + 1 + 1))).mulVec
          ((boolLower k α (s - (r + 1 + 1))).mulVec u) T =
        ((boolRaise k α (s - (r + 1 + 1)) * boolLower k α (s - (r + 1 + 1))).mulVec u) T :=
      congrFun (Matrix.mulVec_mulVec u _ _) T
    have h2 : ((boolLower k α (s - (r + 1 + 1) + 1) *
          boolRaise k α (s - (r + 1 + 1) + 1)).mulVec u) T =
        (((r + 1 : ℕ) : k) * (2 * (s : k) - (m : k) - (r : k))) * u T := by
      rw [← Matrix.mulVec_mulVec, hu_raise, Matrix.mulVec_smul, hFE]; rfl
    rw [hd_eq, h1]
    dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ht ⊢
    rw [h2] at ht
    have hsub_cast : ((s - (r + 1 + 1) + 1 : ℕ) : k) = (s : k) - (r : k) - 1 := by
      rw [show s - (r + 1 + 1) + 1 = s - (r + 1) by omega,
        Nat.cast_sub (by omega : r + 1 ≤ s), Nat.cast_add, Nat.cast_one]; ring
    rw [hsub_cast] at ht
    dsimp only [u] at ht ⊢
    push_cast at ht ⊢
    linear_combination -ht

/-- In characteristic zero, `boolRaise k α s` is injective whenever `2 * s < |α|`. -/
private lemma boolRaise_injective {k : Type*} [Field k] [CharZero k] {α : Type*} [Fintype α]
    [DecidableEq α] {s : ℕ} (hs : 2 * s < Fintype.card α) :
    Function.Injective (boolRaise k α s).mulVecLin := by
  let m := Fintype.card α
  have hm_pos : 0 < m := by dsimp only [m]; omega
  rw [injective_iff_map_eq_zero]; intro v hv
  have hv' : (boolRaise k α s).mulVec v = 0 := hv
  have hzero_desc : ∀ d : ℕ, d ≤ s → boolDown s v (s - d) = 0 := fun d hd ↦ by
    induction d with
    | zero =>
      rw [Nat.sub_zero]
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · have h0 := congrArg (fun u ↦ (boolLower k α 0).mulVec u) hv'
        rw [Matrix.mulVec_mulVec, boolLower_mul_boolRaise_zero, Matrix.smul_mulVec,
          Matrix.one_mulVec, Matrix.mulVec_zero] at h0
        dsimp only [boolDown]
        exact (smul_eq_zero.mp h0).resolve_left
          (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos))
      · obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hs_pos)
        let w : CochainIdx α 0 → k :=
          fun S ↦ boolDown (s' + 1) v (s' + 1) ⟨S.val, by rw [S.property]; omega⟩
        have hrel := boolRaise_boolDown_succ v hv' s' le_rfl
        have hFE0 : (boolLower k α 0).mulVec ((boolRaise k α 0).mulVec w) = (m : k) • w := by
          rw [Matrix.mulVec_mulVec, boolLower_mul_boolRaise_zero, Matrix.smul_mulVec,
            Matrix.one_mulVec]
        have hF_step : (boolLower k α 0).mulVec
            (fun T ↦ boolDown (s' + 1) v s' ⟨T.val, by rw [T.property]; omega⟩) = w := by
          ext S
          have hd : boolDown (s' + 1) v (s' + 1) = (boolLower k α (s' + 1 - (s' + 1))).mulVec
              (fun T ↦ boolDown (s' + 1) v s' ⟨T.val, by rw [T.property]; omega⟩) := by
            simp [boolDown]
          change _ = boolDown (s' + 1) v (s' + 1) ⟨S.val, by rw [S.property]; omega⟩
          rw [hd]
          exact Finset.sum_bij (fun T _ ↦ ⟨T.val, by rw [T.property]; omega⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ by injection h with h'; exact Subtype.ext h')
            (fun T _ ↦ ⟨⟨T.val, by rw [T.property]; omega⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        have hrel' : (boolRaise k α 0).mulVec w =
            (((s' + 1 : ℕ) : k) * (2 * ((s' + 1 : ℕ) : k) - (m : k) - (s' : k))) •
              (fun T ↦ boolDown (s' + 1) v s' ⟨T.val, by rw [T.property]; omega⟩) := by
          ext T
          have ht := congrFun hrel ⟨T.val, by rw [T.property]; omega⟩
          simp only [Pi.smul_apply, smul_eq_mul] at ht ⊢
          rw [← ht]
          exact Finset.sum_bij (fun S _ ↦ ⟨S.val, by rw [S.property]; omega⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ by injection h with h'; exact Subtype.ext h')
            (fun S _ ↦ ⟨⟨S.val, by rw [S.property]; omega⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hrel', Matrix.mulVec_smul, hF_step] at hFE0
        have hcoef_ne : (m : k) -
            (((s' + 1 : ℕ) : k) * (2 * ((s' + 1 : ℕ) : k) - (m : k) - (s' : k))) ≠ 0 := by
          have hpos : (0 : ℤ) < (m : ℤ) -
              (s' + 1 : ℤ) * (2 * (s' + 1 : ℤ) - (m : ℤ) - (s' : ℤ)) := by
            dsimp only [m] at *; nlinarith
          intro hz
          have hcast : Int.cast ((m : ℤ) -
              (s' + 1 : ℤ) * (2 * (s' + 1 : ℤ) - (m : ℤ) - (s' : ℤ))) = (0 : k) := by
            push_cast at hz ⊢; exact hz
          have := Int.cast_eq_zero.mp hcast; omega
        ext T
        have ht := congrFun hFE0 ⟨T.val, by rw [T.property]; omega⟩
        change (((s' + 1 : ℕ) : k) * (2 * ((s' + 1 : ℕ) : k) - (m : k) - (s' : k))) *
            boolDown (s' + 1) v (s' + 1) T =
          (m : k) * boolDown (s' + 1) v (s' + 1) T at ht
        have hz : ((m : k) -
            (((s' + 1 : ℕ) : k) * (2 * ((s' + 1 : ℕ) : k) - (m : k) - (s' : k)))) *
            boolDown (s' + 1) v (s' + 1) T = 0 := by linear_combination -ht
        exact (mul_eq_zero.mp hz).resolve_left hcoef_ne
    | succ d ih =>
      have hprev : boolDown s v (s - d) = 0 := ih (by omega)
      have hrel := boolRaise_boolDown_succ v hv' (s - (d + 1)) (by omega)
      have hsum_eq : s - (d + 1) + 1 = s - d := by omega
      have h0lhs : (boolRaise k α (s - (s - (d + 1) + 1))).mulVec
          (fun S ↦ boolDown s v (s - (d + 1) + 1) ⟨S.val, by rw [S.property]⟩) = 0 := by
        have : (fun S : CochainIdx α (s - (s - (d + 1) + 1)) ↦
            boolDown s v (s - (d + 1) + 1) ⟨S.val, by rw [S.property]⟩) = 0 := by
          ext S
          have h1 := congrFun hprev ⟨S.val, by rw [S.property, hsum_eq]⟩
          simp only [Pi.zero_apply] at h1 ⊢
          have heq_p : ∀ {a b : ℕ} (h : a = b) (x : Finset α) (hx1 : x.card = s - a)
              (hx2 : x.card = s - b),
              boolDown s v a ⟨x, hx1⟩ = boolDown s v b ⟨x, hx2⟩ := by
            intro a b h x hx1 hx2; subst h; rfl
          exact (heq_p hsum_eq S.val _ _).trans h1
        rw [this, Matrix.mulVec_zero]
      rw [h0lhs] at hrel
      set r := s - (d + 1)
      have hcoef_ne : (((r + 1 : ℕ) : k) * (2 * (s : k) - (m : k) - (r : k))) ≠ 0 := by
        have hlt_r : r < s := by dsimp only [r]; omega
        have hneg : ((r + 1 : ℤ) * (2 * (s : ℤ) - (m : ℤ) - (r : ℤ))) < 0 := by
          dsimp only [m] at *; nlinarith
        intro hz
        have hcast : Int.cast ((r + 1 : ℤ) * (2 * (s : ℤ) - (m : ℤ) - (r : ℤ))) = (0 : k) := by
          push_cast at hz ⊢; exact hz
        have := Int.cast_eq_zero.mp hcast; omega
      have h0 := (smul_eq_zero.mp hrel.symm).resolve_left hcoef_ne
      ext T; exact congrFun h0 ⟨T.val, by rw [T.property]; omega⟩
  have h := hzero_desc s le_rfl
  rw [Nat.sub_self] at h
  exact h

/-- Rank of `boolRaise k α s` in characteristic zero: `min (choose |α| s) (choose |α| (s + 1))`. -/
lemma boolRaise_rank {k : Type*} [Field k] [CharZero k] (α : Type*) [Fintype α]
    [DecidableEq α] (s : ℕ) :
    (boolRaise k α s).rank =
      min (Nat.choose (Fintype.card α) s) (Nat.choose (Fintype.card α) (s + 1)) := by
  let m := Fintype.card α
  have hcard : ∀ t : ℕ, Fintype.card (CochainIdx α t) = Nat.choose m t := fun t ↦ by
    rw [Fintype.card_subtype]
    have : Finset.univ.filter (fun A : Finset α ↦ A.card = t) = Finset.univ.powersetCard t := by
      ext A; simp [Finset.mem_powersetCard]
    rw [this, Finset.card_powersetCard, Finset.card_univ]
  by_cases hs : 2 * s < m
  · have hinj := boolRaise_injective (k := k) (α := α) hs
    have hrk : (boolRaise k α s).rank = Nat.choose m s := by
      rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj,
        Module.finrank_pi k, hcard s]
    have hle : Nat.choose m s ≤ Nat.choose m (s + 1) := by
      have : Nat.choose m s * (s + 1) ≤ Nat.choose m s * (m - s) := Nat.mul_le_mul_left _ (by omega)
      nlinarith [Nat.choose_succ_right_eq m s]
    rw [hrk, min_eq_left hle]
  · by_cases hsm : s + 1 ≤ m
    · let t := m - 1 - s
      have hcast_val : ∀ {a b : ℕ} (h : a = b) (x : CochainIdx α a),
          (cast (congrArg (CochainIdx α) h) x).val = x.val := fun h _ ↦ by subst h; rfl
      let eR : CochainIdx α (t + 1) ≃ CochainIdx α s :=
        (complIdx (by omega : t + 1 ≤ m)).trans (Equiv.cast (congrArg (CochainIdx α)
          (show Fintype.card α - (t + 1) = s by
            change m - (m - 1 - s + 1) = s; omega)))
      let eC : CochainIdx α t ≃ CochainIdx α (s + 1) :=
        (complIdx (by omega : t ≤ m)).trans (Equiv.cast (congrArg (CochainIdx α)
          (show Fintype.card α - t = s + 1 by
            change m - (m - 1 - s) = s + 1; omega)))
      have hsub : (Matrix.transpose (boolRaise k α s)).submatrix eR eC = boolRaise k α t := by
        ext A B; simp only [Matrix.submatrix_apply, Matrix.transpose_apply, boolRaise]
        have h1 : Fintype.card α - (t + 1) = s := by
          change m - (m - 1 - s + 1) = s; omega
        have h2 : Fintype.card α - t = s + 1 := by
          change m - (m - 1 - s) = s + 1; omega
        rw [show (eR A).val = A.valᶜ from hcast_val h1 _,
          show (eC B).val = B.valᶜ from hcast_val h2 _]
        simp only [Finset.compl_subset_compl]
      have hinj := boolRaise_injective (k := k) (α := α) (by omega : 2 * t < m)
      have hrk : (boolRaise k α s).rank = Nat.choose m (s + 1) := by
        rw [← Matrix.rank_transpose, ← rank_submatrix_equiv_eq _ eR eC, hsub,
          ← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj,
          Module.finrank_pi k, hcard t, ← Nat.choose_symm (by omega : t ≤ m),
          show m - t = s + 1 by omega]
      have hge : Nat.choose m (s + 1) ≤ Nat.choose m s := by
        have : Nat.choose m s * (m - s) ≤ Nat.choose m s * (s + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        nlinarith [Nat.choose_succ_right_eq m s]
      rw [hrk, min_eq_right hge]
    · have hemp : IsEmpty (CochainIdx α (s + 1)) := ⟨fun T ↦ by
        have := Finset.card_le_univ T.val; rw [T.property] at this; omega⟩
      have hle := Matrix.rank_le_card_height (boolRaise k α s)
      rw [@Fintype.card_eq_zero _ _ hemp] at hle
      rw [Nat.choose_eq_zero_of_lt (by omega : m < s + 1), min_eq_right (Nat.zero_le _)]; omega

/-- Telescoping identity for Boolean-lattice cohomological dimensions. -/
lemma sum_choose_sub_min_eq (m : ℕ) :
    ∑ s ∈ Finset.range (m + 1), (Nat.choose m s - min (Nat.choose m s) (Nat.choose m (s + 1))) =
      Nat.choose m (m / 2) := by
  have hinc : ∀ s < m / 2, Nat.choose m s ≤ Nat.choose m (s + 1) := fun s hs ↦ by
    have : Nat.choose m s * (s + 1) ≤ Nat.choose m s * (m - s) := Nat.mul_le_mul_left _ (by omega)
    nlinarith [Nat.choose_succ_right_eq m s]
  have hdec : ∀ s, m / 2 ≤ s → s ≤ m → Nat.choose m (s + 1) ≤ Nat.choose m s := fun s h1 _ ↦ by
    have : Nat.choose m s * (m - s) ≤ Nat.choose m s * (s + 1) := Nat.mul_le_mul_left _ (by omega)
    nlinarith [Nat.choose_succ_right_eq m s]
  have hsplit : ∑ s ∈ Finset.range (m + 1),
        (Nat.choose m s - min (Nat.choose m s) (Nat.choose m (s + 1))) =
      ∑ s ∈ Finset.Ico (m / 2) (m + 1), (Nat.choose m s - Nat.choose m (s + 1)) := by
    rw [← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive
        (fun s ↦ Nat.choose m s - min (Nat.choose m s) (Nat.choose m (s + 1)))
        (Nat.zero_le (m / 2)) (by omega : m / 2 ≤ m + 1),
      Finset.sum_eq_zero fun s hs ↦ by
        rw [min_eq_left (hinc s (Finset.mem_Ico.mp hs).2), Nat.sub_self],
      zero_add]
    exact Finset.sum_congr rfl fun s hs ↦ by
      have hs' := Finset.mem_Ico.mp hs; rw [min_eq_right (hdec s hs'.1 (by omega))]
  have htel : ∀ a b : ℕ, m / 2 ≤ a → a ≤ b → b ≤ m + 1 →
      (∑ s ∈ Finset.Ico a b, (Nat.choose m s - Nat.choose m (s + 1))) + Nat.choose m b =
        Nat.choose m a := fun a b ha hab hb ↦ by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      rw [Finset.sum_Ico_succ_top hab, add_assoc, Nat.sub_add_cancel (hdec b (by omega) (by omega))]
      exact ih (by omega)
  have h := htel (m / 2) (m + 1) le_rfl (by omega) le_rfl
  rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), add_zero] at h
  exact hsplit.trans h

end BooleanLattice


/-- Rank of a matrix whose nonzero entries lie in the image of injective row/column maps. -/
lemma rank_eq_submatrix_of_zero_outside {k : Type*} [Field k]
    {R C R' C' : Type*} [Finite R] [Finite C] [Finite R'] [Finite C']
    (M : Matrix R C k) (encR : R' → R) (encC : C' → C)
    (heR_inj : Function.Injective encR) (heC_inj : Function.Injective encC)
    (hcol_zero : ∀ S, S ∉ Set.range encC → ∀ T, M T S = 0)
    (hrow_zero : ∀ T, T ∉ Set.range encR → ∀ S, M T S = 0) :
    M.rank = (M.submatrix encR encC).rank := by
  let _ := Fintype.ofFinite R
  let _ := Fintype.ofFinite C
  let _ := Fintype.ofFinite R'
  let _ := Fintype.ofFinite C'
  classical
  let incC : (C' → k) →ₗ[k] (C → k) :=
    { toFun := fun v S ↦ if h : ∃ A, encC A = S then v h.choose else 0
      map_add' := fun _ _ ↦ funext fun S ↦ by by_cases h : ∃ A, encC A = S <;> simp [h]
      map_smul' := fun _ _ ↦ funext fun S ↦ by by_cases h : ∃ A, encC A = S <;> simp [h] }
  let prR : (R → k) →ₗ[k] (R' → k) :=
    { toFun := fun w B ↦ w (encR B), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let incR : (R' → k) →ₗ[k] (R → k) :=
    { toFun := fun w T ↦ if h : ∃ B, encR B = T then w h.choose else 0
      map_add' := fun _ _ ↦ funext fun T ↦ by by_cases h : ∃ B, encR B = T <;> simp [h]
      map_smul' := fun _ _ ↦ funext fun T ↦ by by_cases h : ∃ B, encR B = T <;> simp [h] }
  let prC : (C → k) →ₗ[k] (C' → k) :=
    { toFun := fun v A ↦ v (encC A), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hle1 : (M.submatrix encR encC).rank ≤ M.rank := by
    rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
      show (M.submatrix encR encC).mulVecLin = prR.comp (M.mulVecLin.comp incC) from
        LinearMap.ext fun v ↦ funext fun B ↦ by
          change (∑ A, M (encR B) (encC A) * v A) =
            ∑ S, M (encR B) S * if h : ∃ A, encC A = S then v h.choose else 0
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image encC)) fun S _ hn ↦ by
              rw [hcol_zero S (fun ⟨A, hA⟩ ↦ hn (Finset.mem_image.mpr ⟨A, Finset.mem_univ _, hA⟩)),
                zero_mul],
            Finset.sum_image (fun _ _ _ _ h ↦ heC_inj h)]
          exact Finset.sum_congr rfl fun A _ ↦ by
            have hch : ∃ A', encC A' = encC A := ⟨A, rfl⟩
            rw [dite_eq_left hch, heC_inj hch.choose_spec]]
    exact (by rw [LinearMap.range_comp]; exact Submodule.finrank_map_le prR _ :
      _ ≤ Module.finrank k (LinearMap.range (M.mulVecLin.comp incC))).trans
      (Submodule.finrank_mono (LinearMap.range_comp_le_range incC M.mulVecLin))
  have hle2 : M.rank ≤ (M.submatrix encR encC).rank := by
    rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
      show M.mulVecLin = incR.comp ((M.submatrix encR encC).mulVecLin.comp prC) from
        LinearMap.ext fun v ↦ funext fun T ↦ by
          by_cases hT : ∃ B, encR B = T
          · obtain ⟨B, rfl⟩ := hT
            change (∑ S, M (encR B) S * v S) =
              if h : ∃ B', encR B' = encR B then ∑ A, M (encR h.choose) (encC A) * v (encC A)
              else 0
            have hch : ∃ B', encR B' = encR B := ⟨B, rfl⟩
            rw [dite_eq_left hch, heR_inj hch.choose_spec,
              ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image encC)) fun S _ hn ↦ by
                rw [hcol_zero S (fun ⟨A, hA⟩ ↦
                  hn (Finset.mem_image.mpr ⟨A, Finset.mem_univ _, hA⟩)),
                  zero_mul],
              Finset.sum_image (fun _ _ _ _ h ↦ heC_inj h)]
          · change (∑ S, M T S * v S) = if h : ∃ B', encR B' = T then _ else 0
            rw [dite_eq_right hT]
            exact Finset.sum_eq_zero fun S _ ↦ by rw [hrow_zero T hT S, zero_mul]]
    exact (by rw [LinearMap.range_comp]; exact Submodule.finrank_map_le incR _ :
      _ ≤ Module.finrank k (LinearMap.range ((M.submatrix encR encC).mulVecLin.comp prC))).trans
      (Submodule.finrank_mono (LinearMap.range_comp_le_range prC _))
  exact le_antisymm hle2 hle1


/-- Vandermonde-style binomial identity:
`∑_{2|I|+|J|=q} C(|J|, ⌊|J|/2⌋) = C(n, ⌈q/2⌉) * C(n, ⌊q/2⌋)`. -/
lemma sum_middle_choose_eq_pair (n q : ℕ) :
    ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset,
      ∑ J ∈ (Finset.univ \ I).powerset.filter (fun J ↦ 2 * I.card + J.card = q),
        Nat.choose J.card (J.card / 2) =
    Nat.choose n ((q + 1) / 2) * Nat.choose n (q / 2) := by
  let LHS := Σ p : { p : Finset (Fin n) × Finset (Fin n) //
      Disjoint p.1 p.2 ∧ 2 * p.1.card + p.2.card = q },
    CochainIdx p.val.2 (p.val.2.card / 2)
  have hLHS : Fintype.card LHS =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset,
        ∑ J ∈ (Finset.univ \ I).powerset.filter (fun J ↦ 2 * I.card + J.card = q),
          Nat.choose J.card (J.card / 2) := by
    rw [Fintype.card_sigma]
    have hch : ∀ J : Finset (Fin n),
        Fintype.card (CochainIdx J (J.card / 2)) = Nat.choose J.card (J.card / 2) := fun J ↦ by
      rw [Fintype.card_subtype]
      have : Finset.univ.filter (fun s : Finset J ↦ s.card = J.card / 2) =
          Finset.univ.powersetCard (J.card / 2) := by ext s; simp [Finset.mem_powersetCard]
      rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe]
    simp_rw [hch]
    let S := (Finset.univ : Finset (Fin n)).powerset.sigma fun I ↦
      (Finset.univ \ I).powerset.filter fun J ↦ 2 * I.card + J.card = q
    calc ∑ p : { p : Finset (Fin n) × Finset (Fin n) //
            Disjoint p.1 p.2 ∧ 2 * p.1.card + p.2.card = q },
            Nat.choose p.val.2.card (p.val.2.card / 2)
        = ∑ x ∈ S, Nat.choose x.2.card (x.2.card / 2) :=
          Finset.sum_bij (fun p _ ↦ ⟨p.val.1, p.val.2⟩)
            (fun p _ ↦ Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun j hj ↦
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp p.property.1 hj⟩,
                p.property.2⟩⟩)
            (fun _ _ _ _ h ↦ Subtype.ext (Prod.ext (congrArg Sigma.fst h)
              (eq_of_heq (Sigma.ext_iff.mp h).2)))
            (fun ⟨I, J⟩ hx ↦
              have hm := Finset.mem_sigma.mp hx; have hf := Finset.mem_filter.mp hm.2
              ⟨⟨(I, J), Finset.disjoint_right.mpr fun j hj ↦
                (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hf.1 hj)).2, hf.2⟩,
               Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
      _ = _ := by rw [Finset.sum_sigma]
  have hRHS : Fintype.card (CochainIdx (Fin n) ((q + 1) / 2) × CochainIdx (Fin n) (q / 2)) =
      Nat.choose n ((q + 1) / 2) * Nat.choose n (q / 2) := by
    have hc : ∀ t : ℕ, Fintype.card (CochainIdx (Fin n) t) = Nat.choose n t := fun t ↦ by
      rw [Fintype.card_subtype]
      have : Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = t) =
          Finset.univ.powersetCard t := by ext s; simp [Finset.mem_powersetCard]
      rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [Fintype.card_prod, hc, hc]
  rw [← hLHS, ← hRHS]
  refine Fintype.card_congr
    { toFun := fun ⟨⟨⟨I, J⟩, hdisj, hq⟩, A⟩ ↦
        (⟨I ∪ (J \ A.val.image Subtype.val), by
            have hd : Disjoint I (J \ A.val.image Subtype.val) :=
              hdisj.mono_right Finset.sdiff_subset
            have hsub : A.val.image Subtype.val ⊆ J := fun j hj ↦ by
              obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hj; exact x.property
            rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff,
              Finset.inter_eq_left.mpr hsub,
              Finset.card_image_of_injective _ Subtype.val_injective, A.property]
            change I.card + (J.card - J.card / 2) = (q + 1) / 2
            have hq' : 2 * I.card + J.card = q := hq; omega⟩,
         ⟨I ∪ A.val.image Subtype.val, by
            have hd : Disjoint I (A.val.image Subtype.val) := hdisj.mono_right fun j hj ↦ by
              obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hj; exact x.property
            rw [Finset.card_union_of_disjoint hd,
              Finset.card_image_of_injective _ Subtype.val_injective, A.property]
            change I.card + J.card / 2 = q / 2
            have hq' : 2 * I.card + J.card = q := hq; omega⟩)
      invFun := fun ⟨U, V⟩ ↦
        let I := U.val ∩ V.val
        let J := (U.val \ V.val) ∪ (V.val \ U.val)
        have hdisj : Disjoint I J := Finset.disjoint_left.mpr fun j hI hJ ↦ by
          simp only [I, J, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hI hJ; tauto
        have hcards : 2 * I.card + J.card = q ∧ (V.val \ U.val).card = J.card / 2 := by
          have hd : Disjoint (U.val \ V.val) (V.val \ U.val) :=
            Finset.disjoint_left.mpr fun j h1 h2 ↦
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
          rw [Finset.card_union_of_disjoint hd]
          have h1 := Finset.card_sdiff_add_card_inter U.val V.val
          have h2 := Finset.card_sdiff_add_card_inter V.val U.val
          rw [U.property] at h1; rw [V.property] at h2
          have hic : (V.val ∩ U.val).card = (U.val ∩ V.val).card :=
            congrArg Finset.card (Finset.inter_comm V.val U.val)
          dsimp only [I] at *; omega
        ⟨⟨(I, J), hdisj, hcards.1⟩,
         ⟨(V.val \ U.val).subtype (· ∈ J), by
           rw [Finset.card_subtype]
           have : ((V.val \ U.val).filter fun j ↦ j ∈ J) = V.val \ U.val := by
             ext j; simp only [Finset.mem_filter, J, Finset.mem_union, and_iff_left_iff_imp]
             exact Or.inr
           rw [this]; exact hcards.2⟩⟩
      left_inv := fun ⟨⟨⟨I, J⟩, hdisj, _⟩, A⟩ ↦ by
        have hI : (I ∪ (J \ A.val.image Subtype.val)) ∩ (I ∪ A.val.image Subtype.val) = I := by
          ext j; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
        have hJ : ((I ∪ (J \ A.val.image Subtype.val)) \ (I ∪ A.val.image Subtype.val)) ∪
            ((I ∪ A.val.image Subtype.val) \ (I ∪ (J \ A.val.image Subtype.val))) = J := by
          ext j; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image]
          constructor
          · rintro (⟨h1 | ⟨hJ, _⟩, _⟩ | ⟨h1 | ⟨x, _, rfl⟩, _⟩) <;> try tauto
            exact x.property
          · intro hJ; have hnI : j ∉ I := Finset.disjoint_right.mp hdisj hJ
            by_cases hA : j ∈ A.val.image Subtype.val
            · rw [Finset.mem_image] at hA
              exact Or.inr ⟨Or.inr hA, by simp [hnI, hA]⟩
            · rw [Finset.mem_image] at hA
              exact Or.inl ⟨Or.inr ⟨hJ, hA⟩, by simp [hnI, hA]⟩
        apply Sigma.ext (Subtype.ext (Prod.ext hI hJ))
        have hfinset_heq : ∀ {J₁ J₂ : Finset (Fin n)} (h : J₁ = J₂)
            (X : Finset J₁) (Y : Finset J₂),
            (∀ j (h1 : j ∈ J₁) (h2 : j ∈ J₂), ⟨j, h1⟩ ∈ X ↔ ⟨j, h2⟩ ∈ Y) → HEq X Y :=
          fun h X Y hiff ↦ by subst h; exact heq_of_eq (Finset.ext fun ⟨j, hj⟩ ↦ hiff j hj hj)
        have hsub_heq : ∀ {J₁ J₂ : Finset (Fin n)} (h : J₁ = J₂)
            (X : CochainIdx J₁ (J₁.card / 2)) (Y : CochainIdx J₂ (J₂.card / 2)),
            (∀ j (h1 : j ∈ J₁) (h2 : j ∈ J₂), ⟨j, h1⟩ ∈ X.val ↔ ⟨j, h2⟩ ∈ Y.val) → HEq X Y :=
          fun h X Y hiff ↦ by subst h; exact heq_of_eq (Subtype.ext (Finset.ext fun ⟨j, hj⟩ ↦
            hiff j hj hj))
        refine hsub_heq hJ _ _ fun j _ hj ↦ ?_
        simp only [Finset.mem_subtype, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image,
          not_or, not_and, not_not]
        have hnI : j ∉ I := Finset.disjoint_right.mp hdisj hj
        exact ⟨by rintro ⟨hi | ⟨x, hx, heq⟩, _⟩
                  · exact absurd hi hnI
                  · have hx' : x = ⟨j, hj⟩ := Subtype.ext heq
                    exact hx' ▸ hx,
          fun hxA ↦ ⟨Or.inr ⟨⟨j, hj⟩, hxA, rfl⟩, hnI, fun _ ↦ ⟨⟨j, hj⟩, hxA, rfl⟩⟩⟩
      right_inv := fun ⟨U, V⟩ ↦ by
        have himg : ∀ (x : Fin n),
            x ∈ ((V.val \ U.val).subtype (· ∈ (U.val \ V.val) ∪ (V.val \ U.val))).image Subtype.val
              ↔ x ∈ V.val \ U.val := fun x ↦ by
          simp only [Finset.mem_image, Finset.mem_subtype]
          exact ⟨by rintro ⟨⟨y, _⟩, hy, rfl⟩; exact hy,
            fun hx ↦ ⟨⟨x, Finset.mem_union_right _ hx⟩, hx, rfl⟩⟩
        apply Prod.ext <;> apply Subtype.ext <;> ext j <;>
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, himg] <;> tauto }

end DaniMainkar.Literature
