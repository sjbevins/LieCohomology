/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Literature.Common

/-!
# Weight-3 and weight-4 differential rank helpers for degree 2

Computes the ranks of the weight-3 and weight-4 blocks of `ceDiffMatrix (dmStructConst k G) 2`
and provides ordered-edge construction helpers for `LieCohomology.DaniMainkar.Literature.LowDegree`.
-/

@[expose] public section

universe u

namespace DaniMainkar.Literature

open LieCohomology.Compute

/-- Construct an `OrderedEdge G` from an adjacent pair in either order. -/
def mkOrderedEdge {V : Type u} [LinearOrder V] {G : SimpleGraph V}
    (u v : V) (h : G.Adj u v) : OrderedEdge G :=
  if hlt : u < v then ⟨(u, v), hlt, h⟩
  else ⟨(v, u), lt_of_le_of_ne (not_lt.mp hlt)
    (fun heq ↦ G.loopless.irrefl u (by
      have hvu : v = u := heq
      exact hvu ▸ h)), h.symm⟩

/-- The unordered endpoint pair of `mkOrderedEdge u v h` is `{u, v}`. -/
lemma mkOrderedEdge_pair {V : Type u} [LinearOrder V] {G : SimpleGraph V}
    (u v : V) (h : G.Adj u v) :
    ({(mkOrderedEdge u v h).val.1, (mkOrderedEdge u v h).val.2} : Finset V) = {u, v} := by
  dsimp only [mkOrderedEdge]; split_ifs <;> simp [Finset.pair_comm]

/-- Two ordered edges with the same unordered endpoint pair are equal. -/
lemma orderedEdge_eq_of_pair {V : Type u} [LinearOrder V] {G : SimpleGraph V}
    {e₁ e₂ : OrderedEdge G}
    (hp : ({e₁.val.1, e₁.val.2} : Finset V) = {e₂.val.1, e₂.val.2}) : e₁ = e₂ := by
  have h1 : e₁.val.1 = e₂.val.1 ∨ e₁.val.1 = e₂.val.2 := by
    simpa using (Finset.ext_iff.mp hp e₁.val.1).mp (by simp)
  have h2 : e₁.val.2 = e₂.val.1 ∨ e₁.val.2 = e₂.val.2 := by
    simpa using (Finset.ext_iff.mp hp e₁.val.2).mp (by simp)
  rcases h1 with ha | ha <;> rcases h2 with hb | hb
  · exact absurd (ha.trans hb.symm) (ne_of_lt e₁.property.1)
  · exact Subtype.ext (Prod.ext ha hb)
  · exact absurd (lt_trans (ha ▸ hb ▸ e₁.property.1) e₂.property.1) (lt_irrefl _)
  · exact absurd (ha.trans hb.symm) (ne_of_lt e₁.property.1)


/-- Helper: every weight-4 2-cochain subset consists of two distinct edges. -/
private lemma wt4_pair_eq_edges {V : Type u} [LinearOrder V] {G : SimpleGraph V}
    (S : CochainIdx (V ⊕ₗ OrderedEdge G) 2) (hwt : subsetWeightLex G S.val = 4) :
    ∃ e₁ e₂ : OrderedEdge G, e₁ ≠ e₂ ∧
      S.val = {toLex (Sum.inr e₁), toLex (Sum.inr e₂)} := by
  classical
  obtain ⟨x₁, x₂, hx12, hEq⟩ := Finset.card_eq_two.mp S.property
  have hsum : genWeight G (ofLex x₁) + genWeight G (ofLex x₂) = 4 := by
    unfold subsetWeightLex at hwt; rwa [hEq, Finset.sum_pair hx12] at hwt
  cases h1 : ofLex x₁ with
  | inl _ => cases h2 : ofLex x₂ <;> simp [h1, h2, genWeight] at hsum
  | inr e₁ =>
    cases h2 : ofLex x₂ with
    | inl _ => simp [h1, h2, genWeight] at hsum
    | inr e₂ =>
      refine ⟨e₁, e₂, fun he ↦ hx12 (by rw [← toLex_ofLex x₁, ← toLex_ofLex x₂, h1, h2, he]), ?_⟩
      rw [hEq, ← toLex_ofLex x₁, ← toLex_ofLex x₂, h1, h2]

/-- Weight-4 block of `ceDiffMatrix (dmStructConst k G) 2` has full column rank `choose |E| 2`. -/
lemma rank_dmDiffMatrix_two_wt4 (k : Type u) [Field k] {V : Type u} [Fintype V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((ceDiffMatrix (dmStructConst k G) 2).submatrix
      (Subtype.val : { T : CochainIdx (V ⊕ₗ OrderedEdge G) 3 //
        subsetWeightLex G T.val = 4 } → _)
      (Subtype.val : { S : CochainIdx (V ⊕ₗ OrderedEdge G) 2 //
        subsetWeightLex G S.val = 4 } → _)).rank =
      Nat.choose (Fintype.card (OrderedEdge G)) 2 := by
  classical
  let M4 := (ceDiffMatrix (dmStructConst k G) 2).submatrix
    (Subtype.val : { T : CochainIdx (V ⊕ₗ OrderedEdge G) 3 // subsetWeightLex G T.val = 4 } → _)
    (Subtype.val : { S : CochainIdx (V ⊕ₗ OrderedEdge G) 2 // subsetWeightLex G S.val = 4 } → _)
  have hinj : Function.Injective M4.mulVecLin := by
    rw [injective_iff_map_eq_zero]; intro v hv; funext ⟨S₀, hwtS₀⟩
    obtain ⟨e₁, e₂, he12, hS₀_eq⟩ := wt4_pair_eq_edges S₀ hwtS₀
    let a₁ : V ⊕ₗ OrderedEdge G := toLex (Sum.inl e₁.val.1)
    let b₁ : V ⊕ₗ OrderedEdge G := toLex (Sum.inl e₁.val.2)
    let x₁ : V ⊕ₗ OrderedEdge G := toLex (Sum.inr e₁)
    let x₂ : V ⊕ₗ OrderedEdge G := toLex (Sum.inr e₂)
    have hab : a₁ ≠ b₁ := fun h ↦ ne_of_lt e₁.property.1 (Sum.inl.inj (congrArg ofLex h))
    have hax : a₁ ≠ x₂ := fun h ↦ by cases congrArg ofLex h
    have hbx : b₁ ≠ x₂ := fun h ↦ by cases congrArg ofLex h
    have hx12 : x₁ ≠ x₂ := fun h ↦ he12 (Sum.inr.inj (congrArg ofLex h))
    have hTcard : ({a₁, b₁, x₂} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hax]),
        Finset.card_insert_of_notMem (by simp [hbx]), Finset.card_singleton]
    have hTwt : subsetWeightLex G {a₁, b₁, x₂} = 4 := by
      unfold subsetWeightLex
      rw [Finset.sum_insert (by simp [hab, hax]), Finset.sum_insert (by simp [hbx]),
        Finset.sum_singleton]; simp [a₁, b₁, x₂, genWeight]
    let T₀ : { T : CochainIdx (V ⊕ₗ OrderedEdge G) 3 // subsetWeightLex G T.val = 4 } :=
      ⟨⟨{a₁, b₁, x₂}, hTcard⟩, hTwt⟩
    have hzero : ∑ S, M4 T₀ S * v S = 0 := congrFun hv T₀
    have hiff : ∀ S, M4 T₀ S ≠ 0 ↔ S.val.val = {x₁, x₂} := fun S ↦ by
      change ceDiffMatrix (dmStructConst k G) 2 T₀.val S.val ≠ 0 ↔ _
      rw [dmDiffMatrix_ne_zero_iff]
      constructor
      · rintro ⟨e, h1, h2, he, hrest⟩
        have he_eq : e = e₁ := by
          have ha : e.val.1 = e₁.val.1 ∨ e.val.1 = e₁.val.2 := by
            simpa [T₀, a₁, b₁, x₂] using h1
          have hb : e.val.2 = e₁.val.1 ∨ e.val.2 = e₁.val.2 := by
            simpa [T₀, a₁, b₁, x₂] using h2
          rcases ha with ha | ha <;> rcases hb with hb | hb
          · exact absurd (ha.trans hb.symm) (ne_of_lt e.property.1)
          · exact Subtype.ext (Prod.ext ha hb)
          · exact absurd (lt_trans (ha ▸ hb ▸ e.property.1) e₁.property.1) (lt_irrefl _)
          · exact absurd (ha.trans hb.symm) (ne_of_lt e.property.1)
        subst he_eq
        have hx2S : x₂ ∈ S.val.val :=
          ((hrest x₂).mp ⟨by simp [T₀], hax.symm, hbx.symm⟩).1
        exact (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset he (Finset.singleton_subset_iff.mpr hx2S))
          (by rw [S.val.property, Finset.card_pair hx12])).symm
      · intro hSeq
        refine ⟨e₁, by simp [T₀, a₁], by simp [T₀, b₁], by rw [hSeq]; simp [x₁], fun x ↦ ?_⟩
        simp only [T₀, hSeq, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hna, hnb⟩
          · exact (hna rfl).elim
          · exact (hnb rfl).elim
          · exact ⟨Or.inr rfl, hx12.symm⟩
        · rintro ⟨rfl | rfl, hn1⟩
          · exact (hn1 rfl).elim
          · exact ⟨Or.inr (Or.inr rfl), hax.symm, hbx.symm⟩
    rw [Finset.sum_eq_single ⟨S₀, hwtS₀⟩
      (fun S _ hne ↦ by
        rw [not_not.mp fun hn ↦
            hne (Subtype.ext (Subtype.ext (((hiff S).mp hn).trans hS₀_eq.symm))),
          zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h)] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left ((hiff ⟨S₀, hwtS₀⟩).mpr hS₀_eq)
  rw [← Matrix.finrank_range_mulVecLin M4, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_pi k]
  have hcard : Fintype.card { S : CochainIdx (V ⊕ₗ OrderedEdge G) 2 //
      subsetWeightLex G S.val = 4 } =
      Fintype.card (Finset.univ.powersetCard 2 : Finset (Finset (OrderedEdge G))) :=
    Fintype.card_congr
      { toFun := fun ⟨S, hwt⟩ ↦
          ⟨S.val.biUnion fun x ↦ match ofLex x with | Sum.inl _ => ∅ | Sum.inr f => {f}, by
            obtain ⟨e₁, e₂, he12, hEq⟩ := wt4_pair_eq_edges S hwt
            exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
              rw [hEq]; simp [Finset.card_pair he12]⟩⟩
        invFun := fun ⟨E, hE⟩ ↦
          ⟨⟨E.image (fun e : OrderedEdge G ↦ (toLex (Sum.inr e) : V ⊕ₗ OrderedEdge G)), by
            rw [Finset.card_image_of_injective
                (f := fun e : OrderedEdge G ↦ (toLex (Sum.inr e) : V ⊕ₗ OrderedEdge G))
                E (fun _ _ h ↦ Sum.inr.inj (congrArg ofLex h)),
              (Finset.mem_powersetCard.mp hE).2]⟩, by
            unfold subsetWeightLex
            change ∑ x ∈ E.image (fun e : OrderedEdge G ↦
              (toLex (Sum.inr e) : V ⊕ₗ OrderedEdge G)), genWeight G (ofLex x) = 4
            rw [Finset.sum_image (f := fun x : V ⊕ₗ OrderedEdge G ↦ genWeight G (ofLex x))
                (g := fun e : OrderedEdge G ↦ (toLex (Sum.inr e) : V ⊕ₗ OrderedEdge G))
                (fun _ _ _ _ h ↦ Sum.inr.inj (congrArg ofLex h))]
            simp [genWeight, (Finset.mem_powersetCard.mp hE).2]⟩
        left_inv := fun ⟨S, hwt⟩ ↦ by
          obtain ⟨e₁, e₂, _, hEq⟩ := wt4_pair_eq_edges S hwt
          apply Subtype.ext; apply Subtype.ext; dsimp only; rw [hEq]; simp
        right_inv := fun ⟨E, _⟩ ↦ by
          apply Subtype.ext; ext e
          simp only [Finset.mem_biUnion, Finset.mem_image, exists_exists_and_eq_and]
          constructor
          · rintro ⟨f, hf, hmem⟩; exact (Finset.mem_singleton.mp hmem) ▸ hf
          · intro he; exact ⟨e, he, Finset.mem_singleton_self e⟩ }
  rw [hcard, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

/-- Helper: every weight-3 2-subset consists of 1 vertex and 1 edge. -/
private lemma wt3_pair_eq_vert_edge {V : Type u} [LinearOrder V] {G : SimpleGraph V}
    (S : CochainIdx (V ⊕ₗ OrderedEdge G) 2) (hwt : subsetWeightLex G S.val = 3) :
    ∃ (v : V) (e : OrderedEdge G), S.val = {toLex (Sum.inl v), toLex (Sum.inr e)} := by
  classical
  obtain ⟨x, y, hxy, hEq⟩ := Finset.card_eq_two.mp S.property
  have hsum : genWeight G (ofLex x) + genWeight G (ofLex y) = 3 := by
    unfold subsetWeightLex at hwt; rwa [hEq, Finset.sum_pair hxy] at hwt
  cases hx : ofLex x with
  | inl v =>
    cases hy : ofLex y with
    | inl _ => simp [hx, hy, genWeight] at hsum
    | inr e => exact ⟨v, e, by rw [hEq, ← toLex_ofLex x, ← toLex_ofLex y, hx, hy]⟩
  | inr e =>
    cases hy : ofLex y with
    | inr _ => simp [hx, hy, genWeight] at hsum
    | inl v =>
      exact ⟨v, e, by rw [hEq, Finset.pair_comm, ← toLex_ofLex x, ← toLex_ofLex y, hx, hy]⟩

/-- Entry characterization for a weight-3 column `{inl v, inr e}` of `d_2`. -/
private lemma dmDiffMatrix_two_wt3_col {k : Type u} [Field k] {V : Type u} [LinearOrder V]
    (G : SimpleGraph V) (v : V) (e : OrderedEdge G)
    (S : CochainIdx (V ⊕ₗ OrderedEdge G) 2)
    (hS : S.val = {toLex (Sum.inl v), toLex (Sum.inr e)})
    (T : CochainIdx (V ⊕ₗ OrderedEdge G) 3) :
    ceDiffMatrix (dmStructConst k G) 2 T S ≠ 0 ↔
      v ≠ e.val.1 ∧ v ≠ e.val.2 ∧
        T.val = ({v, e.val.1, e.val.2} : Finset V).image (fun w ↦ toLex (Sum.inl w)) := by
  classical
  rw [dmDiffMatrix_ne_zero_iff]
  constructor
  · rintro ⟨e', h1, h2, he', hrest⟩
    have hee' : e' = e := by
      have hm : toLex (Sum.inr e' : V ⊕ OrderedEdge G) ∈
          ({toLex (Sum.inl v), toLex (Sum.inr e)} : Finset (V ⊕ₗ OrderedEdge G)) := hS ▸ he'
      simpa using hm
    rcases hee' with rfl
    have hv_in : toLex (Sum.inl v : V ⊕ OrderedEdge G) ∈ T.val ∧
        toLex (Sum.inl v) ≠ toLex (Sum.inl e'.val.1) ∧
        toLex (Sum.inl v) ≠ toLex (Sum.inl e'.val.2) :=
      (hrest (toLex (Sum.inl v))).mpr ⟨by rw [hS]; simp, fun h ↦ by cases congrArg ofLex h⟩
    have hv1 : v ≠ e'.val.1 := fun h ↦ hv_in.2.1 (by rw [h])
    have hv2 : v ≠ e'.val.2 := fun h ↦ hv_in.2.2 (by rw [h])
    refine ⟨hv1, hv2, (Finset.eq_of_subset_of_card_le ?_ (by
      rw [T.property,
        Finset.card_image_of_injective
          (f := fun w : V ↦ (toLex (Sum.inl w) : V ⊕ₗ OrderedEdge G))
          _ (fun _ _ h ↦ Sum.inl.inj (congrArg ofLex h)),
        Finset.card_insert_of_notMem (by simp [hv1, hv2]),
        Finset.card_pair (ne_of_lt e'.property.1)])).symm⟩
    intro x hx; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hx
    obtain ⟨w, rfl | rfl | rfl, rfl⟩ := hx
    · exact hv_in.1
    · exact h1
    · exact h2
  · rintro ⟨hv1, hv2, hTeq⟩
    refine ⟨e, by rw [hTeq]; simp, by rw [hTeq]; simp, by rw [hS]; simp, fun x ↦ ?_⟩
    simp only [hTeq, hS, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨w, rfl | rfl | rfl, rfl⟩, h1, h2⟩
      · exact ⟨Or.inl rfl, fun h ↦ by cases congrArg ofLex h⟩
      · exact (h1 rfl).elim
      · exact (h2 rfl).elim
    · rintro ⟨rfl | rfl, hne⟩
      · exact ⟨⟨v, Or.inl rfl, rfl⟩,
          fun h ↦ hv1 (Sum.inl.inj (congrArg ofLex h)),
          fun h ↦ hv2 (Sum.inl.inj (congrArg ofLex h))⟩
      · exact (hne rfl).elim

/-- Number of ordered edges of `G` with both endpoints in `T`. -/
def edgesInTriple {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) : ℕ :=
  (Finset.univ.filter fun e : OrderedEdge G ↦ e.val.1 ∈ T ∧ e.val.2 ∈ T).card

/-- Weight-3 block of `ceDiffMatrix (dmStructConst k G) 2` has rank equal to the number of
3-vertex subsets containing at least one edge. -/
lemma rank_dmDiffMatrix_two_wt3 (k : Type u) [Field k] {V : Type u} [Fintype V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((ceDiffMatrix (dmStructConst k G) 2).submatrix
      (Subtype.val : { T : CochainIdx (V ⊕ₗ OrderedEdge G) 3 //
        subsetWeightLex G T.val = 3 } → _)
      (Subtype.val : { S : CochainIdx (V ⊕ₗ OrderedEdge G) 2 //
        subsetWeightLex G S.val = 3 } → _)).rank =
      ((Finset.univ.powersetCard 3 : Finset (Finset V)).filter
        fun T ↦ ∃ e : OrderedEdge G, e.val.1 ∈ T ∧ e.val.2 ∈ T).card := by
  classical
  let R3 := { T : CochainIdx (V ⊕ₗ OrderedEdge G) 3 // subsetWeightLex G T.val = 3 }
  let C3 := { S : CochainIdx (V ⊕ₗ OrderedEdge G) 2 // subsetWeightLex G S.val = 3 }
  let M3 : Matrix R3 C3 k := (ceDiffMatrix (dmStructConst k G) 2).submatrix Subtype.val Subtype.val
  let ETri := (Finset.univ.powersetCard 3 : Finset (Finset V)).filter
    fun T ↦ ∃ e : OrderedEdge G, e.val.1 ∈ T ∧ e.val.2 ∈ T
  let rowOf (T : Finset V) (hT : T ∈ ETri) : R3 :=
    ⟨⟨T.image (fun v : V ↦ (toLex (Sum.inl v) : V ⊕ₗ OrderedEdge G)), by
      rw [Finset.card_image_of_injective
          (f := fun v : V ↦ (toLex (Sum.inl v) : V ⊕ₗ OrderedEdge G))
          T (fun _ _ h ↦ Sum.inl.inj (congrArg ofLex h)),
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2]⟩, by
      unfold subsetWeightLex
      change ∑ x ∈ T.image (fun v : V ↦ (toLex (Sum.inl v) : V ⊕ₗ OrderedEdge G)),
        genWeight G (ofLex x) = 3
      rw [Finset.sum_image (f := fun x : V ⊕ₗ OrderedEdge G ↦ genWeight G (ofLex x))
          (g := fun v : V ↦ (toLex (Sum.inl v) : V ⊕ₗ OrderedEdge G))
          (fun _ _ _ _ h ↦ Sum.inl.inj (congrArg ofLex h))]
      simp [genWeight, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2]⟩
  rw [← Matrix.finrank_range_mulVecLin]
  let spanSet := Set.range fun T : ETri ↦
    (Pi.single (rowOf T.val T.property) (1 : k) : R3 → k)
  have hrange : LinearMap.range M3.mulVecLin = Submodule.span k spanSet := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      have hv_eq : M3.mulVecLin v = ∑ S : C3, v S • M3.mulVec (Pi.single S 1) := by
        funext T
        change (∑ S : C3, M3 T S * v S) = _
        rw [Finset.sum_apply]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        change M3 T S * v S = v S * (∑ S' : C3, M3 T S' * (Pi.single S (1 : k) : C3 → k) S')
        rw [Finset.sum_eq_single S (fun S' _ hne ↦ by simp [hne])
          (fun h ↦ absurd (Finset.mem_univ S) h), Pi.single_eq_same, mul_one, mul_comm]
      rw [hv_eq]; refine Submodule.sum_mem _ fun S _ ↦ Submodule.smul_mem _ _ ?_
      obtain ⟨u, e, hSeq⟩ := wt3_pair_eq_vert_edge S.val S.property
      by_cases hu : u ≠ e.val.1 ∧ u ≠ e.val.2
      · have hTcard : ({u, e.val.1, e.val.2} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hu.1, hu.2]),
            Finset.card_pair (ne_of_lt e.property.1)]
        have hT : ({u, e.val.1, e.val.2} : Finset V) ∈ ETri :=
          Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩,
            e, by simp, by simp⟩
        have heq_vec : M3.mulVec (Pi.single S 1) =
            M3 (rowOf _ hT) S • Pi.single (rowOf _ hT) (1 : k) := funext fun T ↦ by
          simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
          by_cases hTT : T = rowOf _ hT
          · subst hTT; simp
          · have hz : M3 T S = 0 := by
              by_contra hne
              exact hTT (Subtype.ext (Subtype.ext
                ((dmDiffMatrix_two_wt3_col G u e S.val hSeq T.val).mp hne).2.2))
            rw [hz, ite_eq_right hTT]
        rw [heq_vec]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨{u, e.val.1, e.val.2}, hT⟩, rfl⟩)
      · have hz : M3.mulVec (Pi.single S 1) = 0 := funext fun T ↦ by
          simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
          by_contra hne
          have hp := (dmDiffMatrix_two_wt3_col G u e S.val hSeq T.val).mp hne
          exact hu ⟨hp.1, hp.2.1⟩
        rw [hz]; exact Submodule.zero_mem _
    · rw [Submodule.span_le]; rintro _ ⟨⟨T, hT⟩, rfl⟩
      obtain ⟨e, he1, he2⟩ := (Finset.mem_filter.mp hT).2
      have hr : ((T.erase e.val.1).erase e.val.2).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne_of_gt e.property.1, he2⟩),
          Finset.card_erase_of_mem he1, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2]
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hr
      have hv_mem : v ∈ (T.erase e.val.1).erase e.val.2 := by rw [hv]; simp
      have hv2 : v ≠ e.val.2 := (Finset.mem_erase.mp hv_mem).1
      have hv1 : v ≠ e.val.1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv_mem)).1
      have hTeq : T = {v, e.val.1, e.val.2} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
        · intro hx
          by_cases h1 : x = e.val.1; · exact Or.inr (Or.inl h1)
          · by_cases h2 : x = e.val.2; · exact Or.inr (Or.inr h2)
            · exact Or.inl (Finset.mem_singleton.mp (hv ▸ Finset.mem_erase.mpr
                ⟨h2, Finset.mem_erase.mpr ⟨h1, hx⟩⟩))
        · rintro (rfl | rfl | rfl)
          · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv_mem)
          · exact he1
          · exact he2
      let S : C3 := ⟨⟨{toLex (Sum.inl v), toLex (Sum.inr e)},
        Finset.card_pair fun h ↦ by cases congrArg ofLex h⟩, by
        unfold subsetWeightLex
        rw [Finset.sum_pair (fun h ↦ by cases congrArg ofLex h)]; simp [genWeight]⟩
      have hdiag : M3 (rowOf T hT) S ≠ 0 :=
        (dmDiffMatrix_two_wt3_col G v e S.val rfl (rowOf T hT).val).mpr
          ⟨hv1, hv2, by simp [rowOf, hTeq]⟩
      refine ⟨Pi.single S (M3 (rowOf T hT) S)⁻¹, funext fun T' ↦ ?_⟩
      change (∑ S', M3 T' S' * (Pi.single S (M3 (rowOf T hT) S)⁻¹ : C3 → k) S') =
        (Pi.single (rowOf T hT) (1 : k) : R3 → k) T'
      rw [Finset.sum_eq_single S (fun _ _ hne ↦ by simp [hne])
        (fun h ↦ absurd (Finset.mem_univ S) h), Pi.single_eq_same]
      by_cases hTT : T' = rowOf T hT
      · subst hTT; simp [mul_inv_cancel₀ hdiag]
      · have hz : M3 T' S = 0 := by
          by_contra hne
          exact hTT (Subtype.ext (Subtype.ext (by
            have := ((dmDiffMatrix_two_wt3_col G v e S.val rfl T'.val).mp hne).2.2
            simp [rowOf, hTeq, this])))
        rw [hz, zero_mul, Pi.single_apply, ite_eq_right hTT]
  rw [hrange, finrank_span_eq_card]
  · rw [Fintype.card_coe]
  · have hrow_inj : Function.Injective fun T : ETri ↦ rowOf T.val T.property := fun T₁ T₂ h ↦ by
      apply Subtype.ext; ext v
      simpa [rowOf] using Finset.ext_iff.mp (congrArg (fun x : R3 ↦ x.val.val) h)
        (toLex (Sum.inl v))
    rw [Fintype.linearIndependent_iff]; intro c hc T
    have := congrFun hc (rowOf T.val T.property)
    rw [Finset.sum_apply, Finset.sum_eq_single T
      (fun T' _ hne ↦ by
        simp [show rowOf T.val T.property ≠ rowOf T'.val T'.property from hrow_inj.ne hne.symm])
      (fun h ↦ absurd (Finset.mem_univ T) h)] at this
    simpa using this


end DaniMainkar.Literature
