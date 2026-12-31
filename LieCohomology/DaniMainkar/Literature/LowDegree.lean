/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Literature.LowDegreeWt
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Low-degree Betti numbers and abelian Dani–Mainkar Lie algebras

Proves:

* `DaniMainkar.bettiNumber_zero`: `b_0(G) = 1`.
* `DaniMainkar.bettiNumber_one`: `b_1(G) = |V(G)|`.
* `DaniMainkar.bettiNumber_bot`: `b_p(n K₁) = choose n p`.
* `DaniMainkar.bettiNumber_two`: `2 b_2(G) + 2 t_3(G) = |V| (|V| - 1) + ∑ v, (deg v)^2`.
-/

@[expose] public section

universe u

namespace DaniMainkar

open LieCohomology.Compute DaniMainkar.Literature

section LowDegreeAndAbelian

/-- The 2-element basis index `{inl e.1, inl e.2}` associated to an ordered edge `e`. -/
private def edgePairIdx {V : Type u} [LinearOrder V] (G : SimpleGraph V) (e : OrderedEdge G) :
    CochainIdx (V ⊕ₗ OrderedEdge G) 2 :=
  ⟨{toLex (Sum.inl e.val.1), toLex (Sum.inl e.val.2)},
    Finset.card_pair fun h ↦ ne_of_lt e.property.1 (by simpa using congrArg ofLex h)⟩

private lemma edgePairIdx_injective {V : Type u} [LinearOrder V] (G : SimpleGraph V) :
    Function.Injective (edgePairIdx G) := by
  intro e₁ e₂ h
  refine orderedEdge_eq_of_pair (Finset.ext fun v ↦ ?_)
  simpa [edgePairIdx] using Finset.ext_iff.mp (congrArg Subtype.val h) (toLex (Sum.inl v))

/-- Rank of the degree-1 Chevalley–Eilenberg differential: `rank d_1 = |E(G)|`. -/
private lemma rank_dmDiffMatrix_one (k : Type u) [Field k] {V : Type u} [Fintype V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (ceDiffMatrix (dmStructConst k G) 1).rank = Fintype.card (OrderedEdge G) := by
  classical
  let row := edgePairIdx G
  let col (e : OrderedEdge G) : CochainIdx (V ⊕ₗ OrderedEdge G) 1 :=
    ⟨{toLex (Sum.inr e)}, Finset.card_singleton _⟩
  have hcol_inj : Function.Injective col := fun _ _ h ↦
    Sum.inr.inj (congrArg ofLex (Finset.singleton_injective (congrArg Subtype.val h)))
  have hrow_inj := edgePairIdx_injective G
  have hiff : ∀ T S, ceDiffMatrix (dmStructConst k G) 1 T S ≠ 0 ↔
      ∃ e : OrderedEdge G, T = row e ∧ S = col e := fun T S ↦ by
    rw [dmDiffMatrix_ne_zero_iff]
    constructor
    · rintro ⟨e, h1, h2, he, _⟩
      refine ⟨e, Subtype.ext (Finset.eq_of_subset_of_card_le ?_
          (by rw [T.property, (row e).property])).symm,
        Subtype.ext (Finset.eq_of_subset_of_card_le ?_ (by rw [S.property, (col e).property])).symm⟩
      · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact h1
        · exact (Finset.mem_singleton.mp hx) ▸ h2
      · exact Finset.singleton_subset_iff.mpr he
    · rintro ⟨e, rfl, rfl⟩
      refine ⟨e, by simp [row, edgePairIdx], by simp [row, edgePairIdx], by simp [col], fun x ↦ ?_⟩
      simp only [row, edgePairIdx, col, Finset.mem_insert, Finset.mem_singleton]
      tauto
  let M := ceDiffMatrix (dmStructConst k G) 1
  rw [← Matrix.finrank_range_mulVecLin]
  have hrange : LinearMap.range M.mulVecLin =
      Submodule.span k (Set.range fun e : OrderedEdge G ↦ Pi.single (row e) (1 : k)) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      have heq : M.mulVecLin v =
          ∑ e : OrderedEdge G, (M (row e) (col e) * v (col e)) • Pi.single (row e) (1 : k) := by
        funext r; change (∑ c, M r c * v c) = _; rw [Finset.sum_apply]
        by_cases hr : ∃ e, r = row e
        · obtain ⟨e, rfl⟩ := hr
          rw [Finset.sum_eq_single e
            (fun e' _ hne ↦ by
              simp [show row e ≠ row e' from hrow_inj.ne hne.symm])
            (fun h ↦ absurd (Finset.mem_univ e) h)]
          simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
          exact Finset.sum_eq_single (col e) (fun c _ hc ↦ by
            by_cases hm : M (row e) c = 0; · rw [hm, zero_mul]
            · obtain ⟨e', he1, he2⟩ := (hiff _ _).mp hm
              exact absurd (he2.trans (congrArg col (hrow_inj he1).symm)) hc)
            (fun h ↦ absurd (Finset.mem_univ _) h)
        · push Not at hr
          refine (Finset.sum_eq_zero fun c _ ↦ ?_).trans (Finset.sum_eq_zero fun e _ ↦ ?_).symm
          · by_cases hm : M r c = 0; · rw [hm, zero_mul]
            · obtain ⟨e, he, _⟩ := (hiff _ _).mp hm; exact absurd he (hr e)
          · simp [hr e]
      rw [heq]
      exact Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨e, rfl⟩
      have hdiag : M (row e) (col e) ≠ 0 := (hiff _ _).mpr ⟨e, rfl, rfl⟩
      refine ⟨Pi.single (col e) (M (row e) (col e))⁻¹, funext fun r ↦ ?_⟩
      change (∑ c, M r c *
          (Pi.single (col e) (M (row e) (col e))⁻¹ : CochainIdx (V ⊕ₗ OrderedEdge G) 1 → k) c) =
        (Pi.single (row e) (1 : k) : CochainIdx (V ⊕ₗ OrderedEdge G) 2 → k) r
      rw [Finset.sum_eq_single (col e) (fun c _ hc ↦ by simp [hc])
        (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same]
      by_cases hr : r = row e
      · subst hr; simp [mul_inv_cancel₀ hdiag]
      · have hm : M r (col e) = 0 := by
          by_contra hne; obtain ⟨e', he1, he2⟩ := (hiff _ _).mp hne
          exact hr (he1.trans (congrArg row (hcol_inj he2.symm)))
        simp [hm, hr]
  rw [hrange, finrank_span_eq_card]
  rw [Fintype.linearIndependent_iff]; intro c hc e
  have := congrFun hc (row e)
  rw [Finset.sum_apply, Finset.sum_eq_single e
    (fun e' _ hne ↦ by
      simp [show row e ≠ row e' from hrow_inj.ne hne.symm])
    (fun h ↦ absurd (Finset.mem_univ e) h)] at this
  simpa using this

/-- The degree-0 Chevalley–Eilenberg differential vanishes on every graph. -/
private lemma dmDiffMatrix_zero_eq_zero (k : Type u) [Field k] {V : Type u} [Finite V]
    [LinearOrder V] (G : SimpleGraph V) :
    ceDiffMatrix (dmStructConst k G) 0 = 0 := by
  let _ := Fintype.ofFinite V
  classical
  ext T S; by_contra hne
  obtain ⟨e, h1, h2, _, _⟩ := (dmDiffMatrix_ne_zero_iff G 0 T S).mp hne
  have hge := Finset.card_le_card (Finset.insert_subset h1 (Finset.singleton_subset_iff.mpr h2))
  rw [Finset.card_pair (show (toLex (Sum.inl e.val.1) : V ⊕ₗ OrderedEdge G) ≠
    toLex (Sum.inl e.val.2) from
    fun heq ↦ ne_of_lt e.property.1 (Sum.inl.inj (congrArg ofLex heq))), T.property] at hge
  omega

/-- Degree-0 Betti number: `b_0(G) = 1` (Nomizu 1954; Aldi–Bevins 2024, Prop. 20). -/
theorem bettiNumber_zero (k : Type u) [Field k] {V : Type u} [Finite V] [LinearOrder V]
    (G : SimpleGraph V) : bettiNumber k G 0 = 1 := by
  let _ := Fintype.ofFinite V
  classical
  have h := finrank_cohomology_eq ((basis k G).reindex toLex)
    (dmStructConst k G) (dmStructConst_spec k G) 0
  change Module.finrank k _ = 1
  rw [h]; dsimp only
  rw [dmDiffMatrix_zero_eq_zero k G, Matrix.rank_zero, Nat.choose_zero_right]

/-- Degree-1 Betti number: `b_1(G) = |V(G)|` (Pouseele–Tirao 2009; ABGGLP 2025, Thm. 26). -/
theorem bettiNumber_one (k : Type u) [Field k] {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) : bettiNumber k G 1 = Fintype.card V := by
  classical
  have h := finrank_cohomology_eq ((basis k G).reindex toLex)
    (dmStructConst k G) (dmStructConst_spec k G) 1
  have hcard : Fintype.card (V ⊕ₗ OrderedEdge G) =
      Fintype.card V + Fintype.card (OrderedEdge G) :=
    (Fintype.card_congr toLex.symm).trans Fintype.card_sum
  change Module.finrank k _ = Fintype.card V
  rw [h]; dsimp only
  rw [dmDiffMatrix_zero_eq_zero k G, Matrix.rank_zero, Nat.sub_zero, Nat.choose_one_right, hcard,
    rank_dmDiffMatrix_one k G]
  omega

/-- Totally disconnected graphs yield abelian Lie algebras: `b_p(n K₁) = choose n p`. -/
theorem bettiNumber_bot (k : Type u) [Field k] {V : Type u} [Fintype V] [LinearOrder V]
    (p : ℕ) :
    bettiNumber k (⊥ : SimpleGraph V) p = Nat.choose (Fintype.card V) p := by
  classical
  let b := (basis k (⊥ : SimpleGraph V)).reindex toLex
  have h := finrank_cohomology_eq b (dmStructConst k (⊥ : SimpleGraph V))
    (dmStructConst_spec k (⊥ : SimpleGraph V)) p
  have hemp : IsEmpty (OrderedEdge (⊥ : SimpleGraph V)) := ⟨fun e ↦ e.property.2⟩
  have hcard : Fintype.card (V ⊕ₗ OrderedEdge (⊥ : SimpleGraph V)) = Fintype.card V := by
    rw [Fintype.card_congr toLex.symm, Fintype.card_sum,
      @Fintype.card_eq_zero _ _ hemp, add_zero]
  have hd_zero : ∀ q : ℕ, ceDiffMatrix (dmStructConst k (⊥ : SimpleGraph V)) q = 0 := fun q ↦ by
    ext T S; by_contra hne
    obtain ⟨e, _⟩ := (dmDiffMatrix_ne_zero_iff (⊥ : SimpleGraph V) q T S).mp hne
    exact hemp.elim e
  change Module.finrank k _ = _
  rw [h, hcard, hd_zero p, Matrix.rank_zero, Nat.sub_zero]
  cases p with
  | zero => exact Nat.sub_zero _
  | succ q => dsimp only; rw [hd_zero q, Matrix.rank_zero, Nat.sub_zero]

/-- Helper: `edgesInTriple G T ≤ 3` for every 3-vertex set `T`. -/
private lemma edgesInTriple_le_three {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {T : Finset V} (hT : T.card = 3) :
    edgesInTriple G T ≤ 3 := by
  have hinj : (Finset.univ.filter fun e : OrderedEdge G ↦ e.val.1 ∈ T ∧ e.val.2 ∈ T).card ≤
      (T.powersetCard 2).card :=
    Finset.card_le_card_of_injOn (fun e ↦ ({e.val.1, e.val.2} : Finset V))
      (fun e he ↦ Finset.mem_powersetCard.mpr
        ⟨by intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
            · exact (Finset.mem_filter.mp he).2.1
            · rw [Finset.mem_singleton.mp hx]; exact (Finset.mem_filter.mp he).2.2,
         Finset.card_pair (ne_of_lt e.property.1)⟩)
      (fun _ _ _ _ h ↦ orderedEdge_eq_of_pair h)
  rw [Finset.card_powersetCard, hT] at hinj; simpa [edgesInTriple] using hinj

/-- Helper: sum of `edgesInTriple` over 3-vertex sets equals `|E| * (|V| - 2)`. -/
private lemma sum_edgesInTriple {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ T ∈ (Finset.univ.powersetCard 3 : Finset (Finset V)), edgesInTriple G T =
      Fintype.card (OrderedEdge G) * (Fintype.card V - 2) := by
  have hswap : ∑ T ∈ (Finset.univ.powersetCard 3 : Finset (Finset V)), edgesInTriple G T =
      ∑ e : OrderedEdge G,
        ((Finset.univ.powersetCard 3 : Finset (Finset V)).filter
          fun T ↦ e.val.1 ∈ T ∧ e.val.2 ∈ T).card := by
    simp_rw [edgesInTriple, Finset.card_filter]; exact Finset.sum_comm
  rw [hswap]
  have hper : ∀ e : OrderedEdge G,
      ((Finset.univ.powersetCard 3 : Finset (Finset V)).filter
        fun T ↦ e.val.1 ∈ T ∧ e.val.2 ∈ T).card = Fintype.card V - 2 := fun e ↦ by
    have hs : ((Finset.univ : Finset V) \ {e.val.1, e.val.2}).card = Fintype.card V - 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Finset.card_pair (ne_of_lt e.property.1)]
    rw [← hs]; symm
    refine Finset.card_bij (fun w _ ↦ ({w, e.val.1, e.val.2} : Finset V)) ?_ ?_ ?_
    · intro w hw
      have hn : w ≠ e.val.1 ∧ w ≠ e.val.2 := by simpa using (Finset.mem_sdiff.mp hw).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        by simp, by simp⟩
      rw [Finset.card_insert_of_notMem (by simp [hn.1, hn.2]),
        Finset.card_pair (ne_of_lt e.property.1)]
    · intro w₁ hw₁ _ _ heq
      have hn₁ : w₁ ≠ e.val.1 ∧ w₁ ≠ e.val.2 := by simpa using (Finset.mem_sdiff.mp hw₁).2
      exact (by simpa using (Finset.ext_iff.mp heq w₁).mp (by simp) :
        w₁ = _ ∨ w₁ = e.val.1 ∨ w₁ = e.val.2).resolve_right (by push Not; exact hn₁)
    · intro T hT
      have hm := Finset.mem_filter.mp hT
      have hr : ((T.erase e.val.1).erase e.val.2).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne_of_gt e.property.1, hm.2.2⟩),
          Finset.card_erase_of_mem hm.2.1, (Finset.mem_powersetCard.mp hm.1).2]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hr
      have hwm : w ∈ (T.erase e.val.1).erase e.val.2 := by rw [hw]; simp
      have hw2 : w ≠ e.val.2 := (Finset.mem_erase.mp hwm).1
      have hw1 : w ≠ e.val.1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hwm)).1
      refine ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hw1, hw2]⟩, ?_⟩
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
      · rintro (rfl | rfl | rfl)
        · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hwm)
        · exact hm.2.1
        · exact hm.2.2
      · intro hx
        by_cases h1 : x = e.val.1; · exact Or.inr (Or.inl h1)
        · by_cases h2 : x = e.val.2; · exact Or.inr (Or.inr h2)
          · exact Or.inl (Finset.mem_singleton.mp (hw ▸ Finset.mem_erase.mpr
              ⟨h2, Finset.mem_erase.mpr ⟨h1, hx⟩⟩))
  simp [hper]

/-- Helper: two distinct edges in a 3-vertex set span the set and share a unique vertex. -/
private lemma two_edges_in_triple {V : Type u} [LinearOrder V] {G : SimpleGraph V}
    {T : Finset V} {e₁ e₂ : OrderedEdge G} (hne : e₁ ≠ e₂)
    (hT : T.card = 3) (he1 : e₁.val.1 ∈ T ∧ e₁.val.2 ∈ T) (he2 : e₂.val.1 ∈ T ∧ e₂.val.2 ∈ T) :
    ({e₁.val.1, e₁.val.2} ∪ {e₂.val.1, e₂.val.2} : Finset V) = T ∧
    ∃! v : V, (v = e₁.val.1 ∨ v = e₁.val.2) ∧ (v = e₂.val.1 ∨ v = e₂.val.2) := by
  have hsub : ({e₁.val.1, e₁.val.2} ∪ {e₂.val.1, e₂.val.2} : Finset V) ⊆ T := by
    intro w hw; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with (rfl | rfl) | (rfl | rfl) <;> tauto
  have hge : 3 ≤ ({e₁.val.1, e₁.val.2} ∪ {e₂.val.1, e₂.val.2} : Finset V).card := by
    by_contra hlt
    have hcard_le : ({e₁.val.1, e₁.val.2} ∪ {e₂.val.1, e₂.val.2} : Finset V).card ≤ 2 := by omega
    have heq1 := Finset.eq_of_subset_of_card_le Finset.subset_union_left
      (by rw [Finset.card_pair (ne_of_lt e₁.property.1)]; exact hcard_le)
    have heq2 := Finset.eq_of_subset_of_card_le Finset.subset_union_right
      (by rw [Finset.card_pair (ne_of_lt e₂.property.1)]; exact hcard_le)
    exact hne (orderedEdge_eq_of_pair (heq1.trans heq2.symm))
  have hcard_u : ({e₁.val.1, e₁.val.2} ∪ {e₂.val.1, e₂.val.2} : Finset V).card = 3 :=
    le_antisymm ((Finset.card_le_card hsub).trans hT.le) hge
  refine ⟨Finset.eq_of_subset_of_card_le hsub (by omega), ?_⟩
  have hinter : (({e₁.val.1, e₁.val.2} : Finset V) ∩ {e₂.val.1, e₂.val.2}).card = 1 := by
    have := Finset.card_union_add_card_inter ({e₁.val.1, e₁.val.2} : Finset V) {e₂.val.1, e₂.val.2}
    rw [hcard_u, Finset.card_pair (ne_of_lt e₁.property.1),
      Finset.card_pair (ne_of_lt e₂.property.1)] at this; omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hinter
  have hv_in : v ∈ ({e₁.val.1, e₁.val.2} : Finset V) ∩ {e₂.val.1, e₂.val.2} := by
    rw [hv]; exact Finset.mem_singleton_self v
  refine ⟨v, by simpa using hv_in, fun w hw ↦ ?_⟩
  have hm : w ∈ ({e₁.val.1, e₁.val.2} : Finset V) ∩ {e₂.val.1, e₂.val.2} := by simpa using hw
  rwa [hv, Finset.mem_singleton] at hm

/-- Helper: sum of ordered edge pairs in 3-vertex sets equals `∑ v, deg v * (deg v - 1)`. -/
private lemma sum_edgesInTriple_pairs {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ T ∈ (Finset.univ.powersetCard 3 : Finset (Finset V)),
        edgesInTriple G T * (edgesInTriple G T - 1) =
      ∑ v : V, G.degree v * (G.degree v - 1) := by
  classical
  let P3 : Finset (Finset V) := Finset.univ.powersetCard 3
  let LHS := P3.sigma fun T ↦
    (Finset.univ.filter fun e : OrderedEdge G ↦ e.val.1 ∈ T ∧ e.val.2 ∈ T).offDiag
  let RHS := Finset.univ.sigma fun v : V ↦ (G.neighborFinset v).offDiag
  have hL : LHS.card = ∑ T ∈ P3, edgesInTriple G T * (edgesInTriple G T - 1) := by
    rw [Finset.card_sigma]; refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Finset.offDiag_card, edgesInTriple, Nat.mul_sub_left_distrib, mul_one]
  have hR : RHS.card = ∑ v : V, G.degree v * (G.degree v - 1) := by
    rw [Finset.card_sigma]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.offDiag_card, G.card_neighborFinset_eq_degree, Nat.mul_sub_left_distrib, mul_one]
  rw [← hL, ← hR]
  have hpair_other : ∀ (e : OrderedEdge G) (v : V), (v = e.val.1 ∨ v = e.val.2) →
      ({v, if e.val.1 = v then e.val.2 else e.val.1} : Finset V) = {e.val.1, e.val.2} :=
    fun e v hv ↦ by
      split_ifs with h
      · rw [h]
      · rw [hv.resolve_left (Ne.symm h), Finset.pair_comm]
  refine Finset.card_bij
    (fun x hx ↦
      have hmem := Finset.mem_sigma.mp hx; have ho := Finset.mem_offDiag.mp hmem.2
      let v := (two_edges_in_triple ho.2.2 (Finset.mem_powersetCard.mp hmem.1).2
        (Finset.mem_filter.mp ho.1).2 (Finset.mem_filter.mp ho.2.1).2).2.choose
      ⟨v, (if x.2.1.val.1 = v then x.2.1.val.2 else x.2.1.val.1,
           if x.2.2.val.1 = v then x.2.2.val.2 else x.2.2.val.1)⟩)
    ?_ ?_ ?_
  · intro x hx; dsimp only
    have hmem := Finset.mem_sigma.mp hx; have ho := Finset.mem_offDiag.mp hmem.2
    have hsp := (two_edges_in_triple ho.2.2 (Finset.mem_powersetCard.mp hmem.1).2
      (Finset.mem_filter.mp ho.1).2 (Finset.mem_filter.mp ho.2.1).2).2.choose_spec.1
    set v := (two_edges_in_triple ho.2.2 (Finset.mem_powersetCard.mp hmem.1).2
      (Finset.mem_filter.mp ho.1).2 (Finset.mem_filter.mp ho.2.1).2).2.choose
    refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_offDiag.mpr ⟨?_, ?_, ?_⟩⟩
    · rw [SimpleGraph.mem_neighborFinset]
      by_cases h1 : x.2.1.val.1 = v
      · rw [ite_eq_left h1, ← h1]; exact x.2.1.property.2
      · rw [ite_eq_right h1, hsp.1.resolve_left (Ne.symm h1)]; exact x.2.1.property.2.symm
    · rw [SimpleGraph.mem_neighborFinset]
      by_cases h2 : x.2.2.val.1 = v
      · rw [ite_eq_left h2, ← h2]; exact x.2.2.property.2
      · rw [ite_eq_right h2, hsp.2.resolve_left (Ne.symm h2)]; exact x.2.2.property.2.symm
    · intro heq; dsimp only at heq; exact ho.2.2 (orderedEdge_eq_of_pair (by
        rw [← hpair_other x.2.1 v hsp.1, ← hpair_other x.2.2 v hsp.2, heq]))
  · intro x hx y hy hxy
    have hx' := Finset.mem_sigma.mp hx; have hy' := Finset.mem_sigma.mp hy
    have hox := Finset.mem_offDiag.mp hx'.2; have hoy := Finset.mem_offDiag.mp hy'.2
    have htx := two_edges_in_triple hox.2.2 (Finset.mem_powersetCard.mp hx'.1).2
      (Finset.mem_filter.mp hox.1).2 (Finset.mem_filter.mp hox.2.1).2
    have hty := two_edges_in_triple hoy.2.2 (Finset.mem_powersetCard.mp hy'.1).2
      (Finset.mem_filter.mp hoy.1).2 (Finset.mem_filter.mp hoy.2.1).2
    have hv_eq := congrArg Sigma.fst hxy
    have hu1_eq := congrArg (fun p ↦ p.snd.1) hxy
    have hu2_eq := congrArg (fun p ↦ p.snd.2) hxy
    dsimp only at hv_eq hu1_eq hu2_eq
    have he1_eq : x.2.1 = y.2.1 := orderedEdge_eq_of_pair (by
      rw [← hpair_other x.2.1 _ htx.2.choose_spec.1.1,
        ← hpair_other y.2.1 _ hty.2.choose_spec.1.1]
      exact congrArg₂ (fun a b ↦ ({a, b} : Finset V)) hv_eq hu1_eq)
    have he2_eq : x.2.2 = y.2.2 := orderedEdge_eq_of_pair (by
      rw [← hpair_other x.2.2 _ htx.2.choose_spec.1.2,
        ← hpair_other y.2.2 _ hty.2.choose_spec.1.2]
      exact congrArg₂ (fun a b ↦ ({a, b} : Finset V)) hv_eq hu2_eq)
    exact Sigma.ext (by rw [← htx.1, ← hty.1, he1_eq, he2_eq])
      (heq_of_eq (Prod.ext he1_eq he2_eq))
  · rintro ⟨v, ⟨u₁, u₂⟩⟩ hmem
    have ho := Finset.mem_offDiag.mp (Finset.mem_sigma.mp hmem).2
    have h1 : G.Adj v u₁ := (SimpleGraph.mem_neighborFinset G v u₁).mp ho.1
    have h2 : G.Adj v u₂ := (SimpleGraph.mem_neighborFinset G v u₂).mp ho.2.1
    have hv1 : v ≠ u₁ := fun h ↦ G.loopless.irrefl v (h ▸ h1)
    have hv2 : v ≠ u₂ := fun h ↦ G.loopless.irrefl v (h ▸ h2)
    let e₁ := mkOrderedEdge v u₁ h1; let e₂ := mkOrderedEdge v u₂ h2
    have he12 : e₁ ≠ e₂ := fun heq ↦ ho.2.2 (by
      have hp : ({v, u₁} : Finset V) = {v, u₂} := by
        rw [← mkOrderedEdge_pair v u₁ h1, ← mkOrderedEdge_pair v u₂ h2]
        exact congrArg (fun e : OrderedEdge G ↦ ({e.val.1, e.val.2} : Finset V)) heq
      have := (Finset.ext_iff.mp hp u₁).mp (by simp); simpa [hv1.symm] using this)
    let T : Finset V := {v, u₁, u₂}
    have hTcard : T.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hv1, hv2]), Finset.card_pair ho.2.2]
    have he1_in : e₁.val.1 ∈ T ∧ e₁.val.2 ∈ T := by
      dsimp [e₁, mkOrderedEdge]; split_ifs <;> simp [T]
    have he2_in : e₂.val.1 ∈ T ∧ e₂.val.2 ∈ T := by
      dsimp [e₂, mkOrderedEdge]; split_ifs <;> simp [T]
    refine ⟨⟨T, (e₁, e₂)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, hTcard⟩, Finset.mem_offDiag.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1_in⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2_in⟩, he12⟩⟩, ?_⟩
    have huniq := (two_edges_in_triple he12 hTcard he1_in he2_in).2
    have hv_is : huniq.choose = v := (huniq.choose_spec.2 v ⟨by
      have : v ∈ ({e₁.val.1, e₁.val.2} : Finset V) := by rw [mkOrderedEdge_pair]; simp
      simpa using this, by
      have : v ∈ ({e₂.val.1, e₂.val.2} : Finset V) := by rw [mkOrderedEdge_pair]; simp
      simpa using this⟩).symm
    have hother : ∀ (u : V) (h : G.Adj v u),
        (if (mkOrderedEdge v u h).val.1 = v then (mkOrderedEdge v u h).val.2
         else (mkOrderedEdge v u h).val.1) = u := fun u h ↦ by
      dsimp only [mkOrderedEdge]; split_ifs with hlt heq1 heq2
      · rfl
      · exact (heq1 rfl).elim
      · exact (G.loopless.irrefl v (by have hvu : u = v := heq2; exact hvu ▸ h)).elim
      · rfl
    refine Sigma.ext hv_is (heq_of_eq (Prod.ext ?_ ?_))
    · dsimp only; rw [hv_is]; exact hother u₁ h1
    · dsimp only; rw [hv_is]; exact hother u₂ h2

/-- Helper: 3-vertex sets with 3 edges are precisely triangles (`cliqueFinset 3`). -/
private lemma sum_triangles_eq_cliqueFinset {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ T ∈ (Finset.univ.powersetCard 3 : Finset (Finset V)),
        if edgesInTriple G T = 3 then 1 else 0) = (G.cliqueFinset 3).card := by
  classical
  rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext T
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    SimpleGraph.mem_cliqueFinset_iff]
  constructor
  · rintro ⟨hcard, h3⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
    rw [SimpleGraph.is3Clique_triple_iff]
    have himg : (Finset.univ.filter fun e : OrderedEdge G ↦
        e.val.1 ∈ ({a, b, c} : Finset V) ∧ e.val.2 ∈ ({a, b, c} : Finset V)).image
        (fun e ↦ ({e.val.1, e.val.2} : Finset V)) = ({a, b, c} : Finset V).powersetCard 2 := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro s hs; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
        exact Finset.mem_powersetCard.mpr
          ⟨by intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
              · exact (Finset.mem_filter.mp he).2.1
              · rw [Finset.mem_singleton.mp hx]; exact (Finset.mem_filter.mp he).2.2,
           Finset.card_pair (ne_of_lt e.property.1)⟩
      · rw [Finset.card_image_of_injOn (fun _ _ _ _ h ↦ orderedEdge_eq_of_pair h)]
        have h3' : edgesInTriple G {a, b, c} = 3 := h3
        change (({a, b, c} : Finset V).powersetCard 2).card ≤ edgesInTriple G {a, b, c}
        rw [h3', Finset.card_powersetCard, hcard]; decide
    have hadj : ∀ x y : V, x ∈ ({a, b, c} : Finset V) → y ∈ ({a, b, c} : Finset V) →
        x ≠ y → G.Adj x y := fun x y hx hy hxy ↦ by
      have hm : ({x, y} : Finset V) ∈ ({a, b, c} : Finset V).powersetCard 2 :=
        Finset.mem_powersetCard.mpr
          ⟨by intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
              · exact hx
              · rw [Finset.mem_singleton.mp hz]; exact hy, Finset.card_pair hxy⟩
      rw [← himg] at hm; obtain ⟨e, _, heq⟩ := Finset.mem_image.mp hm
      have h1 : x = e.val.1 ∨ x = e.val.2 := by simpa using (Finset.ext_iff.mp heq x).mpr (by simp)
      have h2 : y = e.val.1 ∨ y = e.val.2 := by simpa using (Finset.ext_iff.mp heq y).mpr (by simp)
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact (hxy rfl).elim
      · exact e.property.2
      · exact e.property.2.symm
      · exact (hxy rfl).elim
    exact ⟨hadj a b (by simp) (by simp) hab, hadj a c (by simp) (by simp) hac,
      hadj b c (by simp) (by simp) hbc⟩
  · intro hcl
    have hcard : T.card = 3 := hcl.card_eq
    refine ⟨hcard, le_antisymm (edgesInTriple_le_three G hcard) ?_⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
    rw [SimpleGraph.is3Clique_triple_iff] at hcl
    let e1 := mkOrderedEdge a b hcl.1
    let e2 := mkOrderedEdge a c hcl.2.1
    let e3 := mkOrderedEdge b c hcl.2.2
    have h12 : e1 ≠ e2 := fun h ↦ by
      have hp : ({a, b} : Finset V) = {a, c} := by
        rw [← mkOrderedEdge_pair a b hcl.1, ← mkOrderedEdge_pair a c hcl.2.1]
        exact congrArg (fun e : OrderedEdge G ↦ ({e.val.1, e.val.2} : Finset V)) h
      have := (Finset.ext_iff.mp hp b).mp (by simp)
      exact hbc (by simpa [hab.symm] using this)
    have h13 : e1 ≠ e3 := fun h ↦ by
      have hp : ({a, b} : Finset V) = {b, c} := by
        rw [← mkOrderedEdge_pair a b hcl.1, ← mkOrderedEdge_pair b c hcl.2.2]
        exact congrArg (fun e : OrderedEdge G ↦ ({e.val.1, e.val.2} : Finset V)) h
      have := (Finset.ext_iff.mp hp a).mp (by simp); simp [hab, hac] at this
    have h23 : e2 ≠ e3 := fun h ↦ by
      have hp : ({a, c} : Finset V) = {b, c} := by
        rw [← mkOrderedEdge_pair a c hcl.2.1, ← mkOrderedEdge_pair b c hcl.2.2]
        exact congrArg (fun e : OrderedEdge G ↦ ({e.val.1, e.val.2} : Finset V)) h
      have := (Finset.ext_iff.mp hp a).mp (by simp); simp [hab, hac] at this
    have hsub : ({e1, e2, e3} : Finset (OrderedEdge G)) ⊆
        Finset.univ.filter fun e ↦
          e.val.1 ∈ ({a, b, c} : Finset V) ∧ e.val.2 ∈ ({a, b, c} : Finset V) := by
      intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases he with rfl | rfl | rfl
      · dsimp [e1, mkOrderedEdge]; split_ifs <;> simp
      · dsimp [e2, mkOrderedEdge]; split_ifs <;> simp
      · dsimp [e3, mkOrderedEdge]; split_ifs <;> simp
    calc 3 = ({e1, e2, e3} : Finset (OrderedEdge G)).card := by
          rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
      _ ≤ _ := Finset.card_le_card hsub

/-- Rank of `ceDiffMatrix (dmStructConst k G) 2` via weight-block decomposition. -/
private lemma rank_dmDiffMatrix_two (k : Type u) [Field k] {V : Type u} [Fintype V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (ceDiffMatrix (dmStructConst k G) 2).rank =
      ((Finset.univ.powersetCard 3 : Finset (Finset V)).filter
        fun T ↦ ∃ e : OrderedEdge G, e.val.1 ∈ T ∧ e.val.2 ∈ T).card +
      Nat.choose (Fintype.card (OrderedEdge G)) 2 := by
  classical
  have hwt_le : ∀ {p : ℕ} (S : CochainIdx (V ⊕ₗ OrderedEdge G) p),
      subsetWeightLex G S.val ≤ 2 * p := fun S ↦
    calc ∑ x ∈ S.val, genWeight G (ofLex x)
        ≤ ∑ _ ∈ S.val, 2 := Finset.sum_le_sum fun x _ ↦ by
          cases ofLex x <;> dsimp [genWeight] <;> omega
      _ = 2 * _ := by rw [Finset.sum_const, S.property, smul_eq_mul, mul_comm]
  have hwt_ge : ∀ {p : ℕ} (S : CochainIdx (V ⊕ₗ OrderedEdge G) p),
      p ≤ subsetWeightLex G S.val := fun S ↦
    calc _ = ∑ _ ∈ S.val, 1 := by simp [S.property]
      _ ≤ ∑ x ∈ S.val, genWeight G (ofLex x) := Finset.sum_le_sum fun x _ ↦ by
          cases ofLex x <;> dsimp [genWeight] <;> omega
  let wtBlk (A : Finset (V ⊕ₗ OrderedEdge G)) : ULift.{u} (Fin 5) :=
    ⟨if h5 : subsetWeightLex G A < 5 then ⟨subsetWeightLex G A, h5⟩ else 0⟩
  rw [rank_eq_sum_blocks (ceDiffMatrix (dmStructConst k G) 2)
    (fun T ↦ wtBlk T.val) (fun S ↦ wtBlk S.val) fun T S hne ↦ by
      by_contra hval; apply hne
      have heq := dmDiffMatrix_wt_eq G 2 T S hval; simp only [wtBlk, heq]]
  have hsum_u : ∑ i : ULift.{u} (Fin 5),
      ((ceDiffMatrix (dmStructConst k G) 2).submatrix
        (Subtype.val : { T // wtBlk T.val = i } → _)
        (Subtype.val : { S // wtBlk S.val = i } → _)).rank =
      ∑ w : Fin 5,
      ((ceDiffMatrix (dmStructConst k G) 2).submatrix
        (Subtype.val : { T // wtBlk T.val = ⟨w⟩ } → _)
        (Subtype.val : { S // wtBlk S.val = ⟨w⟩ } → _)).rank :=
    Finset.sum_bij (fun i _ ↦ i.down) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ ULift.ext h)
      (fun w _ ↦ ⟨⟨w⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_u]
  rw [Fin.sum_univ_five]
  have hz_col : ∀ w : Fin 5, w.val < 2 →
      ((ceDiffMatrix (dmStructConst k G) 2).submatrix
        (Subtype.val : { T // wtBlk T.val = ⟨w⟩ } → _)
        (Subtype.val : { S // wtBlk S.val = ⟨w⟩ } → _)).rank = 0 := fun w hw ↦ by
    have : IsEmpty { S : CochainIdx (V ⊕ₗ OrderedEdge G) 2 // wtBlk S.val = ⟨w⟩ } :=
      ⟨fun ⟨S, hs⟩ ↦ by
        have := hwt_ge S; have := hwt_le S
        have hs' : (if h5 : subsetWeightLex G S.val < 5 then ⟨subsetWeightLex G S.val, h5⟩
          else (0 : Fin 5)) = w := congrArg ULift.down hs
        rw [dite_eq_left (by omega : subsetWeightLex G S.val < 5)] at hs'
        have := congrArg Fin.val hs'; dsimp only at this; omega⟩
    have hle := Matrix.rank_le_card_width ((ceDiffMatrix (dmStructConst k G) 2).submatrix
      (Subtype.val : { T // wtBlk T.val = ⟨w⟩ } → _)
      (Subtype.val : { S // wtBlk S.val = ⟨w⟩ } → _))
    rw [Fintype.card_eq_zero] at hle; omega
  have hz2 : ((ceDiffMatrix (dmStructConst k G) 2).submatrix
      (Subtype.val : { T // wtBlk T.val = ⟨2⟩ } → _)
      (Subtype.val : { S // wtBlk S.val = ⟨2⟩ } → _)).rank = 0 := by
    have : IsEmpty { T : CochainIdx (V ⊕ₗ OrderedEdge G) 3 // wtBlk T.val = ⟨2⟩ } :=
      ⟨fun ⟨T, ht⟩ ↦ by
        have := hwt_ge T
        have ht' : (if h5 : subsetWeightLex G T.val < 5 then ⟨subsetWeightLex G T.val, h5⟩
          else (0 : Fin 5)) = (2 : Fin 5) := congrArg ULift.down ht
        by_cases h5 : subsetWeightLex G T.val < 5
        · rw [dite_eq_left h5] at ht'
          have := congrArg Fin.val ht'; dsimp only at this; omega
        · rw [dite_eq_right h5] at ht'
          have := congrArg Fin.val ht'; omega⟩
    have hle := Matrix.rank_le_card_height ((ceDiffMatrix (dmStructConst k G) 2).submatrix
      (Subtype.val : { T // wtBlk T.val = ⟨2⟩ } → _)
      (Subtype.val : { S // wtBlk S.val = ⟨2⟩ } → _))
    rw [Fintype.card_eq_zero] at hle; omega
  have heq_w : ∀ (w : Fin 5), w.val ≠ 0 →
      ((ceDiffMatrix (dmStructConst k G) 2).submatrix
        (Subtype.val : { T // wtBlk T.val = ⟨w⟩ } → _)
        (Subtype.val : { S // wtBlk S.val = ⟨w⟩ } → _)).rank =
      ((ceDiffMatrix (dmStructConst k G) 2).submatrix
        (Subtype.val : { T // subsetWeightLex G T.val = w.val } → _)
        (Subtype.val : { S // subsetWeightLex G S.val = w.val } → _)).rank := fun w hw ↦ by
    let eR : { T : CochainIdx (V ⊕ₗ OrderedEdge G) 3 // wtBlk T.val = ⟨w⟩ } ≃
        { T : CochainIdx (V ⊕ₗ OrderedEdge G) 3 // subsetWeightLex G T.val = w.val } :=
      { toFun := fun ⟨T, ht⟩ ↦ ⟨T, by
          have ht' : (if h5 : subsetWeightLex G T.val < 5 then ⟨subsetWeightLex G T.val, h5⟩
            else (0 : Fin 5)) = w := congrArg ULift.down ht
          by_cases h5 : subsetWeightLex G T.val < 5
          · rw [dite_eq_left h5] at ht'; exact congrArg Fin.val ht'
          · rw [dite_eq_right h5] at ht'; exact absurd (congrArg Fin.val ht').symm hw⟩
        invFun := fun ⟨T, ht⟩ ↦ ⟨T, congrArg ULift.up (by simp [ht, w.isLt])⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    let eC : { S : CochainIdx (V ⊕ₗ OrderedEdge G) 2 // wtBlk S.val = ⟨w⟩ } ≃
        { S : CochainIdx (V ⊕ₗ OrderedEdge G) 2 // subsetWeightLex G S.val = w.val } :=
      { toFun := fun ⟨S, hs⟩ ↦ ⟨S, by
          have hs' : (if h5 : subsetWeightLex G S.val < 5 then ⟨subsetWeightLex G S.val, h5⟩
            else (0 : Fin 5)) = w := congrArg ULift.down hs
          by_cases h5 : subsetWeightLex G S.val < 5
          · rw [dite_eq_left h5] at hs'; exact congrArg Fin.val hs'
          · rw [dite_eq_right h5] at hs'; exact absurd (congrArg Fin.val hs').symm hw⟩
        invFun := fun ⟨S, hs⟩ ↦ ⟨S, congrArg ULift.up (by simp [hs, w.isLt])⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hsub : ((ceDiffMatrix (dmStructConst k G) 2).submatrix
        (Subtype.val : { T // subsetWeightLex G T.val = w.val } → _)
        (Subtype.val : { S // subsetWeightLex G S.val = w.val } → _)).submatrix eR eC =
        (ceDiffMatrix (dmStructConst k G) 2).submatrix
          (Subtype.val : { T // wtBlk T.val = ⟨w⟩ } → _)
          (Subtype.val : { S // wtBlk S.val = ⟨w⟩ } → _) := by ext _ _; rfl
    rw [← hsub, rank_submatrix_equiv_eq]
  rw [hz_col 0 (by decide), hz_col 1 (by decide), hz2,
    heq_w 3 (by decide), heq_w 4 (by decide)]
  change 0 + 0 + 0 +
      ((ceDiffMatrix (dmStructConst k G) 2).submatrix
        (Subtype.val : { T // subsetWeightLex G T.val = 3 } → _)
        (Subtype.val : { S // subsetWeightLex G S.val = 3 } → _)).rank +
      ((ceDiffMatrix (dmStructConst k G) 2).submatrix
        (Subtype.val : { T // subsetWeightLex G T.val = 4 } → _)
        (Subtype.val : { S // subsetWeightLex G S.val = 4 } → _)).rank = _
  rw [rank_dmDiffMatrix_two_wt3 k G, rank_dmDiffMatrix_two_wt4 k G]; omega

/-- Degree-2 Betti number formula (Pouseele–Tirao 2009; ABGGLP 2025, Thm. 26), cleared of
denominators:
`2 * b_2(G) + 2 * t_3(G) = |V| * (|V| - 1) + ∑ v, (deg v)^2`,
where `t_3(G) = (G.cliqueFinset 3).card` is the number of triangles in `G`. -/
theorem bettiNumber_two (k : Type u) [Field k] {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * bettiNumber k G 2 + 2 * (G.cliqueFinset 3).card =
      Fintype.card V * (Fintype.card V - 1) + ∑ v : V, (G.degree v) ^ 2 := by
  classical
  by_cases hV : Fintype.card V < 2
  · have hempE : IsEmpty (OrderedEdge G) := ⟨fun e ↦ by
      have := Finset.card_le_univ ({e.val.1, e.val.2} : Finset V)
      rw [Finset.card_pair (ne_of_lt e.property.1)] at this; omega⟩
    have hdeg0 : ∀ v : V, G.degree v = 0 := fun v ↦ by
      rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      exact hempE.elim (mkOrderedEdge v u ((SimpleGraph.mem_neighborFinset G v u).mp hu))
    have hcl0 : (G.cliqueFinset 3).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro s hs; have := (SimpleGraph.mem_cliqueFinset_iff.mp hs).card_eq
      have := Finset.card_le_univ s; omega
    have hb2 : bettiNumber k G 2 = 0 := by
      let b := (basis k G).reindex toLex
      have h := finrank_cohomology_eq b (dmStructConst k G) (dmStructConst_spec k G) 2
      have hcard : Fintype.card (V ⊕ₗ OrderedEdge G) = Fintype.card V := by
        rw [Fintype.card_congr toLex.symm, Fintype.card_sum,
          @Fintype.card_eq_zero _ _ hempE, add_zero]
      change Module.finrank k _ = 0
      rw [h]; dsimp only
      rw [hcard, Nat.choose_eq_zero_of_lt hV]; omega
    rw [hb2, hcl0]; simp [hdeg0]; cases h : Fintype.card V <;> omega
  · push Not at hV
    let b := (basis k G).reindex toLex
    have h := finrank_cohomology_eq b (dmStructConst k G) (dmStructConst_spec k G) 2
    have hcard : Fintype.card (V ⊕ₗ OrderedEdge G) =
        Fintype.card V + Fintype.card (OrderedEdge G) :=
      (Fintype.card_congr toLex.symm).trans Fintype.card_sum
    have hfilt_eq : ((Finset.univ.powersetCard 3 : Finset (Finset V)).filter
          fun T ↦ ∃ e : OrderedEdge G, e.val.1 ∈ T ∧ e.val.2 ∈ T).card =
        ∑ T ∈ (Finset.univ.powersetCard 3 : Finset (Finset V)),
          (if edgesInTriple G T = 0 then 0 else 1) := by
      have h1 : ∀ T : Finset V, (if edgesInTriple G T = 0 then 0 else 1) =
          if ∃ e : OrderedEdge G, e.val.1 ∈ T ∧ e.val.2 ∈ T then 1 else 0 := fun T ↦ by
        by_cases h0 : edgesInTriple G T = 0
        · rw [ite_eq_left h0, ite_eq_right]
          rintro ⟨e, he1, he2⟩
          have hpos : 0 < edgesInTriple G T :=
            Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1, he2⟩⟩
          omega
        · rw [ite_eq_right h0, ite_eq_left]
          obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
          exact ⟨e, (Finset.mem_filter.mp he).2⟩
      simp_rw [h1, Finset.sum_boole, Nat.cast_id]
    have hcomb := Finset.sum_congr rfl fun T (hT : T ∈ Finset.univ.powersetCard 3) ↦
      show 2 * (if edgesInTriple G T = 0 then 0 else 1) +
          edgesInTriple G T * (edgesInTriple G T - 1) =
        2 * edgesInTriple G T + 2 * (if edgesInTriple G T = 3 then 1 else 0) by
        have hle := edgesInTriple_le_three G (Finset.mem_powersetCard.mp hT).2
        have : edgesInTriple G T = 0 ∨ edgesInTriple G T = 1 ∨
            edgesInTriple G T = 2 ∨ edgesInTriple G T = 3 := by omega
        rcases this with hc | hc | hc | hc <;> simp [hc]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← hfilt_eq, sum_edgesInTriple G, sum_edgesInTriple_pairs G,
      sum_triangles_eq_cliqueFinset G] at hcomb
    have hdeg_sum := SimpleGraph.sum_degrees_eq_twice_card_edges G
    rw [← card_orderedEdge_eq_card_edgeFinset G] at hdeg_sum
    have hdeg_sq : ∑ v : V, (G.degree v) ^ 2 =
        (∑ v : V, G.degree v * (G.degree v - 1)) + ∑ v : V, G.degree v := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by cases hd : G.degree v <;> simp [pow_two]; ring
    have hch : ∀ m : ℕ, 2 * Nat.choose m 2 = m * (m - 1) := fun m ↦ by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
    have hle_rk : (ceDiffMatrix (dmStructConst k G) 2).rank +
        (ceDiffMatrix (dmStructConst k G) 1).rank ≤
        Nat.choose (Fintype.card V + Fintype.card (OrderedEdge G)) 2 :=
      rank_dmDiffMatrix_add_le (k := k) G 1
    rw [rank_dmDiffMatrix_two k G, rank_dmDiffMatrix_one k G] at hle_rk
    have hch_tot := hch (Fintype.card V + Fintype.card (OrderedEdge G))
    have hch_e := hch (Fintype.card (OrderedEdge G))
    have hm1 : (Fintype.card V + Fintype.card (OrderedEdge G)) *
        (Fintype.card V + Fintype.card (OrderedEdge G) - 1) =
        Fintype.card V * (Fintype.card V - 1) +
        2 * (Fintype.card (OrderedEdge G) * Fintype.card V) +
        Fintype.card (OrderedEdge G) * (Fintype.card (OrderedEdge G) - 1) := by
      zify [show 1 ≤ Fintype.card V by omega,
        show 1 ≤ Fintype.card V + Fintype.card (OrderedEdge G) by omega]
      cases Fintype.card (OrderedEdge G) with | zero => simp | succ _ => push_cast; ring
    have hm2 : Fintype.card (OrderedEdge G) * (Fintype.card V - 2) +
        2 * Fintype.card (OrderedEdge G) = Fintype.card (OrderedEdge G) * Fintype.card V := by
      zify [hV]; ring
    have hbet2 : bettiNumber k G 2 =
        Nat.choose (Fintype.card V + Fintype.card (OrderedEdge G)) 2 -
        (ceDiffMatrix (dmStructConst k G) 2).rank -
        (ceDiffMatrix (dmStructConst k G) 1).rank := by
      change Module.finrank k _ = _
      rw [h, hcard]
    rw [hbet2, rank_dmDiffMatrix_two k G, rank_dmDiffMatrix_one k G, hdeg_sq, hdeg_sum]
    omega

end LowDegreeAndAbelian

end DaniMainkar
