/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Literature.DegreeThreeTable

/-!
# Third Betti number formula for Dani–Mainkar Lie algebras (ABGGLP 2025, Thm. 5 & Table 1)

Proves the vanishing of essential degree-3 cohomology on graphs with `≥ 6` vertices over any
field `k`, the exact 23-graph induced-subgraph formula for `b_3(G)` over any characteristic-zero
field `k : Type`, and the exact closed form for complete graphs `K_n`:

* `DaniMainkar.essentialBetti_three_eq_zero_of_seven_le` (any `[Field k]`).
* `DaniMainkar.essentialBetti_three_eq_zero_of_card_six` (any `[Field k]`).
* `DaniMainkar.essentialBetti_three_eq_zero_of_six_le` (any `[Field k]`).
* `DaniMainkar.bettiNumber_three_eq_sum_le_five` (any `[Field k]`).
* `DaniMainkar.abgglpDeg3Graphs`, `DaniMainkar.abgglpDeg3Weights`: the 23 graphs and weights.
* `DaniMainkar.bettiNumber_three_eq_sum_23`: ABGGLP (2025), Theorem 5 (`thm:25`).
* `DaniMainkar.bettiNumber_three_top`: `b_3(K_n) = C(n,2) + 9 C(n,3) + 14 C(n,4) + 6 C(n,5)`
  (correcting the typo `26` for `β₃(K₄)` in ABGGLP 2025, line 911).
-/

@[expose] public section

universe u

namespace DaniMainkar

open LieCohomology.Compute DaniMainkar.Literature
open LieCohomology.Compute.AtlasCerts
open DaniMainkar.Literature.DegreeThreeData
open DaniMainkar.Literature.DegreeThreeTable

/-! ### Vanishing of `β₃(G)` on `≥ 6` vertices over ANY field -/

private lemma genSupport_card_le_two {V : Type u} [LinearOrder V]
    (G : SimpleGraph V) (x : V ⊕ OrderedEdge G) :
    (genSupport G x).card ≤ 2 := by
  cases x with
  | inl v => simp [genSupport]
  | inr e =>
    have hne : e.val.1 ≠ e.val.2 := ne_of_lt e.property.1
    change ({e.val.1, e.val.2} : Finset V).card ≤ 2
    rw [Finset.card_pair hne]

private lemma card_le_six_of_ess_three {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (S : EssIdxOf G toLex.symm 3) :
    Fintype.card V ≤ 6 := by
  classical
  have hsupp : S.val.val.biUnion (fun x ↦ genSupport G (toLex.symm x)) = Finset.univ :=
    S.property
  calc Fintype.card V
      = (Finset.univ : Finset V).card := (Finset.card_univ).symm
    _ = (S.val.val.biUnion (fun x ↦ genSupport G (toLex.symm x))).card := by rw [hsupp]
    _ ≤ ∑ x ∈ S.val.val, (genSupport G (toLex.symm x)).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ S.val.val, 2 := Finset.sum_le_sum fun x _ ↦ genSupport_card_le_two G _
    _ = S.val.val.card * 2 := by simp
    _ = 6 := by rw [S.val.property]

/-- Over any field `k`, `β₃(G) = 0` whenever `7 ≤ |V(G)|`. -/
theorem essentialBetti_three_eq_zero_of_seven_le (k : Type u) [Field k] {V : Type u}
    [Fintype V] [LinearOrder V] (G : SimpleGraph V) (h7 : 7 ≤ Fintype.card V) :
    essentialBetti k G 3 = 0 := by
  classical
  let b := (basis k G).reindex toLex
  have hb : ∀ i, b i = genElem k G (toLex.symm i) := fun i ↦ by
    simp only [b, Module.Basis.reindex_apply]
    cases hi : ofLex i <;> simp [basis_inl, basis_inr, genElem, hi]
  rw [essentialBetti_eq_rank_formula_of_equiv G toLex.symm b hb
    (dmStructConst k G) (dmStructConst_spec k G) 3]
  have hemp : IsEmpty (EssIdxOf G toLex.symm 3) := ⟨fun S ↦ by
    have := card_le_six_of_ess_three G S; omega⟩
  rw [@Fintype.card_eq_zero _ _ hemp]; simp

/-- Helper: on a 6-vertex graph, every essential 3-cochain consists of 3 pairwise
vertex-disjoint ordered edges covering `V`. -/
private lemma ess_three_card_six_eq_edges {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (h6 : Fintype.card V = 6) (S : EssIdxOf G toLex.symm 3) :
    ∃ (e₁ e₂ e₃ : OrderedEdge G),
      e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
      S.val.val = {toLex (Sum.inr e₁), toLex (Sum.inr e₂), toLex (Sum.inr e₃)} := by
  classical
  have hsupp : S.val.val.biUnion (fun x ↦ genSupport G (toLex.symm x)) = Finset.univ :=
    S.property
  have hsum_eq : ∑ x ∈ S.val.val, (genSupport G (toLex.symm x)).card = 6 := by
    have hle1 : 6 ≤ ∑ x ∈ S.val.val, (genSupport G (toLex.symm x)).card := by
      calc 6 = (Finset.univ : Finset V).card := by rw [Finset.card_univ, h6]
        _ = (S.val.val.biUnion (fun x ↦ genSupport G (toLex.symm x))).card := by rw [hsupp]
        _ ≤ ∑ x ∈ S.val.val, (genSupport G (toLex.symm x)).card := Finset.card_biUnion_le
    have hle2 : ∑ x ∈ S.val.val, (genSupport G (toLex.symm x)).card ≤ 6 := by
      calc ∑ x ∈ S.val.val, (genSupport G (toLex.symm x)).card
          ≤ ∑ _x ∈ S.val.val, 2 := Finset.sum_le_sum fun x _ ↦ genSupport_card_le_two G _
        _ = S.val.val.card * 2 := by simp
        _ = 6 := by rw [S.val.property]
    omega
  have hall_two : ∀ x ∈ S.val.val, (genSupport G (toLex.symm x)).card = 2 := by
    intro x hx
    have hle : ∀ y ∈ S.val.val, (genSupport G (toLex.symm y)).card ≤ 2 :=
      fun y _ ↦ genSupport_card_le_two G _
    by_contra hne
    have hlt : (genSupport G (toLex.symm x)).card < 2 := lt_of_le_of_ne (hle x hx) hne
    have := Finset.sum_lt_sum hle ⟨x, hx, hlt⟩
    have hconst : ∑ _x ∈ S.val.val, (2 : ℕ) = 6 := by simp [S.val.property]
    omega
  obtain ⟨x₁, x₂, x₃, h12, h13, h23, hEq⟩ := Finset.card_eq_three.mp S.val.property
  have hget : ∀ x ∈ S.val.val, ∃ e : OrderedEdge G, x = toLex (Sum.inr e) := fun x hx ↦ by
    cases h : ofLex x with
    | inl v =>
      have h2 := hall_two x hx
      change (genSupport G (ofLex x)).card = 2 at h2
      rw [h] at h2
      simp [genSupport] at h2
    | inr e => exact ⟨e, (toLex_ofLex x).symm.trans (congrArg toLex h)⟩
  obtain ⟨e₁, he₁⟩ := hget x₁ (by rw [hEq]; simp)
  obtain ⟨e₂, he₂⟩ := hget x₂ (by rw [hEq]; simp)
  obtain ⟨e₃, he₃⟩ := hget x₃ (by rw [hEq]; simp)
  refine ⟨e₁, e₂, e₃,
    fun h ↦ h12 (he₁.trans ((congrArg (fun e ↦ toLex (Sum.inr e)) h).trans he₂.symm)),
    fun h ↦ h13 (he₁.trans ((congrArg (fun e ↦ toLex (Sum.inr e)) h).trans he₃.symm)),
    fun h ↦ h23 (he₂.trans ((congrArg (fun e ↦ toLex (Sum.inr e)) h).trans he₃.symm)),
    by rw [hEq, he₁, he₂, he₃]⟩

/-- Over any field `k`, `β₃(G) = 0` for every 6-vertex graph `G`. -/
theorem essentialBetti_three_eq_zero_of_card_six (k : Type u) [Field k] {V : Type u}
    [Fintype V] [LinearOrder V] (G : SimpleGraph V) (h6 : Fintype.card V = 6) :
    essentialBetti k G 3 = 0 := by
  classical
  let b := (basis k G).reindex toLex
  have hb : ∀ i, b i = genElem k G (toLex.symm i) := fun i ↦ by
    simp only [b, Module.Basis.reindex_apply]
    cases hi : ofLex i <;> simp [basis_inl, basis_inr, genElem, hi]
  rw [essentialBetti_eq_rank_formula_of_equiv G toLex.symm b hb
    (dmStructConst k G) (dmStructConst_spec k G) 3]
  have h2_empty : IsEmpty (EssIdxOf G toLex.symm 2) := ⟨fun S ↦ by
    have hle : Fintype.card V ≤ 4 := by
      calc Fintype.card V
          = (Finset.univ : Finset V).card := (Finset.card_univ).symm
        _ = (S.val.val.biUnion (fun x ↦ genSupport G (toLex.symm x))).card := by rw [S.property]
        _ ≤ ∑ x ∈ S.val.val, (genSupport G (toLex.symm x)).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ S.val.val, 2 := Finset.sum_le_sum fun x _ ↦ genSupport_card_le_two G _
        _ = 4 := by simp [S.val.property]
    omega⟩
  have hm2 : essDiffMatrixOf G toLex.symm (dmStructConst k G) 2 = 0 := by
    ext _ j; exact h2_empty.elim j
  let M3 := essDiffMatrixOf G toLex.symm (dmStructConst k G) 3
  have hinj : Function.Injective M3.mulVecLin := by
    rw [injective_iff_map_eq_zero]; intro v hv; funext S₀
    obtain ⟨e₁, e₂, e₃, he12, he13, he23, hS₀⟩ :=
      ess_three_card_six_eq_edges G h6 S₀
    let a : V ⊕ₗ OrderedEdge G := toLex (Sum.inl e₁.val.1)
    let c : V ⊕ₗ OrderedEdge G := toLex (Sum.inl e₁.val.2)
    let y₁ : V ⊕ₗ OrderedEdge G := toLex (Sum.inr e₁)
    let y₂ : V ⊕ₗ OrderedEdge G := toLex (Sum.inr e₂)
    let y₃ : V ⊕ₗ OrderedEdge G := toLex (Sum.inr e₃)
    have hac : a ≠ c := fun h ↦ ne_of_lt e₁.property.1 (Sum.inl.inj (congrArg ofLex h))
    have hay₂ : a ≠ y₂ := fun h ↦ by cases congrArg ofLex h
    have hay₃ : a ≠ y₃ := fun h ↦ by cases congrArg ofLex h
    have hcy₂ : c ≠ y₂ := fun h ↦ by cases congrArg ofLex h
    have hcy₃ : c ≠ y₃ := fun h ↦ by cases congrArg ofLex h
    have hy12 : y₁ ≠ y₂ := fun h ↦ he12 (Sum.inr.inj (congrArg ofLex h))
    have hy13 : y₁ ≠ y₃ := fun h ↦ he13 (Sum.inr.inj (congrArg ofLex h))
    have hy23 : y₂ ≠ y₃ := fun h ↦ he23 (Sum.inr.inj (congrArg ofLex h))
    have hTcard : ({a, c, y₂, y₃} : Finset _).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hac, hay₂, hay₃]),
        Finset.card_insert_of_notMem (by simp [hcy₂, hcy₃]),
        Finset.card_pair hy23]
    have hTsupp : ({a, c, y₂, y₃} : Finset _).biUnion
        (fun x ↦ genSupport G (toLex.symm x)) = Finset.univ := by
      have hga : genSupport G (toLex.symm a) = {e₁.val.1} := rfl
      have hgc : genSupport G (toLex.symm c) = {e₁.val.2} := rfl
      have hgy₁ : genSupport G (toLex.symm y₁) = {e₁.val.1, e₁.val.2} := rfl
      have hS := S₀.property; rw [hS₀] at hS
      rw [← hS]; ext w
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨x, rfl | rfl | rfl | rfl, hw⟩
        · rw [hga, Finset.mem_singleton] at hw
          exact ⟨y₁, Or.inl rfl, by rw [hgy₁]; simp [hw]⟩
        · rw [hgc, Finset.mem_singleton] at hw
          exact ⟨y₁, Or.inl rfl, by rw [hgy₁]; simp [hw]⟩
        · exact ⟨y₂, Or.inr (Or.inl rfl), hw⟩
        · exact ⟨y₃, Or.inr (Or.inr rfl), hw⟩
      · rintro ⟨x, rfl | rfl | rfl, hw⟩
        · rw [hgy₁, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact ⟨a, Or.inl rfl, by rw [hga]; simp⟩
          · exact ⟨c, Or.inr (Or.inl rfl), by rw [hgc]; simp⟩
        · exact ⟨y₂, Or.inr (Or.inr (Or.inl rfl)), hw⟩
        · exact ⟨y₃, Or.inr (Or.inr (Or.inr rfl)), hw⟩
    let T₀ : EssIdxOf G toLex.symm 4 := ⟨⟨{a, c, y₂, y₃}, hTcard⟩, hTsupp⟩
    have hzero : ∑ S, M3 T₀ S * v S = 0 := congrFun hv T₀
    have hiff : ∀ S : EssIdxOf G toLex.symm 3,
        M3 T₀ S ≠ 0 ↔ S.val.val = {y₁, y₂, y₃} := fun S ↦ by
      change ceDiffMatrix (dmStructConst k G) 3 T₀.val S.val ≠ 0 ↔ _
      rw [dmDiffMatrix_ne_zero_iff]
      constructor
      · rintro ⟨e, h1, h2, he, hrest⟩
        have he_eq : e = e₁ := by
          have ha' : e.val.1 = e₁.val.1 ∨ e.val.1 = e₁.val.2 := by
            simpa [T₀, a, c, y₂, y₃] using h1
          have hc' : e.val.2 = e₁.val.1 ∨ e.val.2 = e₁.val.2 := by
            simpa [T₀, a, c, y₂, y₃] using h2
          rcases ha' with ha' | ha' <;> rcases hc' with hc' | hc'
          · exact absurd (ha'.trans hc'.symm) (ne_of_lt e.property.1)
          · exact Subtype.ext (Prod.ext ha' hc')
          · exact absurd (lt_trans (ha' ▸ hc' ▸ e.property.1) e₁.property.1) (lt_irrefl _)
          · exact absurd (ha'.trans hc'.symm) (ne_of_lt e.property.1)
        subst he_eq
        have hy2S : y₂ ∈ S.val.val :=
          ((hrest y₂).mp ⟨by simp [T₀], hay₂.symm, hcy₂.symm⟩).1
        have hy3S : y₃ ∈ S.val.val :=
          ((hrest y₃).mp ⟨by simp [T₀], hay₃.symm, hcy₃.symm⟩).1
        have hsub : ({y₁, y₂, y₃} : Finset _) ⊆ S.val.val := fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact he
          · exact hy2S
          · exact hy3S
        exact (Finset.eq_of_subset_of_card_le hsub (by
          rw [S.val.property, Finset.card_insert_of_notMem (by simp [hy12, hy13]),
            Finset.card_pair hy23])).symm
      · intro hSeq
        refine ⟨e₁, by simp [T₀, a], by simp [T₀, c], by rw [hSeq]; simp [y₁], fun x ↦ ?_⟩
        simp only [T₀, hSeq, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hna, hnc⟩
          · exact (hna rfl).elim
          · exact (hnc rfl).elim
          · exact ⟨Or.inr (Or.inl rfl), hy12.symm⟩
          · exact ⟨Or.inr (Or.inr rfl), hy13.symm⟩
        · rintro ⟨rfl | rfl | rfl, hn1⟩
          · exact (hn1 rfl).elim
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hay₂.symm, hcy₂.symm⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hay₃.symm, hcy₃.symm⟩
    rw [Finset.sum_eq_single S₀
      (fun S _ hne ↦ by
        rw [not_not.mp fun hn ↦
            hne (Subtype.ext (Subtype.ext (((hiff S).mp hn).trans hS₀.symm))),
          zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h)] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left ((hiff S₀).mpr hS₀)
  have hrk : M3.rank = Fintype.card (EssIdxOf G toLex.symm 3) := by
    rw [← Matrix.finrank_range_mulVecLin M3, LinearMap.finrank_range_of_inj hinj,
      Module.finrank_pi k]
  change Fintype.card (EssIdxOf G toLex.symm 3) - M3.rank -
    (essDiffMatrixOf G toLex.symm (dmStructConst k G) 2).rank = 0
  rw [hrk, hm2, Matrix.rank_zero]
  omega

/-- Over any field `k`, `β₃(G) = 0` for every graph with `6 ≤ |V(G)|`
(ABGGLP 2025, Remark 21 for degree 3). -/
theorem essentialBetti_three_eq_zero_of_six_le (k : Type u) [Field k] {V : Type u}
    [Fintype V] [LinearOrder V] (G : SimpleGraph V) (h6 : 6 ≤ Fintype.card V) :
    essentialBetti k G 3 = 0 := by
  by_cases heq : Fintype.card V = 6
  · exact essentialBetti_three_eq_zero_of_card_six k G heq
  · exact essentialBetti_three_eq_zero_of_seven_le k G (by omega)

/-- Over any field `k`, `b_3(G)` is the sum of `β₃(G[S])` over all induced subgraphs with
at most 5 vertices. -/
theorem bettiNumber_three_eq_sum_le_five (k : Type u) [Field k] {V : Type u}
    [Fintype V] [LinearOrder V] (G : SimpleGraph V) :
    bettiNumber k G 3 =
      ∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S ↦ S.card ≤ 5),
        essentialBetti k (G.induce (S : Set V)) 3 := by
  rw [bettiNumber_eq_sum_essential k G 3]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hnot ↦ ?_
  have hgt : 6 ≤ S.card := by
    have : ¬(S.card ≤ 5) := fun hle ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hle⟩)
    omega
  exact essentialBetti_three_eq_zero_of_six_le k (G.induce (S : Set V))
    (by simpa using hgt)

/-! ### The 23 canonical graphs of ABGGLP (2025), Theorem 5 & Table 1 -/

/-- The 23 pairwise non-isomorphic graphs with `β₃(H) > 0`
(ordered by vertex count `n = 2, 3, 4, 5` and canonical class index). -/
def abgglpDeg3Specs : Fin 23 → (Σ _ : ℕ, List (ℕ × ℕ) × ℕ) :=
  ![⟨2, [(0, 1)], 1⟩,
    ⟨3, [], 1⟩,
    ⟨3, [(0, 1)], 2⟩,
    ⟨3, [(0, 1), (0, 2)], 4⟩,
    ⟨3, [(0, 1), (0, 2), (1, 2)], 9⟩,
    ⟨4, [(0, 1), (0, 2)], 1⟩,
    ⟨4, [(0, 1), (0, 2), (0, 3)], 2⟩,
    ⟨4, [(0, 1), (0, 2), (1, 2)], 2⟩,
    ⟨4, [(0, 1), (0, 2), (1, 3)], 1⟩,
    ⟨4, [(0, 1), (0, 2), (0, 3), (1, 2)], 3⟩,
    ⟨4, [(0, 1), (0, 2), (1, 3), (2, 3)], 5⟩,
    ⟨4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)], 8⟩,
    ⟨4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 14⟩,
    ⟨5, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 4), (3, 4)], 1⟩,
    ⟨5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)], 1⟩,
    ⟨5, [(0, 1), (0, 2), (1, 3), (2, 4), (3, 4)], 1⟩,
    ⟨5, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (3, 4)], 1⟩,
    ⟨5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (2, 4)], 1⟩,
    ⟨5, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (3, 4)], 2⟩,
    ⟨5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3)], 2⟩,
    ⟨5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (2, 4), (3, 4)], 3⟩,
    ⟨5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4)], 4⟩,
    ⟨5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)], 6⟩]

/-- The 23 canonical graphs `H_i` from ABGGLP (2025), Theorem 5 / Table 1. -/
def abgglpDeg3Graphs (i : Fin 23) : Σ n : ℕ, SimpleGraph (Fin n) :=
  ⟨(abgglpDeg3Specs i).1, graphOfEdges (abgglpDeg3Specs i).1 (abgglpDeg3Specs i).2.1⟩

/-- The 23 essential degree-3 Betti weights `β₃(H_i)` from ABGGLP (2025), Table 1. -/
def abgglpDeg3Weights (i : Fin 23) : ℕ := (abgglpDeg3Specs i).2.2

private def insNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insNat x ys

private def insSort : List ℕ → List ℕ
  | [] => []
  | x :: xs => insNat x (insSort xs)

private lemma insNat_perm (x : ℕ) (l : List ℕ) : (insNat x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insNat
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

private lemma insSort_perm (l : List ℕ) : (insSort l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (insNat_perm x _).trans (List.Perm.cons x ih)

private lemma insNat_sorted (x : ℕ) : ∀ l : List ℕ, l.Pairwise (· ≤ ·) →
    (insNat x l).Pairwise (· ≤ ·)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, h => by
    unfold insNat
    split_ifs with hxy
    · exact List.pairwise_cons.mpr ⟨fun z hz ↦ by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hxy
        · exact hxy.trans ((List.pairwise_cons.mp h).1 z hz), h⟩
    · refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_,
        insNat_sorted x ys (List.pairwise_cons.mp h).2⟩
      rcases List.mem_cons.mp ((insNat_perm x ys).subset hz) with rfl | hz
      · omega
      · exact (List.pairwise_cons.mp h).1 z hz

private lemma insSort_sorted (l : List ℕ) : (insSort l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact insNat_sorted x _ ih

/-- Exact sorted degree sequence of a graph given as `(n, edges)`. -/
private def degSeqOf (n : ℕ) (edges : List (ℕ × ℕ)) : List ℕ :=
  insSort ((List.range n).map fun v ↦
    (edges.filter fun e ↦ e.1 == v || e.2 == v).length)

/-- Whether a graph given as `(n, edges)` contains a triangle (`K₃` subgraph). -/
private def hasTriOf (n : ℕ) (edges : List (ℕ × ℕ)) : Bool :=
  edges.any fun p ↦
    (List.range n).any fun c ↦
      edges.contains (p.1, c) && edges.contains (p.2, c)

/-- Check that `(n, m, degSeqOf, hasTriOf)` distinguishes all pairs among `abgglpDeg3Specs`. -/
private def checkDeg3PairwiseDistinct : Bool :=
  (List.finRange 23).all fun i ↦
    (List.finRange 23).all fun j ↦
      if i.val < j.val then
        let si := abgglpDeg3Specs i
        let sj := abgglpDeg3Specs j
        si.1 != sj.1 || si.2.1.length != sj.2.1.length ||
          degSeqOf si.1 si.2.1 != degSeqOf sj.1 sj.2.1 ||
          hasTriOf si.1 si.2.1 != hasTriOf sj.1 sj.2.1
      else true

/-- Map from `(n, cls)` with `canonBeta3_n[cls] > 0` to its index in `Fin 23`. -/
private def specIdxOf : ℕ → ℕ → Option (Fin 23)
  | 2, 1 => some 0
  | 3, 0 => some 1 | 3, 1 => some 2 | 3, 2 => some 3 | 3, 3 => some 4
  | 4, 2 => some 5 | 4, 3 => some 6 | 4, 4 => some 7 | 4, 6 => some 8
  | 4, 7 => some 9 | 4, 8 => some 10 | 4, 9 => some 11 | 4, 10 => some 12
  | 5, 18 => some 13 | 5, 19 => some 14 | 5, 26 => some 15 | 5, 27 => some 16
  | 5, 28 => some 17 | 5, 29 => some 18 | 5, 30 => some 19 | 5, 31 => some 20
  | 5, 32 => some 21 | 5, 33 => some 22
  | _, _ => none

private lemma checkDeg3PairwiseDistinct_ok : checkDeg3PairwiseDistinct = true := by
  decide +kernel

private lemma hasTriOf_iff {n : ℕ} {e : List (ℕ × ℕ)} (he : checkEdges n e = true) :
    hasTriOf n e = true ↔
      ∃ u v w : Fin n,
        (graphOfEdges n e).Adj u v ∧
        (graphOfEdges n e).Adj u w ∧
        (graphOfEdges n e).Adj v w := by
  have hmem_adj : ∀ {x y : Fin n}, x < y →
      ((graphOfEdges n e).Adj x y ↔ (x.val, y.val) ∈ e) := fun {x y} hlt ↦ by
    constructor
    · rintro ⟨_, hm | hm⟩
      · exact hm
      · have hbd := checkEdges_bounds he hm
        exact absurd (lt_trans hlt hbd.1) (lt_irrefl _)
    · intro hm
      exact ⟨ne_of_lt hlt, Or.inl hm⟩
  have hadj_symm_mem : ∀ {x y : Fin n}, (graphOfEdges n e).Adj x y →
      (x.val, y.val) ∈ e ∨ (y.val, x.val) ∈ e := fun h ↦ h.2
  constructor
  · intro h
    simp only [hasTriOf, List.any_eq_true, Bool.and_eq_true, List.contains_eq_mem,
      List.mem_range, decide_eq_true_eq] at h
    obtain ⟨⟨a, b⟩, hab, c, hc, hac, hbc⟩ := h
    have hab_b := checkEdges_bounds he hab
    have hac_b := checkEdges_bounds he hac
    have hbc_b := checkEdges_bounds he hbc
    refine ⟨⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, hc⟩, ?_, ?_, ?_⟩
    · exact ⟨by intro h'; have := congrArg Fin.val h'; dsimp at this; omega, Or.inl hab⟩
    · exact ⟨by intro h'; have := congrArg Fin.val h'; dsimp at this; omega, Or.inl hac⟩
    · exact ⟨by intro h'; have := congrArg Fin.val h'; dsimp at this; omega, Or.inl hbc⟩
  · rintro ⟨u, v, w, huv, huw, hvw⟩
    have hord : ∀ x y z : Fin n, x < y → y < z →
        (graphOfEdges n e).Adj x y →
        (graphOfEdges n e).Adj x z →
        (graphOfEdges n e).Adj y z →
        hasTriOf n e = true := fun x y z hxy hyz h1 h2 h3 ↦ by
      simp only [hasTriOf, List.any_eq_true, Bool.and_eq_true, List.contains_eq_mem,
        List.mem_range, decide_eq_true_eq]
      exact ⟨(x.val, y.val), (hmem_adj hxy).mp h1, z.val, z.isLt,
        (hmem_adj (lt_trans hxy hyz)).mp h2, (hmem_adj hyz).mp h3⟩
    have hne_uv : u ≠ v := huv.ne
    have hne_uw : u ≠ w := huw.ne
    have hne_vw : v ≠ w := hvw.ne
    rcases lt_or_gt_of_ne hne_uv with h1 | h1 <;>
    rcases lt_or_gt_of_ne hne_uw with h2 | h2 <;>
    rcases lt_or_gt_of_ne hne_vw with h3 | h3
    · exact hord u v w h1 h3 huv huw hvw
    · exact hord u w v h2 h3 huw huv hvw.symm
    · exact absurd (lt_trans h1 h3) (not_lt.mpr (le_of_lt h2))
    · exact hord w u v h2 h1 huw.symm hvw.symm huv
    · exact hord v u w h1 h2 huv.symm hvw huw
    · exact absurd (lt_trans h2 h3) (not_lt.mpr (le_of_lt h1))
    · exact hord v w u h3 h2 hvw huv.symm huw.symm
    · exact hord w v u h3 h1 hvw.symm huw.symm huv.symm

private lemma hasTriOf_eq_of_iso {n : ℕ} {e₁ e₂ : List (ℕ × ℕ)}
    (h1 : checkEdges n e₁ = true) (h2 : checkEdges n e₂ = true)
    (hiso : graphOfEdges n e₁ ≃g graphOfEdges n e₂) :
    hasTriOf n e₁ = hasTriOf n e₂ := by
  refine Bool.eq_iff_iff.mpr ?_
  rw [hasTriOf_iff h1, hasTriOf_iff h2]
  constructor
  · rintro ⟨u, v, w, huv, huw, hvw⟩
    exact ⟨hiso u, hiso v, hiso w,
      hiso.map_rel_iff.mpr huv, hiso.map_rel_iff.mpr huw, hiso.map_rel_iff.mpr hvw⟩
  · rintro ⟨u, v, w, huv, huw, hvw⟩
    exact ⟨hiso.symm u, hiso.symm v, hiso.symm w,
      hiso.symm.map_rel_iff.mpr huv, hiso.symm.map_rel_iff.mpr huw,
      hiso.symm.map_rel_iff.mpr hvw⟩

private lemma degSeqOf_eq_of_iso {n : ℕ} {e₁ e₂ : List (ℕ × ℕ)}
    (h1 : checkEdges n e₁ = true) (h2 : checkEdges n e₂ = true)
    (hiso : graphOfEdges n e₁ ≃g graphOfEdges n e₂) :
    degSeqOf n e₁ = degSeqOf n e₂ := by
  classical
  have hdeg : ∀ (e : List (ℕ × ℕ)) (he : checkEdges n e = true) (v : Fin n),
      (e.filter fun p ↦ p.1 == v.val || p.2 == v.val).length =
        (graphOfEdges n e).degree v := by
    intro e he v
    have hnd : e.Nodup := checkEdges_nodup he
    have hfnd : (e.filter fun p ↦ p.1 == v.val || p.2 == v.val).Nodup := hnd.filter _
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset,
      ← List.toFinset_card_of_nodup hfnd]
    refine Finset.card_bij
      (fun (p : ℕ × ℕ) hp ↦
        have hpm := List.mem_filter.mp (List.mem_toFinset.mp hp)
        have hbd := checkEdges_bounds he hpm.1
        if p.1 = v.val then ⟨p.2, hbd.2⟩ else ⟨p.1, by omega⟩)
      (fun (p : ℕ × ℕ) hp ↦ by
        have hpm := List.mem_filter.mp (List.mem_toFinset.mp hp)
        have hbd := checkEdges_bounds he hpm.1
        have hor : p.1 = v.val ∨ p.2 = v.val := by simpa using hpm.2
        rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet]
        split_ifs with h1v
        · exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, Or.inl (by
            rcases p with ⟨a, b⟩; dsimp only at h1v ⊢; subst h1v; exact hpm.1)⟩
        · have h2v : p.2 = v.val := hor.resolve_left h1v
          exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, Or.inr (by
            rcases p with ⟨a, b⟩; dsimp only at h2v ⊢; subst h2v; exact hpm.1)⟩)
      (fun (p₁ : ℕ × ℕ) h₁ (p₂ : ℕ × ℕ) h₂ heq ↦ by
        have hm1 := List.mem_filter.mp (List.mem_toFinset.mp h₁)
        have hm2 := List.mem_filter.mp (List.mem_toFinset.mp h₂)
        have hb1 := checkEdges_bounds he hm1.1
        have hb2 := checkEdges_bounds he hm2.1
        have ho1 : p₁.1 = v.val ∨ p₁.2 = v.val := by simpa using hm1.2
        have ho2 : p₂.1 = v.val ∨ p₂.2 = v.val := by simpa using hm2.2
        dsimp only at heq
        by_cases h1v : p₁.1 = v.val <;> by_cases h2v : p₂.1 = v.val <;>
          simp only [h1v, h2v, ↓reduceIte] at heq
        · exact Prod.ext (h1v.trans h2v.symm) (congrArg Fin.val heq)
        · have h22 := ho2.resolve_left h2v; have := congrArg Fin.val heq; dsimp at this; omega
        · have h12 := ho1.resolve_left h1v; have := congrArg Fin.val heq; dsimp at this; omega
        · exact Prod.ext (congrArg Fin.val heq)
            ((ho1.resolve_left h1v).trans (ho2.resolve_left h2v).symm))
      (fun w hw ↦ by
        rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hw
        obtain ⟨hne, hm | hm⟩ := hw
        · refine ⟨(v.val, w.val), List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hm, by simp⟩), ?_⟩
          simp
        · refine ⟨(w.val, v.val), List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hm, by simp⟩), ?_⟩
          have hne' : w.val ≠ v.val := fun h ↦ hne (Fin.ext h.symm)
          simp [hne'])
  have hperm : ((List.range n).map fun v ↦
      (e₁.filter fun p ↦ p.1 == v || p.2 == v).length).Perm
      ((List.range n).map fun v ↦
        (e₂.filter fun p ↦ p.1 == v || p.2 == v).length) := by
    have heq_f : ∀ (e : List (ℕ × ℕ)) (he : checkEdges n e = true),
        (List.range n).map (fun v ↦ (e.filter fun p ↦ p.1 == v || p.2 == v).length) =
        (List.finRange n).map (fun v ↦ (graphOfEdges n e).degree v) := fun e he ↦ by
      apply List.ext_getElem (by simp); intro i hi₁ hi₂
      simp only [List.getElem_map, List.getElem_range]
      have hi_lt : i < n := by
        simpa only [List.length_map, List.length_range] using hi₁
      have hfin : (List.finRange n)[i]'(by simpa using hi₂) = ⟨i, hi_lt⟩ := by
        apply Fin.ext; simp
      rw [hfin]
      exact hdeg e he ⟨i, hi_lt⟩
    rw [heq_f e₁ h1, heq_f e₂ h2]
    have hp : (List.finRange n).Perm ((List.finRange n).map hiso.toEquiv) := by
      have hnd1 : (List.finRange n).Nodup := List.nodup_finRange n
      have hnd2 : ((List.finRange n).map hiso.toEquiv).Nodup := hnd1.map hiso.toEquiv.injective
      refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun x ↦ ?_
      simp only [List.mem_finRange, List.mem_map, true_and, true_iff]
      exact ⟨hiso.toEquiv.symm x, hiso.toEquiv.apply_symm_apply x⟩
    have hmp := hp.map (fun v ↦ (graphOfEdges n e₂).degree v)
    rw [List.map_map] at hmp
    refine (hmp.trans ?_).symm
    exact List.Perm.of_eq (List.map_congr_left fun v _ ↦ SimpleGraph.Iso.degree_eq hiso v)
  exact ((insSort_perm _).trans (hperm.trans (insSort_perm _).symm)).eq_of_pairwise
    (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) (insSort_sorted _) (insSort_sorted _)

private lemma abgglp_not_iso {i j : Fin 23} (hne : i ≠ j) :
    IsEmpty ((abgglpDeg3Graphs i).2 ≃g (abgglpDeg3Graphs j).2) := by
  classical
  refine ⟨fun hiso ↦ ?_⟩
  have hcheck : ∀ a b : Fin 23, a.val < b.val →
      (abgglpDeg3Specs a).1 = (abgglpDeg3Specs b).1 →
      (abgglpDeg3Specs a).2.1.length = (abgglpDeg3Specs b).2.1.length →
      degSeqOf (abgglpDeg3Specs a).1 (abgglpDeg3Specs a).2.1 =
        degSeqOf (abgglpDeg3Specs b).1 (abgglpDeg3Specs b).2.1 →
      hasTriOf (abgglpDeg3Specs a).1 (abgglpDeg3Specs a).2.1 ≠
        hasTriOf (abgglpDeg3Specs b).1 (abgglpDeg3Specs b).2.1 := fun a b hab h1 h2 h3 ↦ by
    have ok := checkDeg3PairwiseDistinct_ok
    simp only [checkDeg3PairwiseDistinct, List.all_eq_true, List.mem_finRange,
      true_implies] at ok
    have := ok a b
    simp only [hab, ↓reduceIte, Bool.or_eq_true, bne_iff_ne, ne_eq] at this
    rcases this with ((h | h) | h) | h
    · exact absurd h1 h
    · exact absurd h2 h
    · exact absurd h3 h
    · exact h
  have hmk : ∀ (n : ℕ) (e₁ e₂ : List (ℕ × ℕ)),
      checkEdges n e₁ = true → checkEdges n e₂ = true →
      (graphOfEdges n e₁ ≃g graphOfEdges n e₂) →
      e₁.length = e₂.length ∧ degSeqOf n e₁ = degSeqOf n e₂ ∧
        hasTriOf n e₁ = hasTriOf n e₂ := by
    intro n e₁ e₂ hca hcb hiso''
    have hcard_e : Fintype.card (OrderedEdge (graphOfEdges n e₁)) =
        Fintype.card (OrderedEdge (graphOfEdges n e₂)) :=
      Fintype.card_congr
        { toFun := fun e ↦ mkOrderedEdge (hiso'' e.val.1) (hiso'' e.val.2)
            (hiso''.map_rel_iff.mpr e.property.2)
          invFun := fun e ↦ mkOrderedEdge (hiso''.symm e.val.1) (hiso''.symm e.val.2)
            (hiso''.symm.map_rel_iff.mpr e.property.2)
          left_inv := fun e ↦ orderedEdge_eq_of_pair (by
            rw [mkOrderedEdge_pair]; simp only [mkOrderedEdge]
            split_ifs <;> simp [Finset.pair_comm])
          right_inv := fun e ↦ orderedEdge_eq_of_pair (by
            rw [mkOrderedEdge_pair]; simp only [mkOrderedEdge]
            split_ifs <;> simp [Finset.pair_comm]) }
    have c1 := Fintype.card_congr (edgeOrderIso _ _ (edgesMatchGraph_of_check hca)).symm
    have c2 := Fintype.card_congr (edgeOrderIso _ _ (edgesMatchGraph_of_check hcb)).symm
    rw [Fintype.card_fin] at c1 c2
    exact ⟨by omega, degSeqOf_eq_of_iso hca hcb hiso'', hasTriOf_eq_of_iso hca hcb hiso''⟩
  have hca_all : ∀ x : Fin 23,
      checkEdges (abgglpDeg3Specs x).1 (abgglpDeg3Specs x).2.1 = true := fun x ↦ by
    fin_cases x <;> decide
  have hcontra : ∀ a b : Fin 23, a.val < b.val →
      ((abgglpDeg3Graphs a).2 ≃g (abgglpDeg3Graphs b).2) → False := by
    intro a b hab hiso'
    have hn : (abgglpDeg3Specs a).1 = (abgglpDeg3Specs b).1 := by
      have hc := Fintype.card_congr hiso'.toEquiv
      change Fintype.card (Fin (abgglpDeg3Specs a).1) =
        Fintype.card (Fin (abgglpDeg3Specs b).1) at hc
      rw [Fintype.card_fin, Fintype.card_fin] at hc
      exact hc
    let castIso : graphOfEdges (abgglpDeg3Specs b).1 (abgglpDeg3Specs b).2.1 ≃g
        graphOfEdges (abgglpDeg3Specs a).1 (abgglpDeg3Specs b).2.1 :=
      { toEquiv := (finCongr hn).symm
        map_rel_iff' := fun {x y} ↦ by
          simp only [graphOfEdges, Equiv.symm_apply_eq, finCongr_apply, ne_eq]
          exact ⟨fun ⟨hne', h⟩ ↦ ⟨fun heq ↦ hne' (by simp [heq]), h⟩,
            fun ⟨hne', h⟩ ↦ ⟨fun heq ↦ hne' (by
              apply Fin.ext; simpa using congrArg Fin.val heq), h⟩⟩ }
    have hca := hca_all a
    have hcb : checkEdges (abgglpDeg3Specs a).1 (abgglpDeg3Specs b).2.1 = true := by
      rw [hn]; exact hca_all b
    obtain ⟨hm, hd, ht⟩ := hmk _ _ _ hca hcb (hiso'.trans castIso)
    have hd' : degSeqOf (abgglpDeg3Specs a).1 (abgglpDeg3Specs a).2.1 =
        degSeqOf (abgglpDeg3Specs b).1 (abgglpDeg3Specs b).2.1 := by
      rwa [← hn]
    have ht' : hasTriOf (abgglpDeg3Specs a).1 (abgglpDeg3Specs a).2.1 =
        hasTriOf (abgglpDeg3Specs b).1 (abgglpDeg3Specs b).2.1 := by
      rwa [← hn]
    exact hcheck a b hab hn hm hd' ht'
  rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hlt
  · exact hcontra i j hlt hiso
  · exact hcontra j i hlt hiso.symm

/-- Classification of `specIdxOf` on all 51 canonical graphs across `n = 2, 3, 4, 5`. -/
private def checkSpecIdxMap : Bool :=
  let chk := fun (n : ℕ) (ce : List (List (ℕ × ℕ))) (bs : List ℕ) ↦
    (List.range ce.length).all fun c ↦
      match ce[c]?, bs[c]? with
      | some edges, some b =>
        match specIdxOf n c with
        | none => b == 0
        | some i =>
          let sp := abgglpDeg3Specs i
          sp.1 == n && sp.2.1 == edges && sp.2.2 == b
      | _, _ => false
  chk 2 canonEdges2 canonBeta3V2 &&
  chk 3 canonEdges3 canonBeta3V3 &&
  chk 4 canonEdges4 canonBeta3V4 &&
  chk 5 canonEdges5 canonBeta3V5

private lemma checkSpecIdxMap_ok : checkSpecIdxMap = true := by decide +kernel

private lemma ess_three_match_23 {k : Type} [Field k] [CharZero k]
    {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) (h5 : Fintype.card V ≤ 5) :
    (essentialBetti k G 3 = 0) ∨
    (∃ i : Fin 23, Nonempty (G ≃g (abgglpDeg3Graphs i).2) ∧
      essentialBetti k G 3 = abgglpDeg3Weights i) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hcast_iso : ∀ (m : ℕ) (hm : Fintype.card V = m),
      ∃ H : SimpleGraph (Fin m),
        Nonempty (G ≃g H) ∧ essentialBetti k G 3 = essentialBetti k H 3 := fun m hm ↦ by
    let em : V ≃ Fin m := e.trans (finCongr hm)
    let H : SimpleGraph (Fin m) := G.map em.toEmbedding
    have hi : G ≃g H :=
      { toEquiv := em
        map_rel_iff' := fun {a b} ↦ by
          dsimp only [H]
          rw [SimpleGraph.map_adj]
          exact ⟨fun ⟨a', b', hab, ha, hb⟩ ↦ (em.injective ha) ▸ (em.injective hb) ▸ hab,
            fun hab ↦ ⟨a, b, hab, rfl, rfl⟩⟩ }
    exact ⟨H, ⟨hi⟩, essentialBetti_congr (k := k) _ _ hi 3⟩
  have hspec : ∀ (n : ℕ) (ce : List (List (ℕ × ℕ))) (bs : List ℕ)
      (H : SimpleGraph (Fin n)) (cls : ℕ) (edges : List (ℕ × ℕ)),
      (∀ c < ce.length,
        match ce[c]?, bs[c]? with
        | some ed, some b =>
          match specIdxOf n c with
          | none => b = 0
          | some i =>
            let sp := abgglpDeg3Specs i
            sp.1 = n ∧ sp.2.1 = ed ∧ sp.2.2 = b
        | _, _ => False) →
      cls < ce.length → ce[cls]? = some edges →
      Nonempty (H ≃g graphOfEdges n edges) →
      essentialBetti k H 3 = bs.getD cls 0 →
      (essentialBetti k H 3 = 0) ∨
      (∃ i : Fin 23, Nonempty (H ≃g (abgglpDeg3Graphs i).2) ∧
        essentialBetti k H 3 = abgglpDeg3Weights i) := by
    intro n ce bs H cls edges hmap hclt hget ⟨hisoH⟩ hb
    have hm := hmap cls hclt
    rw [hget] at hm
    cases hbs : bs[cls]? with
    | none => simp [hbs] at hm
    | some b =>
      rw [hbs] at hm
      rw [List.getD_eq_getElem?_getD, hbs, Option.getD_some] at hb
      cases hsi : specIdxOf n cls with
      | none =>
        rw [hsi] at hm; left; exact hb.trans hm
      | some i =>
        rw [hsi] at hm
        obtain ⟨hn_eq, he_eq, hb_eq⟩ := hm
        right
        refine ⟨i, ?_, hb.trans hb_eq.symm⟩
        change Nonempty (H ≃g graphOfEdges (abgglpDeg3Specs i).1 (abgglpDeg3Specs i).2.1)
        rw [he_eq]
        rcases hn_eq with rfl
        exact ⟨hisoH⟩
  have hok := checkSpecIdxMap_ok
  simp only [checkSpecIdxMap, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok
  have mk_hmap : ∀ (n : ℕ) (ce : List (List (ℕ × ℕ))) (bs : List ℕ),
      (∀ x < ce.length,
        (match ce[x]?, bs[x]? with
        | some ed, some b =>
          match specIdxOf n x with
          | none => b == 0
          | some i =>
            let sp := abgglpDeg3Specs i
            sp.1 == n && sp.2.1 == ed && sp.2.2 == b
        | _, _ => false) = true) →
      ∀ c < ce.length,
        match ce[c]?, bs[c]? with
        | some ed, some b =>
          match specIdxOf n c with
          | none => b = 0
          | some i =>
            let sp := abgglpDeg3Specs i
            sp.1 = n ∧ sp.2.1 = ed ∧ sp.2.2 = b
        | _, _ => False := fun n ce bs hf c hc ↦ by
    have := hf c hc
    cases hce : ce[c]? with
    | none => simp [hce] at this
    | some ed =>
      cases hbs : bs[c]? with
      | none => simp [hce, hbs] at this
      | some b =>
        simp only [hce, hbs] at this ⊢
        cases hsi : specIdxOf n c with
        | none => simpa [hsi] using this
        | some i => simpa [hsi, Bool.and_eq_true, beq_iff_eq, and_assoc] using this
  match hn : Fintype.card V with
  | 0 =>
    obtain ⟨H, _, hce⟩ := hcast_iso 0 hn
    left; exact hce.trans (essentialBetti_three_fin0 k H)
  | 1 =>
    obtain ⟨H, _, hce⟩ := hcast_iso 1 hn
    left; exact hce.trans (essentialBetti_three_fin1 k H)
  | 2 =>
    obtain ⟨H, ⟨hi0⟩, hce⟩ := hcast_iso 2 hn
    have hfin := essentialBetti_three_fin2 k H
    by_cases ha : H.Adj 0 1
    · right
      have hiH : H ≃g graphOfEdges 2 [(0, 1)] :=
        { toEquiv := Equiv.refl _
          map_rel_iff' := fun {a b} ↦ by
            fin_cases a <;> fin_cases b <;> simp [graphOfEdges, ha, ha.symm] }
      refine ⟨0, ⟨hi0.trans hiH⟩,
        hce.trans (by simpa [ha, abgglpDeg3Weights, abgglpDeg3Specs] using hfin)⟩
    · left; exact hce.trans (by simpa [ha] using hfin)
  | 3 =>
    obtain ⟨H, ⟨hi0⟩, hce⟩ := hcast_iso 3 hn
    obtain ⟨cls, edges, hclt, hget, hisoH, hb⟩ := essentialBetti_three_fin3 k H
    have hres := hspec 3 canonEdges3 canonBeta3V3 H cls edges
      (mk_hmap 3 _ _ hok.1.1.2) hclt hget hisoH hb
    rcases hres with h0 | ⟨i, ⟨hi⟩, hb'⟩
    · left; exact hce.trans h0
    · right; exact ⟨i, ⟨hi0.trans hi⟩, hce.trans hb'⟩
  | 4 =>
    obtain ⟨H, ⟨hi0⟩, hce⟩ := hcast_iso 4 hn
    obtain ⟨cls, edges, hclt, hget, hisoH, hb⟩ := essentialBetti_three_fin4 k H
    have hres := hspec 4 canonEdges4 canonBeta3V4 H cls edges
      (mk_hmap 4 _ _ hok.1.2) hclt hget hisoH hb
    rcases hres with h0 | ⟨i, ⟨hi⟩, hb'⟩
    · left; exact hce.trans h0
    · right; exact ⟨i, ⟨hi0.trans hi⟩, hce.trans hb'⟩
  | 5 =>
    obtain ⟨H, ⟨hi0⟩, hce⟩ := hcast_iso 5 hn
    obtain ⟨cls, edges, hclt, hget, hisoH, hb⟩ := essentialBetti_three_fin5 k H
    have hres := hspec 5 canonEdges5 canonBeta3V5 H cls edges
      (mk_hmap 5 _ _ hok.2) hclt hget hisoH hb
    rcases hres with h0 | ⟨i, ⟨hi⟩, hb'⟩
    · left; exact hce.trans h0
    · right; exact ⟨i, ⟨hi0.trans hi⟩, hce.trans hb'⟩
  | m + 6 => omega

open scoped Classical in
/-- **ABGGLP (2025), Theorem 5 (`thm:25`) & Table 1:**
Over any characteristic-zero field `k : Type`, the third Betti number of any finite simple graph
`G` is a weighted count of induced subgraphs isomorphic to the 23 canonical graphs
`abgglpDeg3Graphs`. -/
theorem bettiNumber_three_eq_sum_23 (k : Type) [Field k] [CharZero k]
    {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) :
    bettiNumber k G 3 =
      ∑ i : Fin 23, abgglpDeg3Weights i *
        (Finset.univ.filter (fun S : Finset V ↦
          Nonempty (G.induce (S : Set V) ≃g (abgglpDeg3Graphs i).2))).card := by
  classical
  rw [bettiNumber_three_eq_sum_le_five k G]
  have hpart :
      ∑ i : Fin 23, abgglpDeg3Weights i *
        (Finset.univ.filter fun S : Finset V ↦
          Nonempty (G.induce (S : Set V) ≃g (abgglpDeg3Graphs i).2)).card =
      ∑ i : Fin 23,
        ∑ S ∈ Finset.univ.filter (fun S : Finset V ↦
          Nonempty (G.induce (S : Set V) ≃g (abgglpDeg3Graphs i).2)),
          essentialBetti k (G.induce (S : Set V)) 3 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hconst : ∀ S ∈ Finset.univ.filter (fun S : Finset V ↦
        Nonempty (G.induce (S : Set V) ≃g (abgglpDeg3Graphs i).2)),
        essentialBetti k (G.induce (S : Set V)) 3 = abgglpDeg3Weights i := fun S hS ↦ by
      obtain ⟨hiso⟩ := (Finset.mem_filter.mp hS).2
      refine (essentialBetti_congr (k := k) _ _ hiso 3).trans ?_
      fin_cases i
      · exact essentialBetti_three_of_check (by decide +kernel :
          checkDeg3Entry 2 [(0, 1)] 1 deg3N2C1 = true)
      · exact essentialBetti_three_of_check (by decide +kernel :
          checkDeg3Entry 3 [] 1 deg3N3C0 = true)
      · exact essentialBetti_three_of_check (by decide +kernel :
          checkDeg3Entry 3 [(0, 1)] 2 deg3N3C1 = true)
      · exact essentialBetti_three_of_check (by decide +kernel :
          checkDeg3Entry 3 [(0, 1), (0, 2)] 4 deg3N3C2 = true)
      · exact essentialBetti_three_of_check (by decide +kernel :
          checkDeg3Entry 3 [(0, 1), (0, 2), (1, 2)] 9 deg3N3C3 = true)
      · exact essentialBetti_three_of_check (by decide +kernel :
          checkDeg3Entry 4 [(0, 1), (0, 2)] 1 deg3N4C2 = true)
      · exact essentialBetti_three_of_check (by decide +kernel :
          checkDeg3Entry 4 [(0, 1), (0, 2), (0, 3)] 2 deg3N4C3 = true)
      · exact essentialBetti_three_of_check (by decide +kernel :
          checkDeg3Entry 4 [(0, 1), (0, 2), (1, 2)] 2 deg3N4C4 = true)
      · exact essentialBetti_three_of_check (by decide +kernel :
          checkDeg3Entry 4 [(0, 1), (0, 2), (1, 3)] 1 deg3N4C6 = true)
      · exact essentialBetti_three_of_check (by decide +kernel :
          checkDeg3Entry 4 [(0, 1), (0, 2), (0, 3), (1, 2)] 3 deg3N4C7 = true)
      · exact essentialBetti_three_of_check (by decide +kernel :
          checkDeg3Entry 4 [(0, 1), (0, 2), (1, 3), (2, 3)] 5 deg3N4C8 = true)
      · exact essentialBetti_three_of_check (by decide +kernel :
          checkDeg3Entry 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)] 8 deg3N4C9 = true)
      · exact essentialBetti_three_of_check (by decide +kernel :
          checkDeg3Entry 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] 14 deg3N4C10 = true)
      · exact essentialBetti_three_of_check (by decide +kernel :
          checkDeg3Entry 5 [(0, 1), (0, 2), (0, 3), (1, 4), (2, 4), (3, 4)] 1 deg3N5C18 = true)
      · exact essentialBetti_three_of_check (by decide +kernel :
          checkDeg3Entry 5 [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
            1 deg3N5C19 = true)
      · exact essentialBetti_three_of_check (by decide +kernel :
          checkDeg3Entry 5 [(0, 1), (0, 2), (1, 3), (2, 4), (3, 4)] 1 deg3N5C26 = true)
      · exact essentialBetti_three_of_check (by decide +kernel :
          checkDeg3Entry 5 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (3, 4)] 1 deg3N5C27 = true)
      · exact essentialBetti_three_of_check (by decide +kernel :
          checkDeg3Entry 5 [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (2, 4)]
            1 deg3N5C28 = true)
      · exact essentialBetti_three_of_check (by decide +kernel :
          checkDeg3Entry 5 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (3, 4)]
            2 deg3N5C29 = true)
      · exact essentialBetti_three_of_check (by decide +kernel :
          checkDeg3Entry 5 [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3)]
            2 deg3N5C30 = true)
      · exact essentialBetti_three_of_check (by decide +kernel :
          checkDeg3Entry 5 [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (2, 4), (3, 4)]
            3 deg3N5C31 = true)
      · exact essentialBetti_three_of_check (by decide +kernel :
          checkDeg3Entry 5 [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4)]
            4 deg3N5C32 = true)
      · exact essentialBetti_three_of_check (by decide +kernel :
          checkDeg3Entry 5
            [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
            6 deg3N5C33 = true)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hpart, ← Finset.sum_biUnion]
  · refine (Finset.sum_subset ?_ fun S hS hnot ↦ ?_).symm
    · intro S hS
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hS
      obtain ⟨hiso⟩ := (Finset.mem_filter.mp hi).2
      have hcard : S.card = (abgglpDeg3Graphs i).1 := by
        simpa [Fintype.card_coe, Fintype.card_fin] using Fintype.card_congr hiso.toEquiv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hcard]; fin_cases i <;> decide
    · have h5 : Fintype.card S ≤ 5 := by
        rw [Fintype.card_coe]; exact (Finset.mem_filter.mp hS).2
      rcases ess_three_match_23 (k := k) (G.induce (S : Set V)) h5 with h0 | ⟨i, ⟨hi⟩, _⟩
      · exact h0
      · exact absurd (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ S, ⟨hi⟩⟩⟩) hnot
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S hSi hSj
    obtain ⟨h1⟩ := (Finset.mem_filter.mp hSi).2
    obtain ⟨h2⟩ := (Finset.mem_filter.mp hSj).2
    exact (abgglp_not_iso hij).false (h1.symm.trans h2)

/-! ### Exact `b_3(K_n)` for all `n : ℕ` (correcting ABGGLP 2025, line 911) -/

/-- Exact third Betti number of the complete graph `K_n` over any characteristic-zero field
`k : Type`: `b_3(K_n) = C(n,2) + 9 C(n,3) + 14 C(n,4) + 6 C(n,5)`
(correcting the typo `26` for `β₃(K₄)` in ABGGLP 2025, line 911). -/
theorem bettiNumber_three_top (k : Type) [Field k] [CharZero k] (n : ℕ) :
    bettiNumber k (⊤ : SimpleGraph (Fin n)) 3 =
      n.choose 2 + 9 * n.choose 3 + 14 * n.choose 4 + 6 * n.choose 5 := by
  classical
  rw [bettiNumber_three_eq_sum_le_five k (⊤ : SimpleGraph (Fin n))]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range 6)
    fun S hS ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2)]
  have hval : ∀ r ∈ Finset.range 6,
      (∑ S ∈ ((Finset.univ : Finset (Finset (Fin n))).filter (fun S ↦ S.card ≤ 5)).filter
          (fun S ↦ S.card = r),
        essentialBetti k ((⊤ : SimpleGraph (Fin n)).induce (S : Set (Fin n))) 3) =
      n.choose r * essentialBetti k (⊤ : SimpleGraph (Fin r)) 3 := fun r hr ↦ by
    have hconst : ∀ S ∈ ((Finset.univ : Finset (Finset (Fin n))).filter
        (fun S ↦ S.card ≤ 5)).filter (fun S ↦ S.card = r),
        essentialBetti k ((⊤ : SimpleGraph (Fin n)).induce (S : Set (Fin n))) 3 =
          essentialBetti k (⊤ : SimpleGraph (Fin r)) 3 := fun S hS ↦ by
      have hc : S.card = r := (Finset.mem_filter.mp hS).2
      let e : S ≃ Fin r := (S.orderIsoOfFin hc).symm.toEquiv
      let hiso : (⊤ : SimpleGraph (Fin n)).induce (S : Set (Fin n)) ≃g
          (⊤ : SimpleGraph (Fin r)) :=
        { toEquiv := e
          map_rel_iff' := fun {a b} ↦ by
            simp only [SimpleGraph.top_adj, SimpleGraph.induce_adj, ne_eq,
              e.injective.eq_iff, Subtype.ext_iff] }
      exact essentialBetti_congr (k := k) _ _ hiso 3
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    congr 1
    have hf : ((Finset.univ : Finset (Finset (Fin n))).filter (fun S ↦ S.card ≤ 5)).filter
        (fun S ↦ S.card = r) = Finset.univ.powersetCard r := by
      ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      have := Finset.mem_range.mp hr
      omega
    rw [hf, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl hval]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [essentialBetti_three_fin0 k _, essentialBetti_three_fin1 k _,
    essentialBetti_three_top_two k, essentialBetti_three_top_three k,
    essentialBetti_three_top_four k, essentialBetti_three_top_five k]
  ring

end DaniMainkar
