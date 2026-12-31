/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.Hypergraph.MaurerCartan
public import LieCohomology.DaniMainkar.Literature.Common
public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.CohomologyRing

/-!
# Bridge from hypergraph Maurer–Cartan cohomology to Chevalley–Eilenberg cohomology

Proves `Hypergraph.hyperBetti_ofSimpleGraph_eq_bettiNumber`: for every finite simple graph `G` and
every field `k`, the `L_∞`-Betti numbers of `SimpleHypergraph.ofSimpleGraph G` coincide with the
Chevalley–Eilenberg Betti numbers of `DaniMainkar k G`.
-/

@[expose] public section

universe u

namespace Hypergraph

open DaniMainkarHypergraph

section SimpleGraphCohomologyBridge

variable (k : Type u) [Field k] {V : Type u} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Map a Maurer–Cartan monomial of `ofSimpleGraph G` to a `CochainIdx (V ⊕ₗ OrderedEdge G) p`. -/
noncomputable def mcIdxToCochainIdx (p : ℕ)
    (m : MCCochainIdx (SimpleHypergraph.ofSimpleGraph G) p) :
    LieCohomology.Compute.CochainIdx (V ⊕ₗ DaniMainkar.OrderedEdge G) p := by
  classical
  let sV : Finset (V ⊕ₗ DaniMainkar.OrderedEdge G) :=
    m.val.verts.map ⟨fun v ↦ toLex (Sum.inl v), fun _ _ h ↦ Sum.inl.inj (congrArg ofLex h)⟩
  let sE : Finset (V ⊕ₗ DaniMainkar.OrderedEdge G) :=
    m.val.edges.support.map ⟨fun e ↦ toLex (Sum.inr ((orderedEdgeEquivHyperEdge G).symm e)),
      fun _ _ h ↦ (orderedEdgeEquivHyperEdge G).symm.injective (Sum.inr.inj (congrArg ofLex h))⟩
  have hdisj : Disjoint sV sE := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    obtain ⟨v, _, hv⟩ := Finset.mem_map.mp h1
    obtain ⟨e, _, he⟩ := Finset.mem_map.mp h2
    have := congrArg ofLex (hv.trans he.symm); cases this
  refine ⟨sV ∪ sE, ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  have hdeg := m.property; dsimp only [MCMonomial.deg] at hdeg
  have hEeq : m.val.edges.sum (fun e c ↦ c * (e.val.card - 1)) = m.val.edges.support.card := by
    rw [Finsupp.sum, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have h2 : e.val.card = 2 := SimpleHypergraph.ofSimpleGraph_isUniform G e.val e.property
    have hle1 : m.val.edges e ≤ 1 := m.val.even_le_one e (by rw [h2]; exact ⟨1, rfl⟩)
    have hpos : 1 ≤ m.val.edges e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he)
    rw [h2]; omega
  omega

/-- Inverse map from `CochainIdx (V ⊕ₗ OrderedEdge G) p` to
`MCCochainIdx (ofSimpleGraph G) p`. -/
noncomputable def cochainIdxToMCIdx (p : ℕ)
    (T : LieCohomology.Compute.CochainIdx (V ⊕ₗ DaniMainkar.OrderedEdge G) p) :
    MCCochainIdx (SimpleHypergraph.ofSimpleGraph G) p := by
  classical
  let sV : Finset V := T.val.biUnion fun x ↦
    match ofLex x with | Sum.inl v => {v} | Sum.inr _ => ∅
  let sE : Finset (SimpleHypergraph.ofSimpleGraph G).Edge := T.val.biUnion fun x ↦
    match ofLex x with | Sum.inl _ => ∅ | Sum.inr e => {orderedEdgeEquivHyperEdge G e}
  let μ : (SimpleHypergraph.ofSimpleGraph G).Edge →₀ ℕ :=
    Finsupp.onFinset sE (fun e ↦ if e ∈ sE then 1 else 0) fun e h ↦ by
      by_contra hn; exact h (by simp [hn])
  refine ⟨⟨sV, μ, fun e _ ↦ by
    change (if e ∈ sE then 1 else 0) ≤ 1; split_ifs <;> omega⟩, ?_⟩
  dsimp only [MCMonomial.deg]
  have hsum : μ.sum (fun e c ↦ c * (e.val.card - 1)) = sE.card := by
    rw [Finsupp.sum]
    have hsupp : μ.support = sE := by ext e; simp [μ, Finsupp.mem_support_iff]
    rw [hsupp, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have h2 := SimpleHypergraph.ofSimpleGraph_isUniform G e.val e.property
    simp [μ, he, h2]
  rw [hsum]
  let tV := T.val.filter fun x ↦ match ofLex x with | Sum.inl _ => true | _ => false
  let tE := T.val.filter fun x ↦ match ofLex x with | Sum.inr _ => true | _ => false
  have h1 : sV.card = tV.card := Finset.card_bij
    (fun v _ ↦ toLex (Sum.inl v))
    (fun v hv ↦ by
      obtain ⟨y, hy, hvy⟩ := Finset.mem_biUnion.mp hv
      cases hoy : ofLex y with
      | inl w =>
        simp only [hoy, Finset.mem_singleton] at hvy
        exact Finset.mem_filter.mpr
          ⟨by subst hvy; rwa [← hoy, toLex_ofLex], by simp⟩
      | inr _ => simp [hoy] at hvy)
    (fun _ _ _ _ h ↦ Sum.inl.inj (congrArg ofLex h))
    (fun y hy ↦ by
      obtain ⟨hyT, hyV⟩ := Finset.mem_filter.mp hy
      cases hoy : ofLex y with
      | inl v =>
        exact ⟨v, Finset.mem_biUnion.mpr ⟨y, hyT, by simp [hoy]⟩,
          by rw [← hoy, toLex_ofLex]⟩
      | inr _ => simp [hoy] at hyV)
  have h2 : sE.card = tE.card := Finset.card_bij
    (fun e _ ↦ toLex (Sum.inr ((orderedEdgeEquivHyperEdge G).symm e)))
    (fun e he ↦ by
      obtain ⟨y, hy, hey⟩ := Finset.mem_biUnion.mp he
      cases hoy : ofLex y with
      | inl _ => simp [hoy] at hey
      | inr e' =>
        simp only [hoy, Finset.mem_singleton] at hey
        exact Finset.mem_filter.mpr
          ⟨by rw [hey, Equiv.symm_apply_apply, ← hoy, toLex_ofLex]; exact hy, by simp⟩)
    (fun _ _ _ _ h ↦ (orderedEdgeEquivHyperEdge G).symm.injective
      (Sum.inr.inj (congrArg ofLex h)))
    (fun y hy ↦ by
      obtain ⟨hyT, hyE⟩ := Finset.mem_filter.mp hy
      cases hoy : ofLex y with
      | inl _ => simp [hoy] at hyE
      | inr e' =>
        exact ⟨orderedEdgeEquivHyperEdge G e',
          Finset.mem_biUnion.mpr ⟨y, hyT, by simp [hoy]⟩,
          by simp [← hoy, toLex_ofLex]⟩)
  have hpart : sV.card + sE.card = T.val.card := by
    rw [h1, h2, ← Finset.card_union_of_disjoint]
    · congr 1; ext y; simp only [Finset.mem_union, Finset.mem_filter, tV, tE]
      cases ofLex y <;> simp
    · refine Finset.disjoint_filter.mpr fun y _ hV hE ↦ ?_
      cases hoy : ofLex y <;> simp [hoy] at hV hE
  rw [hpart, T.property]

/-- Membership characterization for `mcIdxToCochainIdx`. -/
private lemma mem_mcIdxToCochainIdx {p : ℕ}
    (m : MCCochainIdx (SimpleHypergraph.ofSimpleGraph G) p)
    (x : V ⊕ₗ DaniMainkar.OrderedEdge G) :
    x ∈ (mcIdxToCochainIdx G p m).val ↔
      match ofLex x with
      | Sum.inl v => v ∈ m.val.verts
      | Sum.inr e => orderedEdgeEquivHyperEdge G e ∈ m.val.edges.support := by
  classical
  rcases toLex.surjective x with ⟨y, rfl⟩
  simp only [mcIdxToCochainIdx, Finset.mem_union, Finset.mem_map, ofLex_toLex]
  cases y with
  | inl v =>
    constructor
    · rintro (⟨w, hw, hwx⟩ | ⟨_, _, hex⟩)
      · exact (Sum.inl.inj (congrArg ofLex hwx)) ▸ hw
      · cases congrArg ofLex hex
    · intro hv
      exact Or.inl ⟨v, hv, rfl⟩
  | inr e =>
    constructor
    · rintro (⟨_, _, hwx⟩ | ⟨e', he', hex⟩)
      · cases congrArg ofLex hwx
      · have heq : (orderedEdgeEquivHyperEdge G).symm e' = e :=
          Sum.inr.inj (congrArg ofLex hex)
        change (orderedEdgeEquivHyperEdge G) e ∈ m.val.edges.support
        rwa [← heq, Equiv.apply_symm_apply]
    · intro he
      refine Or.inr ⟨orderedEdgeEquivHyperEdge G e, he, ?_⟩
      change toLex (Sum.inr ((orderedEdgeEquivHyperEdge G).symm
        (orderedEdgeEquivHyperEdge G e))) = toLex (Sum.inr e)
      rw [Equiv.symm_apply_apply]

/-- Bijection between `MCCochainIdx (ofSimpleGraph G) p` and
`CochainIdx (V ⊕ₗ OrderedEdge G) p`. -/
noncomputable def mcIdxEquivCochainIdx (p : ℕ) :
    MCCochainIdx (SimpleHypergraph.ofSimpleGraph G) p ≃
      LieCohomology.Compute.CochainIdx (V ⊕ₗ DaniMainkar.OrderedEdge G) p where
  toFun := mcIdxToCochainIdx G p
  invFun := cochainIdxToMCIdx G p
  left_inv := fun m ↦ Subtype.ext <| MCMonomial.ext
    (by
      classical
      ext v
      simp only [cochainIdxToMCIdx, Finset.mem_biUnion, mem_mcIdxToCochainIdx]
      constructor
      · rintro ⟨x, hx, hvx⟩
        cases hox : ofLex x with
        | inl w =>
          simp only [hox, Finset.mem_singleton] at hvx
          simpa [hox, hvx] using hx
        | inr _ => simp [hox] at hvx
      · intro hv
        exact ⟨toLex (Sum.inl v), by simpa using hv, by simp⟩)
    (by
      classical
      ext e
      simp only [cochainIdxToMCIdx, Finsupp.onFinset_apply, Finset.mem_biUnion,
        mem_mcIdxToCochainIdx]
      have hiff : (∃ x, (match ofLex x with
            | Sum.inl v => v ∈ m.val.verts
            | Sum.inr e' => orderedEdgeEquivHyperEdge G e' ∈ m.val.edges.support) ∧
            e ∈ match ofLex x with
            | Sum.inl _ => (∅ : Finset (SimpleHypergraph.ofSimpleGraph G).Edge)
            | Sum.inr e' => {orderedEdgeEquivHyperEdge G e'}) ↔
          e ∈ m.val.edges.support := by
        constructor
        · rintro ⟨x, hx, he⟩
          cases hox : ofLex x with
          | inl _ => simp [hox] at he
          | inr e' =>
            simp only [hox, Finset.mem_singleton] at he
            have : orderedEdgeEquivHyperEdge G e' ∈ m.val.edges.support := by simpa [hox] using hx
            rwa [← he] at this
        · intro he
          refine ⟨toLex (Sum.inr ((orderedEdgeEquivHyperEdge G).symm e)), ?_, by simp⟩
          simpa using he
      change (if _ then (1 : ℕ) else 0) = m.val.edges e
      by_cases he : e ∈ m.val.edges.support
      · rw [ite_eq_left (by simpa using hiff.mpr he)]
        have h2 := SimpleHypergraph.ofSimpleGraph_isUniform G e.val e.property
        have hle := m.val.even_le_one e (by rw [h2]; exact ⟨1, rfl⟩)
        have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he)
        omega
      · rw [ite_eq_right (by simpa using mt hiff.mp he), Finsupp.notMem_support_iff.mp he])
  right_inv := fun T ↦ Subtype.ext <| by
    classical
    ext x
    rw [mem_mcIdxToCochainIdx]
    simp only [cochainIdxToMCIdx, Finsupp.mem_support_iff, Finsupp.onFinset_apply,
      Finset.mem_biUnion]
    cases hox : ofLex x with
    | inl v =>
      constructor
      · rintro ⟨y, hy, hvy⟩
        cases hoy : ofLex y with
        | inl w =>
          simp only [hoy, Finset.mem_singleton] at hvy
          have hyx : y = x := by rw [← toLex_ofLex y, ← toLex_ofLex x, hoy, hox, hvy]
          exact hyx ▸ hy
        | inr _ => simp [hoy] at hvy
      · intro hx; exact ⟨x, hx, by simp [hox]⟩
    | inr e =>
      constructor
      · intro hne
        have hex : ∃ y ∈ T.val, orderedEdgeEquivHyperEdge G e ∈
            match ofLex y with
            | Sum.inl _ => (∅ : Finset (SimpleHypergraph.ofSimpleGraph G).Edge)
            | Sum.inr e' => {orderedEdgeEquivHyperEdge G e'} := by
          by_contra h; exact hne (by simp [h])
        obtain ⟨y, hy, hey⟩ := hex
        cases hoy : ofLex y with
        | inl _ => simp [hoy] at hey
        | inr e' =>
          simp only [hoy, Finset.mem_singleton] at hey
          have heq : e' = e := (orderedEdgeEquivHyperEdge G).injective hey.symm
          have hyx : y = x := by rw [← toLex_ofLex y, ← toLex_ofLex x, hoy, hox, heq]
          exact hyx ▸ hy
      · intro hx
        simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
        exact ⟨x, hx, by simp [hox]⟩

/-- Sorting a 2-element hyperedge `{a, b}` with `a < b` yields `[a, b]`. -/
private lemma sort_orderedEdge (e₀ : DaniMainkar.OrderedEdge G) :
    (orderedEdgeEquivHyperEdge G e₀).val.sort (· ≤ ·) = [e₀.val.1, e₀.val.2] := by
  have hnodup : ([e₀.val.1, e₀.val.2] : List V).Nodup := by
    simp [ne_of_lt e₀.property.1]
  have hperm : List.Perm ((orderedEdgeEquivHyperEdge G e₀).val.sort (· ≤ ·))
      [e₀.val.1, e₀.val.2] :=
    (Finset.sort_perm_toList _ _).trans <|
      (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnodup).mpr fun v ↦ by
        simp [orderedEdgeEquivHyperEdge]
  have hpair1 : ((orderedEdgeEquivHyperEdge G e₀).val.sort (· ≤ ·)).Pairwise (· ≤ ·) :=
    Finset.pairwise_sort _ _
  have hpair2 : ([e₀.val.1, e₀.val.2] : List V).Pairwise (· ≤ ·) := by
    simp [le_of_lt e₀.property.1]
  exact hperm.eq_of_pairwise (fun _ _ _ _ ↦ le_antisymm) hpair1 hpair2

/-- Lexicographic order on `OrderedEdge G` (via `Sum.inr`) agrees with `edgeLt` on
`ofSimpleGraph G`. -/
private lemma orderedEdge_lt_iff_edgeLt (e₁ e₂ : DaniMainkar.OrderedEdge G) :
    @LT.lt _ (inferInstance : LinearOrder (V ⊕ₗ DaniMainkar.OrderedEdge G)).toLT
        (toLex (Sum.inr e₁)) (toLex (Sum.inr e₂)) ↔
      edgeLt (orderedEdgeEquivHyperEdge G e₁).val (orderedEdgeEquivHyperEdge G e₂).val := by
  have h1 : @LT.lt _ (inferInstance : LinearOrder (V ⊕ₗ DaniMainkar.OrderedEdge G)).toLT
        (toLex (Sum.inr e₁)) (toLex (Sum.inr e₂)) ↔
      e₁.val.1 < e₂.val.1 ∨ (e₁.val.1 = e₂.val.1 ∧ e₁.val.2 < e₂.val.2) := by
    have hiff : ∀ a b : DaniMainkar.OrderedEdge G,
        @LT.lt _ (LieCohomology.Compute.orderedEdgeLinearOrder G).toLT a b ↔
          toLex a.val < toLex b.val := fun a b ↦ by
      have hle : ∀ x y : DaniMainkar.OrderedEdge G,
          @LE.le _ (LieCohomology.Compute.orderedEdgeLinearOrder G).toLE x y ↔
            toLex x.val ≤ toLex y.val := fun _ _ ↦ Iff.rfl
      rw [@lt_iff_le_not_ge _ (LieCohomology.Compute.orderedEdgeLinearOrder G).toPreorder,
        hle a b, hle b a, ← lt_iff_le_not_ge]
    constructor
    · intro h
      have h0 : @LT.lt _ (LieCohomology.Compute.orderedEdgeLinearOrder G).toLT e₁ e₂ := by
        cases h with
        | inr h' => exact h'
      exact Prod.Lex.lt_iff.mp ((hiff e₁ e₂).mp h0)
    · intro h
      have h0 : @LT.lt _ (LieCohomology.Compute.orderedEdgeLinearOrder G).toLT e₁ e₂ :=
        (hiff e₁ e₂).mpr (Prod.Lex.lt_iff.mpr h)
      exact Sum.Lex.inr h0
  rw [h1]
  change _ ↔ (orderedEdgeEquivHyperEdge G e₁).val.sort (· ≤ ·) <
    (orderedEdgeEquivHyperEdge G e₂).val.sort (· ≤ ·)
  rw [sort_orderedEdge G e₁, sort_orderedEdge G e₂]
  have hlex2 : ∀ a b c d : V, ([a, b] : List V) < [c, d] ↔ a < c ∨ (a = c ∧ b < d) := by
    intro a b c d; constructor
    · intro h
      cases h with
      | rel h1 => exact Or.inl h1
      | cons h2 =>
        cases h2 with
        | rel h3 => exact Or.inr ⟨rfl, h3⟩
        | cons h4 => cases h4
    · rintro (h1 | ⟨rfl, h2⟩)
      · exact List.Lex.rel h1
      · exact List.Lex.cons (List.Lex.rel h2)
  exact (hlex2 e₁.val.1 e₁.val.2 e₂.val.1 e₂.val.2).symm

/-- Exact parity match between `dmDiffMatrix` sign exponent and `diffSignExp + sgnOf`. -/
private lemma graphBridge_sign_parity {q : ℕ}
    (m : MCCochainIdx (SimpleHypergraph.ofSimpleGraph G) q)
    (W : LieCohomology.Compute.CochainIdx (V ⊕ₗ DaniMainkar.OrderedEdge G) (q + 1))
    (e : DaniMainkar.OrderedEdge G)
    (haW : toLex (Sum.inl e.val.1) ∈ W.val)
    (_hcW : toLex (Sum.inl e.val.2) ∈ W.val)
    (_heU : toLex (Sum.inr e) ∈ (mcIdxEquivCochainIdx G q m).val)
    (hrest : ∀ x, (x ∈ W.val ∧ x ≠ toLex (Sum.inl e.val.1) ∧ x ≠ toLex (Sum.inl e.val.2)) ↔
      (x ∈ (mcIdxEquivCochainIdx G q m).val ∧ x ≠ toLex (Sum.inr e)))
    (hdisj : Disjoint m.val.verts (orderedEdgeEquivHyperEdge G e).val)
    (he_supp : orderedEdgeEquivHyperEdge G e ∈ m.val.edges.support)
    (_hW_eq : (mcIdxEquivCochainIdx G (q + 1)).symm W =
      ⟨⟨m.val.verts ∪ (orderedEdgeEquivHyperEdge G e).val,
        edgeDec m.val.edges (orderedEdgeEquivHyperEdge G e),
        fun e' h ↦ le_trans (Nat.sub_le _ _) (m.val.even_le_one e' h)⟩,
        (deg_diff_step m.val (orderedEdgeEquivHyperEdge G e) he_supp hdisj).trans
          (congrArg (· + 1) m.property)⟩) :
    ((DaniMainkar.Literature.dmLtCount W.val (toLex (Sum.inl e.val.1)) +
      DaniMainkar.Literature.dmLtCount W.val (toLex (Sum.inl e.val.2)) +
      DaniMainkar.Literature.dmLtCount (mcIdxEquivCochainIdx G q m).val (toLex (Sum.inr e))) +
      q) % 2 =
    ((q + 1) + diffSignExp m.val (orderedEdgeEquivHyperEdge G e)) % 2 := by
  classical
  let eH := orderedEdgeEquivHyperEdge G e
  have hcard_eH : eH.val.card = 2 := SimpleHypergraph.ofSimpleGraph_isUniform G eH.val eH.property
  have hev_eH : Even eH.val.card := by rw [hcard_eH]; exact ⟨1, rfl⟩
  have hlt_a : DaniMainkar.Literature.dmLtCount W.val (toLex (Sum.inl e.val.1)) =
      ltCount m.val.verts e.val.1 := by
    unfold DaniMainkar.Literature.dmLtCount ltCount
    have hmap : W.val.filter (· < toLex (Sum.inl e.val.1)) =
        (m.val.verts.filter (· < e.val.1)).map
          ⟨fun w ↦ toLex (Sum.inl w), fun _ _ h ↦ Sum.inl.inj (congrArg ofLex h)⟩ := by
      ext x; rcases toLex.surjective x with ⟨y, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_map]
      constructor
      · rintro ⟨hxW, hxlt⟩
        cases y with
        | inl w =>
          have hltw : w < e.val.1 := Sum.Lex.inl_lt_inl_iff.mp hxlt
          have hne1 : (toLex (Sum.inl w) : V ⊕ₗ DaniMainkar.OrderedEdge G) ≠
              toLex (Sum.inl e.val.1) := fun h ↦ by rw [h] at hxlt; exact lt_irrefl _ hxlt
          have hne2 : (toLex (Sum.inl w) : V ⊕ₗ DaniMainkar.OrderedEdge G) ≠
              toLex (Sum.inl e.val.2) := fun h ↦ by
            rw [h] at hxlt; exact not_lt_of_gt e.property.1 (Sum.Lex.inl_lt_inl_iff.mp hxlt)
          have hmU := ((hrest (toLex (Sum.inl w))).mp ⟨hxW, hne1, hne2⟩).1
          change toLex (Sum.inl w) ∈ (mcIdxToCochainIdx G q m).val at hmU
          rw [mem_mcIdxToCochainIdx] at hmU
          exact ⟨w, ⟨by simpa using hmU, hltw⟩, rfl⟩
        | inr _ => cases hxlt
      · rintro ⟨w, ⟨hwm, hltw⟩, hEq⟩
        have hmU : toLex (Sum.inl w) ∈ (mcIdxEquivCochainIdx G q m).val := by
          change toLex (Sum.inl w) ∈ (mcIdxToCochainIdx G q m).val
          rw [mem_mcIdxToCochainIdx]; simpa using hwm
        have hmW := (hrest (toLex (Sum.inl w))).mpr ⟨hmU, fun h ↦ by cases congrArg ofLex h⟩
        rw [← hEq]; exact ⟨hmW.1, Sum.Lex.inl_lt_inl_iff.mpr hltw⟩
    have hcard := congrArg Finset.card hmap
    rw [Finset.card_map] at hcard
    refine (congrArg Finset.card ?_).trans hcard
    ext y; simp only [Finset.mem_filter]
    refine and_congr_right fun _ ↦ ?_
    rcases toLex.surjective y with ⟨z, rfl⟩
    cases z with
    | inl w => simp
    | inr e' => constructor <;> (intro h; cases h)
  have hlt_c : DaniMainkar.Literature.dmLtCount W.val (toLex (Sum.inl e.val.2)) =
      ltCount m.val.verts e.val.2 + 1 := by
    unfold DaniMainkar.Literature.dmLtCount ltCount
    have hmap : W.val.filter (· < toLex (Sum.inl e.val.2)) =
        insert (toLex (Sum.inl e.val.1))
          ((m.val.verts.filter (· < e.val.2)).map
            ⟨fun w ↦ toLex (Sum.inl w), fun _ _ h ↦ Sum.inl.inj (congrArg ofLex h)⟩) := by
      ext x; rcases toLex.surjective x with ⟨y, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_map]
      constructor
      · rintro ⟨hxW, hxlt⟩
        cases y with
        | inl w =>
          have hltw : w < e.val.2 := Sum.Lex.inl_lt_inl_iff.mp hxlt
          by_cases hw1 : w = e.val.1
          · left; rw [hw1]
          · right
            have hne1 : (toLex (Sum.inl w) : V ⊕ₗ DaniMainkar.OrderedEdge G) ≠
                toLex (Sum.inl e.val.1) := fun h ↦ hw1 (Sum.inl.inj (congrArg ofLex h))
            have hne2 : (toLex (Sum.inl w) : V ⊕ₗ DaniMainkar.OrderedEdge G) ≠
                toLex (Sum.inl e.val.2) := fun h ↦ by rw [h] at hxlt; exact lt_irrefl _ hxlt
            have hmU := ((hrest (toLex (Sum.inl w))).mp ⟨hxW, hne1, hne2⟩).1
            change toLex (Sum.inl w) ∈ (mcIdxToCochainIdx G q m).val at hmU
            rw [mem_mcIdxToCochainIdx] at hmU
            exact ⟨w, ⟨by simpa using hmU, hltw⟩, rfl⟩
        | inr _ => cases hxlt
      · rintro (hEq | ⟨w, ⟨hwm, hltw⟩, hEq⟩)
        · rw [hEq]; exact ⟨haW, Sum.Lex.inl_lt_inl_iff.mpr e.property.1⟩
        · have hmU : toLex (Sum.inl w) ∈ (mcIdxEquivCochainIdx G q m).val := by
            change toLex (Sum.inl w) ∈ (mcIdxToCochainIdx G q m).val
            rw [mem_mcIdxToCochainIdx]; simpa using hwm
          have hmW := (hrest (toLex (Sum.inl w))).mpr ⟨hmU, fun h ↦ by cases congrArg ofLex h⟩
          rw [← hEq]; exact ⟨hmW.1, Sum.Lex.inl_lt_inl_iff.mpr hltw⟩
    have hnot : (toLex (Sum.inl e.val.1) : V ⊕ₗ DaniMainkar.OrderedEdge G) ∉
        (m.val.verts.filter (· < e.val.2)).map
          ⟨fun w ↦ toLex (Sum.inl w), fun _ _ h ↦ Sum.inl.inj (congrArg ofLex h)⟩ := by
      simp only [Finset.mem_map, Finset.mem_filter, not_exists, not_and]
      intro w hw heq
      have hwe : w = e.val.1 := Sum.inl.inj (congrArg ofLex heq)
      exact Finset.disjoint_left.mp hdisj (hwe ▸ hw.1) (by simp [orderedEdgeEquivHyperEdge])
    have hcard := congrArg Finset.card hmap
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map] at hcard
    refine (congrArg Finset.card ?_).trans hcard
    ext y; simp only [Finset.mem_filter]
    refine and_congr_right fun _ ↦ ?_
    rcases toLex.surjective y with ⟨z, rfl⟩
    cases z with
    | inl w => simp
    | inr e' => constructor <;> (intro h; cases h)
  have hlt_e : DaniMainkar.Literature.dmLtCount (mcIdxEquivCochainIdx G q m).val
      (toLex (Sum.inr e)) = m.val.verts.card + evenLtCount m.val.edges eH := by
    unfold DaniMainkar.Literature.dmLtCount evenLtCount
    let lo : LinearOrder (V ⊕ₗ DaniMainkar.OrderedEdge G) := inferInstance
    have hmap : @Finset.filter _ (fun y ↦ @LT.lt _ lo.toLT y (toLex (Sum.inr e)))
          (Classical.decPred _) (mcIdxEquivCochainIdx G q m).val =
        (m.val.verts.map ⟨fun w ↦ toLex (Sum.inl w),
          fun _ _ h ↦ Sum.inl.inj (congrArg ofLex h)⟩) ∪
        ((m.val.edges.support.filter fun e' ↦ Even e'.val.card ∧ edgeLt e'.val eH.val).map
          ⟨fun e' ↦ toLex (Sum.inr ((orderedEdgeEquivHyperEdge G).symm e')),
            fun _ _ h ↦ (orderedEdgeEquivHyperEdge G).symm.injective
              (Sum.inr.inj (congrArg ofLex h))⟩) := by
      ext x; rcases toLex.surjective x with ⟨y, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_map]
      change (toLex y ∈ (mcIdxToCochainIdx G q m).val ∧
        @LT.lt _ lo.toLT (toLex y) (toLex (Sum.inr e))) ↔ _
      rw [mem_mcIdxToCochainIdx]
      cases y with
      | inl w =>
        constructor
        · rintro ⟨hw, _⟩; left; exact ⟨w, hw, rfl⟩
        · rintro (⟨u, hu, hux⟩ | ⟨_, _, hux⟩)
          · have hwu : u = w := Sum.inl.inj (congrArg ofLex hux)
            exact ⟨hwu ▸ hu, Sum.Lex.sep w e⟩
          · cases congrArg ofLex hux
      | inr e' =>
        constructor
        · rintro ⟨he', hxlt⟩
          right
          refine ⟨orderedEdgeEquivHyperEdge G e', ⟨he', ?_, ?_⟩,
            congrArg (fun z ↦ (toLex (Sum.inr z) : V ⊕ₗ DaniMainkar.OrderedEdge G))
              ((orderedEdgeEquivHyperEdge G).symm_apply_apply e')⟩
          · rw [SimpleHypergraph.ofSimpleGraph_isUniform G _
              (orderedEdgeEquivHyperEdge G e').property]
            exact ⟨1, rfl⟩
          · exact (orderedEdge_lt_iff_edgeLt G e' e).mp hxlt
        · rintro (⟨_, _, hux⟩ | ⟨e'', ⟨he'', _, hlt'⟩, hux⟩)
          · cases congrArg ofLex hux
          · have heq : (orderedEdgeEquivHyperEdge G).symm e'' = e' :=
              Sum.inr.inj (congrArg ofLex hux)
            have h1 : e'' = orderedEdgeEquivHyperEdge G e' := by
              rw [← heq, Equiv.apply_symm_apply]
            subst h1
            exact ⟨he'', (orderedEdge_lt_iff_edgeLt G e' e).mpr hlt'⟩
    have hcard := congrArg Finset.card hmap
    rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map] at hcard
    · exact hcard
    · refine Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_map.mp h2
      cases congrArg ofLex h
  have hinv_sum : ltCount m.val.verts e.val.1 + ltCount m.val.verts e.val.2 +
      invCount m.val.verts eH.val = 2 * m.val.verts.card := by
    have h1 : eH.val = {e.val.1} ∪ {e.val.2} := by
      ext w; simp [eH, orderedEdgeEquivHyperEdge]
    have hne12 : e.val.1 ≠ e.val.2 := ne_of_lt e.property.1
    rw [h1, invCount_union_right (by simp [hne12])]
    have hnot1 : e.val.1 ∉ m.val.verts := fun h ↦
      Finset.disjoint_left.mp hdisj h (by rw [h1]; simp)
    have hnot2 : e.val.2 ∉ m.val.verts := fun h ↦
      Finset.disjoint_left.mp hdisj h (by rw [h1]; simp)
    have s1 := invCount_singleton_right hnot1
    have s2 := invCount_singleton_right hnot2
    omega
  rw [hlt_a, hlt_c, hlt_e]
  dsimp only [diffSignExp]; rw [ite_eq_left hev_eH]
  change (ltCount m.val.verts e.val.1 + (ltCount m.val.verts e.val.2 + 1) +
      (m.val.verts.card + evenLtCount m.val.edges eH) + q) % 2 =
    ((q + 1) + (m.val.verts.card + invCount m.val.verts eH.val + evenLtCount m.val.edges eH)) % 2
  omega

/-- The sign-conjugated equivalence between `MCCochain k (ofSimpleGraph G) q` and
`CochainIdx (V ⊕ₗ OrderedEdge G) q → k`. -/
private noncomputable def graphBridgeMod (q : ℕ) :
    MCCochain k (SimpleHypergraph.ofSimpleGraph G) q ≃ₗ[k]
      (LieCohomology.Compute.CochainIdx (V ⊕ₗ DaniMainkar.OrderedEdge G) q → k) := by
  let H := SimpleHypergraph.ofSimpleGraph G
  let _ : Fintype (MCCochainIdx H q) := by
    have _ := finite_mcCochainIdx_of_no_singleton H
      (fun e he ↦ by rw [SimpleHypergraph.ofSimpleGraph_isUniform G e he]) q
    exact Fintype.ofFinite _
  let eIdx := mcIdxEquivCochainIdx G q
  exact (Finsupp.linearEquivFunOnFinite k k (MCCochainIdx H q)).trans
    { toFun := fun g T ↦ (-1 : k) ^ q * g (eIdx.symm T)
      invFun := fun h m ↦ (-1 : k) ^ q * h (eIdx m)
      left_inv := fun g ↦ funext fun m ↦ by
        dsimp only; rw [eIdx.symm_apply_apply, ← mul_assoc, ← pow_add, ← two_mul,
          pow_mul]; norm_num
      right_inv := fun h ↦ funext fun T ↦ by
        dsimp only; rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
        simp [eIdx.apply_symm_apply]
      map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _
      map_smul' := fun r _ ↦ funext fun _ ↦ mul_left_comm _ r _ }

/-- If the Chevalley–Eilenberg matrix entry at `(W, eIdx m)` vanishes, then the image of the
Maurer–Cartan differential `mcDiffBasis m` under `graphBridgeMod` has zero `W`-coefficient. -/
private lemma graphBridgeMod_mcDiffBasis_apply_eq_zero {q : ℕ}
    (m : MCCochainIdx (SimpleHypergraph.ofSimpleGraph G) q)
    (W : LieCohomology.Compute.CochainIdx (V ⊕ₗ DaniMainkar.OrderedEdge G) (q + 1))
    (hne_mat : LieCohomology.Compute.ceDiffMatrix (DaniMainkar.Literature.dmStructConst k G) q W
      (mcIdxEquivCochainIdx G q m) = 0) :
    graphBridgeMod k G (q + 1) (mcDiffBasis k (SimpleHypergraph.ofSimpleGraph G) m) W = 0 := by
  classical
  let H := SimpleHypergraph.ofSimpleGraph G
  let eIdx (r : ℕ) := mcIdxEquivCochainIdx G r
  dsimp only [graphBridgeMod]; unfold mcDiffBasis
  rw [LinearEquiv.trans_apply, map_sum, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  dsimp only
  rw [Finset.sum_apply]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ⟨eH, heH⟩ _ ↦ ?_)
  dsimp only; split_ifs with hd
  · simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    have hne_idx : (⟨⟨m.val.verts ∪ eH.val, edgeDec m.val.edges eH,
        fun e' h ↦ le_trans (Nat.sub_le _ _) (m.val.even_le_one e' h)⟩,
        (deg_diff_step m.val eH heH hd).trans (congrArg (· + 1) m.property)⟩ :
        MCCochainIdx H (q + 1)) ≠ (eIdx (q + 1)).symm W := by
      intro hEq
      have hW_eq := congrArg (eIdx (q + 1)) hEq
      rw [(eIdx (q + 1)).apply_symm_apply] at hW_eq
      let e := (orderedEdgeEquivHyperEdge G).symm eH
      have he12 : eH.val = {e.val.1, e.val.2} := by
        have := congrArg Subtype.val ((orderedEdgeEquivHyperEdge G).apply_symm_apply eH)
        rw [← this]; rfl
      have hmat_nz : LieCohomology.Compute.ceDiffMatrix
          (DaniMainkar.Literature.dmStructConst k G) q W (eIdx q m) ≠ 0 := by
        refine (DaniMainkar.Literature.dmDiffMatrix_ne_zero_iff G q W (eIdx q m)).mpr
          ⟨e, ?_, ?_, ?_, fun x ↦ ?_⟩
        · rw [← hW_eq]; change toLex (Sum.inl e.val.1) ∈ (mcIdxToCochainIdx G (q + 1) _).val
          rw [mem_mcIdxToCochainIdx]; simp [he12]
        · rw [← hW_eq]; change toLex (Sum.inl e.val.2) ∈ (mcIdxToCochainIdx G (q + 1) _).val
          rw [mem_mcIdxToCochainIdx]; simp [he12]
        · change toLex (Sum.inr e) ∈ (mcIdxToCochainIdx G q m).val
          rw [mem_mcIdxToCochainIdx]; simpa [e] using heH
        · rw [← hW_eq]
          change (x ∈ (mcIdxToCochainIdx G (q + 1) _).val ∧
            x ≠ toLex (Sum.inl e.val.1) ∧ x ≠ toLex (Sum.inl e.val.2)) ↔
            (x ∈ (mcIdxToCochainIdx G q m).val ∧ x ≠ toLex (Sum.inr e))
          rw [mem_mcIdxToCochainIdx, mem_mcIdxToCochainIdx]
          cases hox : ofLex x with
          | inl w =>
            have hne_inr : x ≠ toLex (Sum.inr e) := fun h ↦ by
              rw [← toLex_ofLex x, hox] at h; cases congrArg ofLex h
            constructor
            · rintro ⟨hw, h1, h2⟩
              refine ⟨?_, hne_inr⟩
              have hw' : w ∈ m.val.verts ∪ eH.val := hw
              rw [he12] at hw'
              rcases Finset.mem_union.mp hw' with hvm | hve
              · exact hvm
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hve
                rcases hve with rfl | rfl
                · exact (h1 (by rw [← toLex_ofLex x, hox])).elim
                · exact (h2 (by rw [← toLex_ofLex x, hox])).elim
            · rintro ⟨hw, _⟩
              refine ⟨Finset.mem_union_left _ hw, fun h ↦ ?_, fun h ↦ ?_⟩
              · have : w = e.val.1 := Sum.inl.inj (by rw [← hox, h]; rfl)
                exact Finset.disjoint_left.mp hd hw (by rw [he12, this]; simp)
              · have : w = e.val.2 := Sum.inl.inj (by rw [← hox, h]; rfl)
                exact Finset.disjoint_left.mp hd hw (by rw [he12, this]; simp)
          | inr e' =>
            have hne1 : x ≠ toLex (Sum.inl e.val.1) := fun h ↦ by
              rw [← toLex_ofLex x, hox] at h; cases congrArg ofLex h
            have hne2 : x ≠ toLex (Sum.inl e.val.2) := fun h ↦ by
              rw [← toLex_ofLex x, hox] at h; cases congrArg ofLex h
            have hiff_e : orderedEdgeEquivHyperEdge G e' = eH ↔ e' = e := by
              constructor
              · intro h
                have h1 : (orderedEdgeEquivHyperEdge G).symm
                    (orderedEdgeEquivHyperEdge G e') = (orderedEdgeEquivHyperEdge G).symm eH :=
                  congrArg (fun z ↦ (orderedEdgeEquivHyperEdge G).symm z) h
                rwa [Equiv.symm_apply_apply] at h1
              · rintro rfl; exact (orderedEdgeEquivHyperEdge G).apply_symm_apply eH
            constructor
            · rintro ⟨he', _, _⟩
              dsimp only at he'
              rw [Finsupp.mem_support_iff, edgeDec_apply] at he'
              have hne' : e' ≠ e := fun h ↦ by
                have hEq : orderedEdgeEquivHyperEdge G e' = eH := hiff_e.mpr h
                have h2 := SimpleHypergraph.ofSimpleGraph_isUniform G eH.val eH.property
                have hle := m.val.even_le_one eH (by rw [h2]; exact ⟨1, rfl⟩)
                rw [hEq, Finsupp.single_eq_same] at he'; exact he' (by omega)
              refine ⟨Finsupp.mem_support_iff.mpr ?_, fun h ↦
                hne' (Sum.inr.inj (by rw [← hox, h]; rfl))⟩
              rwa [Finsupp.single_eq_of_ne (hiff_e.not.mpr hne'), Nat.sub_zero] at he'
            · rintro ⟨he', hne'⟩
              have hne_e : e' ≠ e := fun h ↦ hne' (by rw [← toLex_ofLex x, hox, h])
              refine ⟨Finsupp.mem_support_iff.mpr ?_, hne1, hne2⟩
              rw [edgeDec_apply, Finsupp.single_eq_of_ne (hiff_e.not.mpr hne_e), Nat.sub_zero]
              exact Finsupp.mem_support_iff.mp he'
      exact hmat_nz hne_mat
    simp only [Finsupp.linearEquivFunOnFinite_apply]
    rw [Finsupp.single_eq_of_ne hne_idx.symm, mul_zero]
  · simp

/-- Intertwining lemma between `dmDiffMatrix` and `mcDiff` via `graphBridgeMod`. -/
private lemma graphBridgeMod_comm (q : ℕ)
    (x : MCCochain k (SimpleHypergraph.ofSimpleGraph G) q) :
    (LieCohomology.Compute.ceDiffMatrix (DaniMainkar.Literature.dmStructConst k G) q).mulVecLin
      (graphBridgeMod k G q x) =
      graphBridgeMod k G (q + 1) (mcDiff k (SimpleHypergraph.ofSimpleGraph G) q x) := by
  classical
  let H := SimpleHypergraph.ofSimpleGraph G
  let eIdx (r : ℕ) := mcIdxEquivCochainIdx G r
  refine LinearMap.congr_fun
    (Finsupp.lhom_ext' fun m ↦ LinearMap.ext fun c ↦ funext fun W ↦ ?_ :
      (LieCohomology.Compute.ceDiffMatrix
          (DaniMainkar.Literature.dmStructConst k G) q).mulVecLin.comp
        (graphBridgeMod k G q).toLinearMap =
      (graphBridgeMod k G (q + 1)).toLinearMap.comp (mcDiff k H q)) x
  change ((LieCohomology.Compute.ceDiffMatrix (DaniMainkar.Literature.dmStructConst k G) q).mulVec
    (graphBridgeMod k G q (Finsupp.single m c))) W =
    graphBridgeMod k G (q + 1) (mcDiff k H q (Finsupp.single m c)) W
  have hL : ((LieCohomology.Compute.ceDiffMatrix
        (DaniMainkar.Literature.dmStructConst k G) q).mulVec
      (graphBridgeMod k G q (Finsupp.single m c))) W =
      LieCohomology.Compute.ceDiffMatrix (DaniMainkar.Literature.dmStructConst k G) q W
        (eIdx q m) * ((-1 : k) ^ q * c) := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (eIdx q m)]
    · simp [graphBridgeMod, eIdx]
    · intro U _ hne
      have : (eIdx q).symm U ≠ m := fun h ↦ hne (by rw [← h, (eIdx q).apply_symm_apply])
      simp [graphBridgeMod, eIdx, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, mcDiff_single, map_smul, Pi.smul_apply, smul_eq_mul,
    show c * graphBridgeMod k G (q + 1) (mcDiffBasis k H m) W =
      graphBridgeMod k G (q + 1) (mcDiffBasis k H m) W * c by ring,
    show LieCohomology.Compute.ceDiffMatrix (DaniMainkar.Literature.dmStructConst k G) q W
        (eIdx q m) * ((-1 : k) ^ q * c) =
      (LieCohomology.Compute.ceDiffMatrix (DaniMainkar.Literature.dmStructConst k G) q W
        (eIdx q m) * (-1 : k) ^ q) * c by ring]
  congr 1
  by_cases hne_mat : LieCohomology.Compute.ceDiffMatrix
      (DaniMainkar.Literature.dmStructConst k G) q W (eIdx q m) ≠ 0
  · obtain ⟨e, haW, hcW, heU, hrest⟩ :=
      (DaniMainkar.Literature.dmDiffMatrix_ne_zero_iff G q W (eIdx q m)).mp hne_mat
    let eH : H.Edge := orderedEdgeEquivHyperEdge G e
    have he_supp : eH ∈ m.val.edges.support := by
      have hm := heU; change toLex (Sum.inr e) ∈ (mcIdxToCochainIdx G q m).val at hm
      rw [mem_mcIdxToCochainIdx] at hm; simpa [eH] using hm
    have hdisj : Disjoint m.val.verts eH.val := Finset.disjoint_left.mpr fun w hwm hwe ↦ by
      have hmU : toLex (Sum.inl w) ∈ (eIdx q m).val := by
        change toLex (Sum.inl w) ∈ (mcIdxToCochainIdx G q m).val
        rw [mem_mcIdxToCochainIdx]; simpa using hwm
      have hmemW := (hrest (toLex (Sum.inl w))).mpr ⟨hmU, fun h ↦ by cases congrArg ofLex h⟩
      have hwe' : w = e.val.1 ∨ w = e.val.2 := by simpa [eH, orderedEdgeEquivHyperEdge] using hwe
      rcases hwe' with rfl | rfl
      · exact hmemW.2.1 rfl
      · exact hmemW.2.2 rfl
    have hW_eq : (eIdx (q + 1)).symm W =
        ⟨⟨m.val.verts ∪ eH.val, edgeDec m.val.edges eH,
          fun e' h ↦ le_trans (Nat.sub_le _ _) (m.val.even_le_one e' h)⟩,
          (deg_diff_step m.val eH he_supp hdisj).trans (congrArg (· + 1) m.property)⟩ := by
      apply (eIdx (q + 1)).injective; rw [(eIdx (q + 1)).apply_symm_apply]
      apply Subtype.ext; ext x
      by_cases hxa : x = toLex (Sum.inl e.val.1)
      · subst hxa; change _ ∈ W.val ↔ toLex (Sum.inl e.val.1) ∈ (mcIdxToCochainIdx G (q + 1) _).val
        rw [mem_mcIdxToCochainIdx]; simp [haW, eH, orderedEdgeEquivHyperEdge]
      · by_cases hxc : x = toLex (Sum.inl e.val.2)
        · subst hxc
          change _ ∈ W.val ↔ toLex (Sum.inl e.val.2) ∈ (mcIdxToCochainIdx G (q + 1) _).val
          rw [mem_mcIdxToCochainIdx]; simp [hcW, eH, orderedEdgeEquivHyperEdge]
        · have h1 := hrest x
          simp only [hxa, hxc, ne_eq, not_false_eq_true, and_true] at h1
          rw [h1]
          change (x ∈ (mcIdxToCochainIdx G q m).val ∧ x ≠ toLex (Sum.inr e)) ↔
            x ∈ (mcIdxToCochainIdx G (q + 1) _).val
          rw [mem_mcIdxToCochainIdx, mem_mcIdxToCochainIdx]
          cases hox : ofLex x with
          | inl w =>
            have hw1 : w ≠ e.val.1 := fun h ↦ hxa (by rw [← toLex_ofLex x, hox, h])
            have hw2 : w ≠ e.val.2 := fun h ↦ hxc (by rw [← toLex_ofLex x, hox, h])
            simp [eH, orderedEdgeEquivHyperEdge, hw1, hw2,
              show x ≠ toLex (Sum.inr e) from fun h ↦ by
                rw [← toLex_ofLex x, hox] at h; cases congrArg ofLex h]
          | inr e' =>
            by_cases hEq : e' = e
            · subst hEq
              have h2 := SimpleHypergraph.ofSimpleGraph_isUniform G eH.val eH.property
              have hle := m.val.even_le_one eH (by rw [h2]; exact ⟨1, rfl⟩)
              simp [eH, ← hox, toLex_ofLex, edgeDec_apply,
                show m.val.edges eH - 1 = 0 by omega]
            · have hneH : orderedEdgeEquivHyperEdge G e' ≠ eH :=
                (orderedEdgeEquivHyperEdge G).injective.ne hEq
              have hne_x : x ≠ toLex (Sum.inr e) := fun h ↦
                hEq (Sum.inr.inj (by rw [← hox, h]; rfl))
              simp [hne_x, edgeDec_apply, Finsupp.single_eq_of_ne hneH]
    rw [DaniMainkar.Literature.dmDiffMatrix_apply_eq (k := k) G q W (eIdx q m) e haW hcW heU hrest]
    have hrhs_val : graphBridgeMod k G (q + 1) (mcDiffBasis k H m) W =
        (-1 : k) ^ (q + 1) * (-1 : k) ^ diffSignExp m.val eH := by
      dsimp only [graphBridgeMod]; unfold mcDiffBasis
      rw [LinearEquiv.trans_apply, map_sum, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      dsimp only
      rw [Finset.sum_apply]
      simp only [Finsupp.linearEquivFunOnFinite_apply]
      have hsum : (∑ x ∈ m.val.edges.support.attach,
          if h : Disjoint m.val.verts x.val.val then
            (m.val.edges x.val : k) • (-1 : k) ^ diffSignExp m.val x.val •
              (Finsupp.single (⟨⟨m.val.verts ∪ x.val.val, edgeDec m.val.edges x.val,
                fun e' h' ↦ le_trans (by rw [edgeDec_apply]; exact Nat.sub_le _ _)
                  (m.val.even_le_one e' h')⟩,
                (deg_diff_step m.val x.val x.property h).trans
                  (congrArg (· + 1) m.property)⟩ : MCCochainIdx H (q + 1)) (1 : k))
          else 0) ((eIdx (q + 1)).symm W) = (-1 : k) ^ diffSignExp m.val eH := by
        rw [sum_apply, Finset.sum_eq_single ⟨eH, he_supp⟩]
        · rw [dite_eq_left hdisj, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
          have hme1 : m.val.edges eH = 1 := by
            have h2 := SimpleHypergraph.ofSimpleGraph_isUniform G eH.val eH.property
            have hle := m.val.even_le_one eH (by rw [h2]; exact ⟨1, rfl⟩)
            have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he_supp)
            omega
          rw [hme1, Nat.cast_one, one_mul]
          simp [hW_eq]
        · intro ⟨e', he'⟩ _ hne
          have hne' : e' ≠ eH := fun h ↦ hne (Subtype.ext h)
          dsimp only; split_ifs with hd'
          · rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
            have hne_idx : (⟨⟨m.val.verts ∪ e'.val, edgeDec m.val.edges e',
                fun e'' h'' ↦ le_trans (by rw [edgeDec_apply]; exact Nat.sub_le _ _)
                  (m.val.even_le_one e'' h'')⟩,
                (deg_diff_step m.val e' he' hd').trans
                  (congrArg (· + 1) m.property)⟩ : MCCochainIdx H (q + 1)) ≠
                (eIdx (q + 1)).symm W := by
              rw [hW_eq]; intro hEq
              have hmu := congrArg (fun z : MCCochainIdx H (q + 1) ↦ z.val.edges e') hEq
              have h2 := SimpleHypergraph.ofSimpleGraph_isUniform G e'.val e'.property
              have hle := m.val.even_le_one e' (by rw [h2]; exact ⟨1, rfl⟩)
              have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he')
              simp only [edgeDec_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne hne', Nat.sub_zero] at hmu
              omega
            rw [Finsupp.single_eq_of_ne hne_idx.symm, mul_zero, mul_zero]
          · rfl
        · intro h; exact absurd (Finset.mem_attach _ ⟨eH, he_supp⟩) h
      have hlhs_eq : ∑ c ∈ m.val.edges.support.attach,
          (if hdisj : Disjoint m.val.verts c.val.val then
            ((m.val.edges c.val : k) * (-1 : k) ^ diffSignExp m.val c.val) •
              Finsupp.single (⟨⟨m.val.verts ∪ c.val.val, edgeDec m.val.edges c.val,
                fun e' h' ↦ le_trans (by rw [edgeDec_apply]; exact Nat.sub_le _ _)
                  (m.val.even_le_one e' h')⟩,
                (deg_diff_step m.val c.val c.property hdisj).trans
                  (congrArg (· + 1) m.property)⟩ : MCCochainIdx H (q + 1)) (1 : k)
          else 0) ((eIdx (q + 1)).symm W) =
        (∑ x ∈ m.val.edges.support.attach,
          if h : Disjoint m.val.verts x.val.val then
            (m.val.edges x.val : k) • (-1 : k) ^ diffSignExp m.val x.val •
              Finsupp.single (⟨⟨m.val.verts ∪ x.val.val, edgeDec m.val.edges x.val,
                fun e' h' ↦ le_trans (by rw [edgeDec_apply]; exact Nat.sub_le _ _)
                  (m.val.even_le_one e' h')⟩,
                (deg_diff_step m.val x.val x.property h).trans
                  (congrArg (· + 1) m.property)⟩ : MCCochainIdx H (q + 1)) (1 : k)
          else 0) ((eIdx (q + 1)).symm W) := by
        rw [sum_apply]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        split_ifs with hd
        · rw [smul_smul]
        · rfl
      exact congrArg ((-1 : k) ^ (q + 1) * ·) (hlhs_eq.trans hsum)
    rw [hrhs_val, ← pow_add, ← pow_add]
    have hpar := graphBridge_sign_parity G m W e haW hcW heU hrest hdisj he_supp hW_eq
    have hpow_mod : ∀ a b : ℕ, a % 2 = b % 2 → (-1 : k) ^ a = (-1 : k) ^ b := fun a b h ↦ by
      rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h, pow_add, pow_add,
        pow_mul, pow_mul]; norm_num
    exact hpow_mod _ _ hpar
  · push Not at hne_mat; rw [hne_mat, zero_mul]
    exact (graphBridgeMod_mcDiffBasis_apply_eq_zero k G m W hne_mat).symm

/-- Extract quotient `finrank` equality from an ambient linear equivalence identifying submodules,
preventing `whnf` from unfolding the underlying equivalence. -/
private lemma quotient_finrank_eq_of_equiv {k : Type u} [Field k] {M N : Type u}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    {Z₁ : Submodule k M} {B₁ : Submodule k M} {Z₂ : Submodule k N} {B₂ : Submodule k N}
    (eZ : Z₁ ≃ₗ[k] Z₂)
    (hB : (B₁.comap Z₁.subtype).map eZ.toLinearMap = B₂.comap Z₂.subtype) :
    Module.finrank k (Z₁ ⧸ B₁.comap Z₁.subtype) =
      Module.finrank k (Z₂ ⧸ B₂.comap Z₂.subtype) := by
  let q₁ := B₁.comap Z₁.subtype
  let q₂ := B₂.comap Z₂.subtype
  have h1 : ∀ x ∈ q₁, eZ x ∈ q₂ := fun x hx ↦ (SetLike.ext_iff.mp hB (eZ x)).mp ⟨x, hx, rfl⟩
  have h2 : ∀ y ∈ q₂, eZ.symm y ∈ q₁ := fun y hy ↦ by
    obtain ⟨x, hx, hxy⟩ := (SetLike.ext_iff.mp hB y).mpr hy
    rw [← hxy]; change eZ.symm (eZ x) ∈ q₁; rw [LinearEquiv.symm_apply_apply]; exact hx
  let fwd := q₁.liftQ (q₂.mkQ.comp eZ.toLinearMap) fun x hx ↦
    (Submodule.Quotient.mk_eq_zero q₂).mpr (h1 x hx)
  let bwd := q₂.liftQ (q₁.mkQ.comp eZ.symm.toLinearMap) fun y hy ↦
    (Submodule.Quotient.mk_eq_zero q₁).mpr (h2 y hy)
  exact (LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun w ↦ Submodule.Quotient.induction_on _ w fun y ↦ by
      change Submodule.Quotient.mk (eZ (eZ.symm y)) = Submodule.Quotient.mk y; simp)
    (LinearMap.ext fun w ↦ Submodule.Quotient.induction_on _ w fun x ↦ by
      change Submodule.Quotient.mk (eZ.symm (eZ x)) = Submodule.Quotient.mk x; simp)).finrank_eq

/-- For simple graphs `G`, `hyperBetti k (ofSimpleGraph G) p` equals the Chevalley–Eilenberg Betti
number `DaniMainkar.bettiNumber k G p` over every field `k`. -/
theorem hyperBetti_ofSimpleGraph_eq_bettiNumber (p : ℕ) :
    hyperBetti k (SimpleHypergraph.ofSimpleGraph G) p = DaniMainkar.bettiNumber k G p := by
  classical
  let H := SimpleHypergraph.ofSimpleGraph G
  let L := DaniMainkar k G
  let b := (DaniMainkar.basis k G).reindex toLex
  let dMat (r : ℕ) :=
    (LieCohomology.Compute.ceDiffMatrix (DaniMainkar.Literature.dmStructConst k G) r).mulVecLin
  let cb (r : ℕ) := (LieCohomology.Compute.cochainBasis b r).equivFun
  have hd_comm : ∀ (r : ℕ) (x : LieModule.Cohomology.cochain k L (TrivialLieModule k L k) r),
      cb (r + 1) (LieModule.Cohomology.ceDifferential k L (TrivialLieModule k L k) r x) =
        dMat r (cb r x) := fun r x ↦ by
    have h := LieCohomology.Compute.ceDiffMatrix_toLin_eq b
      (DaniMainkar.Literature.dmStructConst k G)
      (DaniMainkar.Literature.dmStructConst_spec k G) r
    have hx := congrArg (cb (r + 1)) (LinearMap.congr_fun h x)
    ext T
    have hT := congrFun hx T
    rw [← hT]
    simp only [cb, dMat, Matrix.toLin_apply, LieCohomology.Compute.cochainBasis,
      Module.Basis.equivFun_apply, map_sum, map_smul, Finset.sum_apply,
      Module.Basis.repr_self, Matrix.mulVecLin_apply]
    simp [Finsupp.single_apply]
  let eZ : mcCocycles k H p ≃ₗ[k]
      LieModule.Cohomology.ceCocycles k L (TrivialLieModule k L k) p :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨(cb p).symm (graphBridgeMod k G p x), by
        change LieModule.Cohomology.ceDifferential k L (TrivialLieModule k L k) p _ = 0
        apply (cb (p + 1)).injective
        rw [hd_comm, (cb p).apply_symm_apply, graphBridgeMod_comm k G p x,
          show mcDiff k H p x = 0 from hx, map_zero, map_zero]⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨(graphBridgeMod k G p).symm (cb p y), by
        change mcDiff k H p _ = 0
        apply (graphBridgeMod k G (p + 1)).injective
        rw [← graphBridgeMod_comm k G p, (graphBridgeMod k G p).apply_symm_apply, ← hd_comm p y,
          show LieModule.Cohomology.ceDifferential k L (TrivialLieModule k L k) p y = 0 from hy,
          map_zero, map_zero]⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp)
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  have hB_eq : ((mcCoboundaries k H p).comap (mcCocycles k H p).subtype).map eZ.toLinearMap =
      (LieModule.Cohomology.ceCoboundaries k L (TrivialLieModule k L k) p).comap
        (LieModule.Cohomology.ceCocycles k L (TrivialLieModule k L k) p).subtype := by
    ext ⟨y, hy⟩; simp only [Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_toLinearMap]
    cases p with
    | zero =>
      constructor
      · rintro ⟨⟨x, _⟩, hx, heq⟩
        have hx0 : x = 0 := hx
        have hyeq : y = (cb 0).symm (graphBridgeMod k G 0 x) :=
          (congrArg Subtype.val heq).symm
        change y ∈ ⊥; rw [hyeq, hx0, map_zero, map_zero]; rfl
      · intro hy0
        refine ⟨⟨0, by simp⟩, rfl, Subtype.ext ?_⟩
        change (cb 0).symm (graphBridgeMod k G 0 0) = y; simp [show y = 0 from hy0]
    | succ r =>
      constructor
      · rintro ⟨⟨x, _⟩, ⟨u, rfl⟩, heq⟩
        refine ⟨(cb r).symm (graphBridgeMod k G r u), ?_⟩
        apply (cb (r + 1)).injective
        rw [hd_comm, (cb r).apply_symm_apply, graphBridgeMod_comm k G r u]
        have hyeq : y = (cb (r + 1)).symm (graphBridgeMod k G (r + 1) (mcDiff k H r u)) :=
          (congrArg Subtype.val heq).symm
        change graphBridgeMod k G (r + 1) (mcDiff k H r u) = cb (r + 1) y
        rw [hyeq, (cb (r + 1)).apply_symm_apply]
      · rintro ⟨v, rfl⟩
        refine ⟨⟨mcDiff k H r ((graphBridgeMod k G r).symm (cb r v)), by
          change (mcDiff k H (r + 1)).comp (mcDiff k H r) _ = 0
          rw [mcDiff_comp_mcDiff]; rfl⟩, ⟨(graphBridgeMod k G r).symm (cb r v), rfl⟩,
          Subtype.ext ?_⟩
        apply (cb (r + 1)).injective
        change cb (r + 1) ((cb (r + 1)).symm (graphBridgeMod k G (r + 1) (mcDiff k H r _))) = _
        rw [(cb (r + 1)).apply_symm_apply, ← graphBridgeMod_comm k G r,
          (graphBridgeMod k G r).apply_symm_apply, hd_comm r v]
  unfold hyperBetti HyperCohomology DaniMainkar.bettiNumber
  have _ : Module.Finite k L := Module.Finite.of_basis (DaniMainkar.basis k G)
  have heq1 := quotient_finrank_eq_of_equiv eZ hB_eq
  have heq2 := LieModule.Cohomology.ceCohomologyEquivQuotient k L (TrivialLieModule k L k) p
  exact heq1.trans (LinearEquiv.finrank_eq heq2).symm

end SimpleGraphCohomologyBridge

end Hypergraph
