/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.Hypergraph.ExactSeq
public import LieCohomology.Hypergraph.MaurerCartanOps

/-!
# Hypergraph cohomology via vertex deletion (Aldi–Bevins 2024, §4)

Connects the abstract deleted-vertex exact sequence (`ExactSeq.lean`) to the Maurer–Cartan
complex of a finite simple hypergraph `G` via `mcMulVert`, `mcContractVert`, and
`mcMulSingletonEdge` (`MaurerCartanOps.lean`).

Proves:
1. `hyperDeletedData` and `hyperSingletonData`: instantiations of Lemma 13(1)–(2) (Example 15).
2. `hyperCohomologyEquivOfSingletonEdge`: when `{v} ∈ G.edges` over `[CharZero k]`,
   `H^p(L(G))` is isomorphic to the finite product of `H^{p - deg(μ')}(L(G \ v))` over all valid
   incident-edge multisets `μ'` of cardinality `≥ 2` and degree `≤ p`.
3. **Theorem 16** (`hyperCohomology_finite`): `H^p(L(G))` is finite-dimensional for all `p`.
4. **Proposition 20** (`hyperBetti_zero_of_no_singleton`, `hyperBetti_zero`): `b_0(G) = 1`.
5. **Example 22** (`hyperBetti_delete_isolated_singleton`): deleting an isolated 1-edge preserves
   all `L_∞`-Betti numbers.
6. **Proposition 27** (`hyperBetti_one_add_card_oneEdges`):
   `b_1(G) + |E_1(G)| = |V(G)| + |{ e ∈ E_2(G) | ∃ w ∈ e, {w} ∈ E_1(G) }|`.
-/

@[expose] public section

universe u

namespace Hypergraph

open DaniMainkarHypergraph

section VertexDeletionComplex

variable (k : Type u) [Field k] {V : Type u} [LinearOrder V] (G : SimpleHypergraph V)

/-- Instantiation of `GradedDeletedData` for vertex deletion at `v ∈ V` (Example 15). -/
noncomputable abbrev hyperDeletedData (v : V) : GradedDeletedData.{u, u} k where
  C := fun n ↦ MCCochain k G n
  d := fun n ↦ mcDiff k G n
  Δ := fun n ↦ mcMulVert k G v n
  θ := fun n ↦ mcContractVert k G v n
  dCompD := fun n ↦ mcDiff_comp_mcDiff k G n
  ΔCompΔ := fun n ↦ mcMulVert_comp_mcMulVert k G v n
  dCompΔ := fun n ↦ mcDiff_comp_mcMulVert_add k G v n
  θΔZero := mcContractVert_comp_mcMulVert_zero k G v
  θΔSucc := fun n ↦ mcContractVert_comp_mcMulVert_add k G v n
  θCompθ := fun n ↦ mcContractVert_comp_mcContractVert k G v n

/-- Instantiation of `GradedSingletonData` when `{v} ∈ G.edges` (Example 15, part 2). -/
noncomputable def hyperSingletonData (v : V) (hv : ({v} : Finset V) ∈ G.edges) :
    GradedSingletonData.{u, u} k where
  toGradedDeletedData := hyperDeletedData k G v
  φ := fun n ↦ mcMulSingletonEdge k G v hv n
  ΔEqComm := fun n ↦ mcDiff_comp_mcMulSingletonEdge_sub k G v hv n
  θCompφ := fun n ↦ mcContractVert_comp_mcMulSingletonEdge k G v hv n
  ΔCompφ := fun n ↦ mcMulVert_comp_mcMulSingletonEdge k G v hv n

end VertexDeletionComplex

section IncidentEdges

variable {V : Type u} [LinearOrder V] (G : SimpleHypergraph V) (v : V)

/-- Edges of `G` containing `v` of cardinality at least `2`. -/
abbrev IncEdgeGe2 : Type u := { e : G.Edge // v ∈ e.val ∧ 2 ≤ e.val.card }

/-- Valid multisets of incident edges of cardinality `≥ 2` (even edges have multiplicity `≤ 1`). -/
abbrev ValidIncEdgesGe2 : Type u :=
  { μ : IncEdgeGe2 G v →₀ ℕ // ∀ e : IncEdgeGe2 G v, Even e.val.val.card → μ e ≤ 1 }

/-- Total cohomological degree `∑ e, μ e * (|e| - 1)` of an incident-edge multiset. -/
noncomputable def incDegGe2 (μ : IncEdgeGe2 G v →₀ ℕ) : ℕ :=
  μ.sum fun e c ↦ c * (e.val.val.card - 1)

/-- Finite index type of valid incident-edge multisets of cardinality `≥ 2` and degree `≤ p`. -/
abbrev IncIdx (p : ℕ) : Type u :=
  { μ : ValidIncEdgesGe2 G v // incDegGe2 G v μ.val ≤ p }

/-- `IncIdx G v p` is finite whenever `V` is finite. -/
instance instFiniteIncIdx [Finite V] (p : ℕ) : Finite (IncIdx G v p) := by
  have _ : Finite (IncEdgeGe2 G v) := by
    have _ : Finite (Finset V) := inferInstance
    have _ : Finite G.Edge := Subtype.finite
    exact Subtype.finite
  let f : IncIdx G v p → (IncEdgeGe2 G v → Fin (p + 1)) := fun μ e ↦
    ⟨μ.val.val e, by
      have hle : μ.val.val e * (e.val.val.card - 1) ≤ incDegGe2 G v μ.val.val := by
        unfold incDegGe2 Finsupp.sum
        by_cases hm : e ∈ μ.val.val.support
        · exact Finset.single_le_sum (f := fun x ↦ μ.val.val x * (x.val.val.card - 1))
            (fun _ _ ↦ Nat.zero_le _) hm
        · rw [Finsupp.notMem_support_iff.mp hm, zero_mul]; exact Nat.zero_le _
      have hcard : 1 ≤ e.val.val.card - 1 := by have := e.property.2; omega
      have hμ : μ.val.val e ≤ μ.val.val e * (e.val.val.card - 1) :=
        Nat.le_mul_of_pos_right _ hcard
      have := μ.property; omega⟩
  refine Finite.of_injective f fun a b h ↦ Subtype.ext (Subtype.ext ?_)
  ext e; exact congrArg Fin.val (congrFun h e)

/-- Canonical `Fintype` instance on `IncIdx G v p`. -/
noncomputable instance instFintypeIncIdx [Fintype V] (p : ℕ) : Fintype (IncIdx G v p) :=
  Fintype.ofFinite _

/-- Number of crossing pairs `(e_v, e_del)` of even-card edges with `edgeLt e_v e_del`. -/
noncomputable def crossCount (μDel : (G.deleteVertex v).Edge →₀ ℕ)
    (μV : IncEdgeGe2 G v →₀ ℕ) : ℕ := by
  classical
  exact (μDel.support ×ˢ μV.support).filter (fun p ↦
    Even p.1.val.card ∧ Even p.2.val.val.card ∧
      edgeLt p.2.val.val (p.1.val.map ⟨Subtype.val, Subtype.val_injective⟩)) |>.card

/-- Count of even-card incident edges `e_v ∈ μV.support` strictly less than `eDel`. -/
noncomputable def crossLt (μV : IncEdgeGe2 G v →₀ ℕ)
    (eDel : (G.deleteVertex v).Edge) : ℕ := by
  classical
  exact (μV.support.filter fun eV ↦
    Even eV.val.val.card ∧
      edgeLt eV.val.val (eDel.val.map ⟨Subtype.val, Subtype.val_injective⟩)).card

/-- Version of `crossCount_erase_even` taking `h1 : μDel eDel = 1` explicitly. -/
lemma crossCount_eq_erase_add_crossLt (μDel : (G.deleteVertex v).Edge →₀ ℕ)
    (μV : IncEdgeGe2 G v →₀ ℕ) (eDel : (G.deleteVertex v).Edge)
    (he : eDel ∈ μDel.support) (hev : Even eDel.val.card) (h1 : μDel eDel = 1) :
    crossCount G v μDel μV =
      crossCount G v (edgeDec μDel eDel) μV + crossLt G v μV eDel := by
  classical
  unfold crossCount crossLt
  have hsupp : (edgeDec μDel eDel).support = μDel.support.erase eDel := by
    ext e; simp only [Finsupp.mem_support_iff, edgeDec_apply, Finset.mem_erase]
    by_cases heq : e = eDel
    · subst heq; simp [h1]
    · simp [Finsupp.single_eq_of_ne heq, heq]
  rw [hsupp]
  let pred : (G.deleteVertex v).Edge × IncEdgeGe2 G v → Prop := fun p ↦
    Even p.1.val.card ∧ Even p.2.val.val.card ∧
      edgeLt p.2.val.val (p.1.val.map ⟨Subtype.val, Subtype.val_injective⟩)
  let A := (μDel.support ×ˢ μV.support).filter pred
  let B := ((μDel.support.erase eDel) ×ˢ μV.support).filter pred
  let C := (μV.support.filter fun eV ↦
    Even eV.val.val.card ∧
      edgeLt eV.val.val (eDel.val.map ⟨Subtype.val, Subtype.val_injective⟩)).map
    ⟨fun eV ↦ (eDel, eV), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hEq : A = B ∪ C := by
    ext ⟨e₁, e₂⟩
    simp only [A, B, C, Finset.mem_filter, Finset.mem_product, Finset.mem_union,
      Finset.mem_erase, Finset.mem_map]
    constructor
    · rintro ⟨⟨h1s, h2s⟩, hp⟩
      by_cases hEqe : e₁ = eDel
      · subst hEqe; right; exact ⟨e₂, ⟨h2s, hp.2⟩, rfl⟩
      · left; exact ⟨⟨⟨hEqe, h1s⟩, h2s⟩, hp⟩
    · rintro (⟨⟨⟨_, h1s⟩, h2s⟩, hp⟩ | ⟨eV, ⟨h2s, hp2⟩, hpair⟩)
      · exact ⟨⟨h1s, h2s⟩, hp⟩
      · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        exact ⟨⟨he, h2s⟩, ⟨hev, hp2⟩⟩
  have hdisj : Disjoint B C := Finset.disjoint_left.mpr fun ⟨e₁, e₂⟩ hb hc ↦ by
    simp only [B, C, Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
      Finset.mem_map] at hb hc
    obtain ⟨_, _, hp⟩ := hc
    exact hb.1.1.1 (Prod.mk.inj hp).1.symm
  have hcard := congrArg Finset.card hEq
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map] at hcard
  exact hcard

/-- Embed an edge of `G.deleteVertex v` into `G.Edge`. -/
def embedDelEdge (e : (G.deleteVertex v).Edge) : G.Edge :=
  ⟨e.val.map ⟨Subtype.val, Subtype.val_injective⟩,
    (SimpleHypergraph.mem_deleteVertex_edges_iff G v e.val).mp e.property⟩

omit [LinearOrder V] in
lemma embedDelEdge_injective : Function.Injective (embedDelEdge G v) := fun a b h ↦ by
  apply Subtype.ext; ext x
  have hmem := congrArg (fun z : G.Edge ↦ x.val ∈ z.val) h
  simpa [embedDelEdge] using hmem

omit [LinearOrder V] in
lemma v_notMem_embedDelEdge (e : (G.deleteVertex v).Edge) : v ∉ (embedDelEdge G v e).val := by
  simp only [embedDelEdge, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
  intro x _ hx; exact x.property hx

omit [LinearOrder V] in
lemma edge_ne_embedDelEdge (eV : IncEdgeGe2 G v) (eD : (G.deleteVertex v).Edge) :
    eV.val ≠ embedDelEdge G v eD := fun h ↦
  v_notMem_embedDelEdge G v eD (h ▸ eV.property.1)

/-- Recover an edge of `G.deleteVertex v` from an edge `e` of `G` with `v ∉ e.val`. -/
noncomputable def preimageDelEdge (e : G.Edge) (hv : v ∉ e.val) : (G.deleteVertex v).Edge :=
  ⟨e.val.preimage (Subtype.val : { u : V // u ≠ v } → V) Subtype.val_injective.injOn, by
    rw [SimpleHypergraph.mem_deleteVertex_edges_iff]
    have hEq : (e.val.preimage (Subtype.val : { u : V // u ≠ v } → V)
          Subtype.val_injective.injOn).map ⟨Subtype.val, Subtype.val_injective⟩ = e.val := by
      ext u; simp only [Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨x, hx, hxu⟩ ↦ hxu ▸ hx,
        fun hu ↦ ⟨⟨u, fun hEq ↦ hv (hEq ▸ hu)⟩, hu, rfl⟩⟩
    rw [hEq]; exact e.property⟩

omit [LinearOrder V] in
lemma embedDelEdge_preimageDelEdge (e : G.Edge) (hv : v ∉ e.val) :
    embedDelEdge G v (preimageDelEdge G v e hv) = e := by
  apply Subtype.ext; ext u
  simp only [embedDelEdge, preimageDelEdge, Finset.mem_map, Finset.mem_preimage,
    Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨x, hx, hxu⟩ ↦ hxu ▸ hx,
    fun hu ↦ ⟨⟨u, fun hEq ↦ hv (hEq ▸ hu)⟩, hu, rfl⟩⟩

omit [LinearOrder V] in
lemma preimageDelEdge_card (e : G.Edge) (hv : v ∉ e.val) :
    (preimageDelEdge G v e hv).val.card = e.val.card := by
  have h := congrArg (fun z : G.Edge ↦ z.val.card) (embedDelEdge_preimageDelEdge G v e hv)
  simpa [embedDelEdge] using h

/-- Monomial gluing map: combine `(r, μ', mDel)` into a monomial of `G` avoiding vertex `v`. -/
noncomputable def glueMonomial (r : ℕ) (_hvOpt : r = 0 ∨ ({v} : Finset V) ∈ G.edges)
    {p : ℕ} (μ' : IncIdx G v p)
    (mDel : MCCochainIdx (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val)) :
    { m : MCCochainIdx G p // v ∉ m.val.verts } := by
  classical
  let sV : Finset V := mDel.val.verts.map ⟨Subtype.val, Subtype.val_injective⟩
  let fDel : G.Edge →₀ ℕ := mDel.val.edges.mapDomain (embedDelEdge G v)
  let fInc : G.Edge →₀ ℕ := μ'.val.val.mapDomain Subtype.val
  let fSing : G.Edge →₀ ℕ :=
    if h : ({v} : Finset V) ∈ G.edges then Finsupp.single ⟨{v}, h⟩ r else 0
  let edgesAll : G.Edge →₀ ℕ := fDel + fInc + fSing
  have hfDel_apply : ∀ e : G.Edge, fDel e =
      if h : v ∉ e.val then mDel.val.edges (preimageDelEdge G v e h) else 0 := fun e ↦ by
    dsimp only [fDel]
    by_cases h : v ∉ e.val
    · rw [dite_eq_left h]
      let eD := preimageDelEdge G v e h
      have hEmb : embedDelEdge G v eD = e := embedDelEdge_preimageDelEdge G v e h
      calc (mDel.val.edges.mapDomain (embedDelEdge G v)) e
          = (mDel.val.edges.mapDomain (embedDelEdge G v)) (embedDelEdge G v eD) := by rw [hEmb]
        _ = mDel.val.edges eD :=
          Finsupp.mapDomain_apply_of_injective (embedDelEdge_injective G v) _ _
    · rw [dite_eq_right h]
      exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨eD, heD⟩ ↦
        h (heD ▸ v_notMem_embedDelEdge G v eD)
  have hfInc_apply : ∀ e : G.Edge, fInc e =
      if h : v ∈ e.val ∧ 2 ≤ e.val.card then μ'.val.val ⟨e, h⟩ else 0 := fun e ↦ by
    dsimp only [fInc]
    by_cases h : v ∈ e.val ∧ 2 ≤ e.val.card
    · rw [dite_eq_left h]
      exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective μ'.val.val ⟨e, h⟩
    · rw [dite_eq_right h]
      exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨eV, heV⟩ ↦ h (heV ▸ eV.property)
  have hev : ∀ e : G.Edge, Even e.val.card → edgesAll e ≤ 1 := fun e hev ↦ by
    dsimp only [edgesAll]
    simp only [add_apply, hfDel_apply, hfInc_apply]
    have hs0 : fSing e = 0 := by
      dsimp only [fSing]; split_ifs with hv
      · refine Finsupp.single_eq_of_ne fun hEq ↦ ?_
        have h1 : e.val.card = 1 := by rw [hEq]; simp
        rw [h1] at hev; exact Nat.not_even_one hev
      · rfl
    rw [hs0, add_zero]
    by_cases hvin : v ∈ e.val
    · have h2 : 2 ≤ e.val.card := by
        have hpos := (G.nonempty_of_mem e.val e.property).card_pos
        have hne1 : e.val.card ≠ 1 := fun h1 ↦ Nat.not_even_one (h1 ▸ hev)
        omega
      rw [dite_eq_right (not_not.mpr hvin), dite_eq_left ⟨hvin, h2⟩, zero_add]
      exact μ'.val.property ⟨e, hvin, h2⟩ hev
    · rw [dite_eq_left hvin, dite_eq_right (fun h ↦ hvin h.1), add_zero]
      exact mDel.val.even_le_one _ (by rwa [preimageDelEdge_card G v e hvin])
  have hdeg : (⟨sV, edgesAll, hev⟩ : MCMonomial G).deg = p := by
    dsimp only [MCMonomial.deg, edgesAll]
    rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
    have hcard_sV : sV.card = mDel.val.verts.card := Finset.card_map _
    have hsum_del : fDel.sum (fun e c ↦ c * (e.val.card - 1)) =
        mDel.val.edges.sum (fun e c ↦ c * (e.val.card - 1)) := by
      dsimp only [fDel]
      rw [Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
      simp [embedDelEdge]
    have hsum_inc : fInc.sum (fun e c ↦ c * (e.val.card - 1)) = incDegGe2 G v μ'.val.val := by
      dsimp only [fInc, incDegGe2]
      rw [Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
    have hsum_sing : fSing.sum (fun e c ↦ c * (e.val.card - 1)) = 0 := by
      dsimp only [fSing]; split_ifs with hv
      · rw [Finsupp.sum_single_index (zero_mul _)]; simp
      · simp
    rw [hcard_sV, hsum_del, hsum_inc, hsum_sing, add_zero]
    have hmDel := mDel.property; dsimp only [MCMonomial.deg] at hmDel
    have hle := μ'.property
    omega
  refine ⟨⟨⟨sV, edgesAll, hev⟩, hdeg⟩, ?_⟩
  simp only [sV, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
  intro x _ hx; exact x.property hx

lemma glueMonomial_edges_del (r : ℕ) (hvOpt : r = 0 ∨ ({v} : Finset V) ∈ G.edges)
    {p : ℕ} (μ' : IncIdx G v p)
    (mDel : MCCochainIdx (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val))
    (eD : (G.deleteVertex v).Edge) :
    (glueMonomial G v r hvOpt μ' mDel).val.val.edges (embedDelEdge G v eD) = mDel.val.edges eD := by
  classical
  have hnv := v_notMem_embedDelEdge G v eD
  have hpre : preimageDelEdge G v (embedDelEdge G v eD) hnv = eD :=
    embedDelEdge_injective G v (embedDelEdge_preimageDelEdge G v _ _)
  have hneS : ∀ hv : ({v} : Finset V) ∈ G.edges, embedDelEdge G v eD ≠ ⟨{v}, hv⟩ := fun _ h ↦
    hnv (by rw [h]; simp)
  dsimp only [glueMonomial]
  simp only [add_apply]
  have h1 : (mDel.val.edges.mapDomain (embedDelEdge G v)) (embedDelEdge G v eD) =
      mDel.val.edges eD :=
    Finsupp.mapDomain_apply_of_injective (embedDelEdge_injective G v) _ _
  have h2 : (μ'.val.val.mapDomain (Subtype.val : IncEdgeGe2 G v → G.Edge))
      (embedDelEdge G v eD) = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ fun ⟨eV, heV⟩ ↦ edge_ne_embedDelEdge G v eV eD heV
  have h3 : (if h : ({v} : Finset V) ∈ G.edges then Finsupp.single ⟨{v}, h⟩ r else 0)
      (embedDelEdge G v eD) = 0 := by
    split_ifs with hv
    · exact Finsupp.single_eq_of_ne (hneS hv)
    · rfl
  rw [h1, h2, h3, add_zero, add_zero]

lemma glueMonomial_edges_inc (r : ℕ) (hvOpt : r = 0 ∨ ({v} : Finset V) ∈ G.edges)
    {p : ℕ} (μ' : IncIdx G v p)
    (mDel : MCCochainIdx (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val))
    (eV : IncEdgeGe2 G v) :
    (glueMonomial G v r hvOpt μ' mDel).val.val.edges eV.val = μ'.val.val eV := by
  classical
  dsimp only [glueMonomial]
  simp only [add_apply]
  have h1 : (mDel.val.edges.mapDomain (embedDelEdge G v)) eV.val = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ fun ⟨eD, heD⟩ ↦
      edge_ne_embedDelEdge G v eV eD heD.symm
  have h2 : (μ'.val.val.mapDomain (Subtype.val : IncEdgeGe2 G v → G.Edge)) eV.val =
      μ'.val.val eV :=
    Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ _
  have h3 : (if h : ({v} : Finset V) ∈ G.edges then Finsupp.single ⟨{v}, h⟩ r else 0)
      eV.val = 0 := by
    split_ifs with hv
    · refine Finsupp.single_eq_of_ne fun hEq ↦ ?_
      have h2' := eV.property.2; rw [hEq] at h2'; simp at h2'
    · rfl
  rw [h1, h2, h3, zero_add, add_zero]

lemma glueMonomial_edges_sing (r : ℕ) (hv : ({v} : Finset V) ∈ G.edges)
    {p : ℕ} (μ' : IncIdx G v p)
    (mDel : MCCochainIdx (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val)) :
    (glueMonomial G v r (Or.inr hv) μ' mDel).val.val.edges ⟨{v}, hv⟩ = r := by
  classical
  dsimp only [glueMonomial]
  simp only [add_apply]
  have h1 : (mDel.val.edges.mapDomain (embedDelEdge G v)) ⟨{v}, hv⟩ = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ fun ⟨eD, heD⟩ ↦
      v_notMem_embedDelEdge G v eD (by rw [heD]; simp)
  have h2 : (μ'.val.val.mapDomain (Subtype.val : IncEdgeGe2 G v → G.Edge)) ⟨{v}, hv⟩ = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ fun ⟨eV, heV⟩ ↦ by
      have h2' := eV.property.2; rw [heV] at h2'; simp at h2'
  have h3 : (if h : ({v} : Finset V) ∈ G.edges then
      Finsupp.single (⟨{v}, h⟩ : G.Edge) r else 0) ⟨{v}, hv⟩ = r := by
    rw [dite_eq_left hv, Finsupp.single_eq_same]
  change (mDel.val.edges.mapDomain (embedDelEdge G v)) ⟨{v}, hv⟩ +
    (μ'.val.val.mapDomain (Subtype.val : IncEdgeGe2 G v → G.Edge)) ⟨{v}, hv⟩ +
    (if h : ({v} : Finset V) ∈ G.edges then
      Finsupp.single (⟨{v}, h⟩ : G.Edge) r else 0) ⟨{v}, hv⟩ = r
  rw [h1, h2, h3, zero_add, zero_add]

lemma glueMonomial_injective {p : ℕ} {r₁ r₂ : ℕ}
    {h₁ : r₁ = 0 ∨ ({v} : Finset V) ∈ G.edges} {h₂ : r₂ = 0 ∨ ({v} : Finset V) ∈ G.edges}
    {μ₁ μ₂ : IncIdx G v p}
    {m₁ : MCCochainIdx (G.deleteVertex v) (p - incDegGe2 G v μ₁.val.val)}
    {m₂ : MCCochainIdx (G.deleteVertex v) (p - incDegGe2 G v μ₂.val.val)}
    (hEq : (glueMonomial G v r₁ h₁ μ₁ m₁).val = (glueMonomial G v r₂ h₂ μ₂ m₂).val) :
    r₁ = r₂ ∧ μ₁ = μ₂ := by
  have hr : r₁ = r₂ := by
    by_cases hv : ({v} : Finset V) ∈ G.edges
    · have := congrArg (fun z : MCCochainIdx G p ↦ z.val.edges ⟨{v}, hv⟩) hEq
      have hr₁ := glueMonomial_edges_sing G v r₁ hv μ₁ m₁
      have hr₂ := glueMonomial_edges_sing G v r₂ hv μ₂ m₂
      have h1' : (glueMonomial G v r₁ h₁ μ₁ m₁).val =
          (glueMonomial G v r₁ (Or.inr hv) μ₁ m₁).val := rfl
      have h2' : (glueMonomial G v r₂ h₂ μ₂ m₂).val =
          (glueMonomial G v r₂ (Or.inr hv) μ₂ m₂).val := rfl
      rw [h1', h2'] at this
      simpa [hr₁, hr₂] using this
    · rw [h₁.resolve_right hv, h₂.resolve_right hv]
  have hμ : μ₁ = μ₂ := Subtype.ext (Subtype.ext <| by
    ext eV
    have := congrArg (fun z : MCCochainIdx G p ↦ z.val.edges eV.val) hEq
    simpa [glueMonomial_edges_inc] using this)
  exact ⟨hr, hμ⟩

/-- Extract the singleton multiplicity `r` of a monomial (0 if `{v} ∉ G.edges`). -/
noncomputable def monomialSing {p : ℕ} (m : MCCochainIdx G p) : ℕ := by
  classical
  exact if hv : ({v} : Finset V) ∈ G.edges then m.val.edges ⟨{v}, hv⟩ else 0

/-- Extract the incident `≥ 2`-edge multiset `μ'` from a monomial avoiding `v`. -/
noncomputable def monomialInc {p : ℕ} (m : MCCochainIdx G p) : IncIdx G v p := by
  classical
  let μ : IncEdgeGe2 G v →₀ ℕ := m.val.edges.comapDomain Subtype.val
    (fun _ _ _ _ h ↦ Subtype.val_injective h)
  have hμ_apply : ∀ eV, μ eV = m.val.edges eV.val := fun _ ↦ rfl
  have hdeg : incDegGe2 G v μ ≤ p := by
    unfold incDegGe2 Finsupp.sum
    have hsub : μ.support.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ m.val.edges.support := by
      intro e he
      obtain ⟨eV, heV, rfl⟩ := Finset.mem_map.mp he
      rw [Finsupp.mem_support_iff] at heV ⊢
      exact heV
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun e : G.Edge ↦ m.val.edges e * (e.val.card - 1)) hsub (fun _ _ _ ↦ Nat.zero_le _)
    rw [Finset.sum_map] at hsum
    have hdegm := m.property; dsimp only [MCMonomial.deg, Finsupp.sum] at hdegm
    have h1 : ∑ eV ∈ μ.support, μ eV * (eV.val.val.card - 1) =
        ∑ eV ∈ μ.support, m.val.edges eV.val * (eV.val.val.card - 1) := rfl
    exact le_trans hsum (by omega)
  exact ⟨⟨μ, fun eV hev ↦ m.val.even_le_one eV.val hev⟩, hdeg⟩

/-- Extract the deleted-graph monomial `mDel` from a monomial avoiding `v`. -/
noncomputable def monomialDel {p : ℕ} (m : MCCochainIdx G p) (hv : v ∉ m.val.verts) :
    MCCochainIdx (G.deleteVertex v) (p - incDegGe2 G v (monomialInc G v m).val.val) := by
  classical
  let sV : Finset { u : V // u ≠ v } :=
    m.val.verts.preimage Subtype.val Subtype.val_injective.injOn
  let fDel : (G.deleteVertex v).Edge →₀ ℕ :=
    m.val.edges.comapDomain (embedDelEdge G v)
      (fun _ _ _ _ h ↦ embedDelEdge_injective G v h)
  have hcard_sV : sV.card = m.val.verts.card := by
    have hEq : sV.map ⟨Subtype.val, Subtype.val_injective⟩ = m.val.verts := by
      ext u; simp only [sV, Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨x, hx, hxu⟩ ↦ hxu ▸ hx,
        fun hu ↦ ⟨⟨u, fun h ↦ hv (h ▸ hu)⟩, hu, rfl⟩⟩
    rw [← hEq, Finset.card_map]
  have hsum_split :
      fDel.sum (fun e c ↦ c * (e.val.card - 1)) + incDegGe2 G v (monomialInc G v m).val.val =
      m.val.edges.sum (fun e c ↦ c * (e.val.card - 1)) := by
    unfold Finsupp.sum incDegGe2
    let A := fDel.support.map ⟨embedDelEdge G v, embedDelEdge_injective G v⟩
    let B := (monomialInc G v m).val.val.support.map ⟨Subtype.val, Subtype.val_injective⟩
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun e hA hB ↦ by
      obtain ⟨eD, _, rfl⟩ := Finset.mem_map.mp hA
      obtain ⟨eV, _, hEq⟩ := Finset.mem_map.mp hB
      exact edge_ne_embedDelEdge G v eV eD hEq
    have hAB_sub : A ∪ B ⊆ m.val.edges.support := by
      intro e he; rcases Finset.mem_union.mp he with hA | hB
      · obtain ⟨eD, heD, rfl⟩ := Finset.mem_map.mp hA
        rw [Finsupp.mem_support_iff] at heD ⊢; exact heD
      · obtain ⟨eV, heV, rfl⟩ := Finset.mem_map.mp hB
        rw [Finsupp.mem_support_iff] at heV ⊢
        exact heV
    have hzero : ∀ e ∈ m.val.edges.support, e ∉ A ∪ B →
        m.val.edges e * (e.val.card - 1) = 0 := by
      intro e he hnot
      by_cases hvin : v ∈ e.val
      · have hpos := (G.nonempty_of_mem e.val e.property).card_pos
        by_cases h2 : 2 ≤ e.val.card
        · exfalso; apply hnot
          refine Finset.mem_union_right A (Finset.mem_map.mpr ⟨⟨e, hvin, h2⟩, ?_, rfl⟩)
          rw [Finsupp.mem_support_iff]
          change m.val.edges e ≠ 0
          exact Finsupp.mem_support_iff.mp he
        · have h1 : e.val.card = 1 := by omega
          simp [h1]
      · exfalso; apply hnot
        refine Finset.mem_union_left B (Finset.mem_map.mpr ⟨preimageDelEdge G v e hvin, ?_,
          embedDelEdge_preimageDelEdge G v e hvin⟩)
        rw [Finsupp.mem_support_iff]
        change m.val.edges (embedDelEdge G v (preimageDelEdge G v e hvin)) ≠ 0
        rw [embedDelEdge_preimageDelEdge G v e hvin]
        exact Finsupp.mem_support_iff.mp he
    rw [← Finset.sum_subset hAB_sub hzero, Finset.sum_union hdisj,
      Finset.sum_map, Finset.sum_map]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun eD _ ↦ by
        simp only [Function.Embedding.coeFn_mk, embedDelEdge, Finset.card_map]; rfl)
      (Finset.sum_congr rfl fun eV _ ↦ by
        simp only [Function.Embedding.coeFn_mk]; rfl)
  exact ⟨⟨sV, fDel, fun eD hev ↦ m.val.even_le_one (embedDelEdge G v eD)
    (by simpa [embedDelEdge] using hev)⟩, by
    dsimp only [MCMonomial.deg]; rw [hcard_sV]
    have hdegm := m.property; dsimp only [MCMonomial.deg] at hdegm
    omega⟩

lemma glueMonomial_decompose {p : ℕ} (m : MCCochainIdx G p) (hv : v ∉ m.val.verts) :
    (glueMonomial G v (monomialSing G v m)
      (by
        unfold monomialSing
        by_cases h : ({v} : Finset V) ∈ G.edges
        · exact Or.inr h
        · exact Or.inl (by simp [h]))
      (monomialInc G v m) (monomialDel G v m hv)).val = m := by
  classical
  have hvOpt : monomialSing G v m = 0 ∨ ({v} : Finset V) ∈ G.edges := by
    unfold monomialSing
    by_cases h : ({v} : Finset V) ∈ G.edges
    · exact Or.inr h
    · exact Or.inl (by simp [h])
  apply Subtype.ext; apply MCMonomial.ext
  · ext u
    simp only [glueMonomial, monomialDel, Finset.mem_map, Finset.mem_preimage,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨x, hx, hxu⟩ ↦ hxu ▸ hx,
      fun hu ↦ ⟨⟨u, fun h ↦ hv (h ▸ hu)⟩, hu, rfl⟩⟩
  · ext e
    by_cases hvin : v ∈ e.val
    · by_cases h2 : 2 ≤ e.val.card
      · have h := glueMonomial_edges_inc G v (monomialSing G v m) hvOpt (monomialInc G v m)
          (monomialDel G v m hv) ⟨e, hvin, h2⟩
        exact h.trans rfl
      · have hpos := (G.nonempty_of_mem e.val e.property).card_pos
        have h1 : e.val.card = 1 := by omega
        have heq_s : e.val = {v} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hvin, fun w hw ↦ by
          by_contra hne
          have hcard2 : 2 ≤ ({v, w} : Finset V).card := by simp [Ne.symm hne]
          have hsub : ({v, w} : Finset V) ⊆ e.val := by
            intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hvin
            · exact (Finset.mem_singleton.mp hx') ▸ hw
          have := Finset.card_le_card hsub; omega⟩
        have hmemS : ({v} : Finset V) ∈ G.edges := heq_s ▸ e.property
        have heEq : e = ⟨{v}, hmemS⟩ := Subtype.ext heq_s
        subst heEq
        have h := glueMonomial_edges_sing G v (monomialSing G v m) hmemS (monomialInc G v m)
          (monomialDel G v m hv)
        simpa [monomialSing, hmemS] using h
    · have h := glueMonomial_edges_del G v (monomialSing G v m) hvOpt (monomialInc G v m)
        (monomialDel G v m hv) (preimageDelEdge G v e hvin)
      rw [embedDelEdge_preimageDelEdge G v e hvin] at h
      rw [h]; change m.val.edges (embedDelEdge G v (preimageDelEdge G v e hvin)) = m.val.edges e
      rw [embedDelEdge_preimageDelEdge G v e hvin]

end IncidentEdges

section DeletedSlices

variable (k : Type u) [Field k] {V : Type u} [LinearOrder V] (G : SimpleHypergraph V) (v : V)

/-- Membership in `(hyperDeletedData k G v).deletedSub p` iff every monomial in the support avoids
`v`. -/
lemma mem_hyperDeletedSub_iff {p : ℕ} {x : MCCochain k G p} :
    x ∈ (hyperDeletedData k G v).deletedSub p ↔ ∀ m ∈ x.support, v ∉ m.val.verts := by
  cases p with
  | zero =>
    constructor
    · intro _ m _; have h0 : m.val.verts = ∅ := Finset.card_eq_zero.mp (by
        have := m.property; dsimp only [MCMonomial.deg] at this; omega)
      simp [h0]
    · intro _; exact ⟨x, (hyperDeletedData k G v).proj_zero_eq_id x⟩
  | succ q =>
    rw [(hyperDeletedData k G v).mem_deletedSub_succ_iff_θ_eq_zero]
    constructor
    · intro hθ m hm hv
      have h0 : mcContractVert k G v q x
          ⟨⟨m.val.verts.erase v, m.val.edges, m.val.even_le_one⟩, by
            dsimp only [MCMonomial.deg]
            have hpos := Finset.card_pos.mpr ⟨v, hv⟩
            rw [Finset.card_erase_of_mem hv]
            have := m.property; dsimp only [MCMonomial.deg] at this; omega⟩ = 0 := by
        rw [show mcContractVert k G v q x = 0 from hθ]; rfl
      rw [show x = ∑ m' ∈ x.support, Finsupp.single m' (x m') from
        (Finsupp.sum_single x).symm, map_sum, sum_apply, Finset.sum_eq_single m] at h0
      · rw [mcContractVert_single, dite_eq_left hv, smul_apply, smul_eq_mul,
          Finsupp.single_eq_same, mul_one] at h0
        have hsign : (-1 : k) ^ ltCount (m.val.verts.erase v) v ≠ 0 :=
          pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
        exact Finsupp.mem_support_iff.mp hm ((mul_eq_zero.mp h0).resolve_right hsign)
      · intro m' _ hne
        rw [mcContractVert_single]; split_ifs with hv'
        · rw [smul_apply, smul_eq_mul]
          have hne_i : (⟨⟨m.val.verts.erase v, m.val.edges, m.val.even_le_one⟩, by
                dsimp only [MCMonomial.deg]
                have hpos := Finset.card_pos.mpr ⟨v, hv⟩
                rw [Finset.card_erase_of_mem hv]
                have := m.property; dsimp only [MCMonomial.deg] at this; omega⟩ :
              MCCochainIdx G q) ≠
              ⟨⟨m'.val.verts.erase v, m'.val.edges, m'.val.even_le_one⟩, by
                dsimp only [MCMonomial.deg]
                have hpos := Finset.card_pos.mpr ⟨v, hv'⟩
                rw [Finset.card_erase_of_mem hv']
                have := m'.property; dsimp only [MCMonomial.deg] at this; omega⟩ := fun hEq ↦
            hne <| Subtype.ext <| MCMonomial.ext
              (by
                have hvEq : m.val.verts.erase v = m'.val.verts.erase v :=
                  congrArg (fun z : MCCochainIdx G q ↦ z.val.verts) hEq
                have : insert v (m'.val.verts.erase v) = insert v (m.val.verts.erase v) := by
                  rw [hvEq]
                simpa [Finset.insert_erase hv', Finset.insert_erase hv] using this)
              (congrArg (fun z : MCCochainIdx G q ↦ z.val.edges) hEq).symm
          rw [Finsupp.single_eq_of_ne hne_i, mul_zero]
        · rfl
      · intro h; exact absurd hm h
    · intro h
      rw [show x = ∑ m ∈ x.support, Finsupp.single m (x m) from (Finsupp.sum_single x).symm,
        map_sum]
      exact Finset.sum_eq_zero fun m hm ↦ by
        change mcContractVert k G v q (Finsupp.single m (x m)) = 0
        rw [mcContractVert_single, dite_eq_right (fun hv ↦ h m hm hv)]

/-- Crossing-signed slice embedding of `C^{p - deg μ'}(G \ v)` into `deletedSub p`. -/
noncomputable def embedSlice {p : ℕ} (r : ℕ) (hvOpt : r = 0 ∨ ({v} : Finset V) ∈ G.edges)
    (μ' : IncIdx G v p) :
    MCCochain k (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val) →ₗ[k]
      (hyperDeletedData k G v).deletedSub p :=
  Finsupp.lsum k fun mDel ↦ LinearMap.toSpanSingleton k _
    ⟨((-1 : k) ^ crossCount G v mDel.val.edges μ'.val.val) •
      Finsupp.single (glueMonomial G v r hvOpt μ' mDel).val 1,
      (mem_hyperDeletedSub_iff k G v).mpr fun m hm ↦ by
        have hEq : m = (glueMonomial G v r hvOpt μ' mDel).val := by
          by_contra hne
          refine Finsupp.mem_support_iff.mp hm ?_
          rw [smul_apply, Finsupp.single_eq_of_ne hne, smul_zero]
        rw [hEq]; exact (glueMonomial G v r hvOpt μ' mDel).property⟩

open scoped Classical in
/-- Crossing-signed slice projection from `deletedSub p` to `C^{p - deg μ'}(G \ v)`. -/
noncomputable def extractSlice {p : ℕ} (r : ℕ)
    (_hvOpt : r = 0 ∨ ({v} : Finset V) ∈ G.edges) (μ' : IncIdx G v p) :
    (hyperDeletedData k G v).deletedSub p →ₗ[k]
      MCCochain k (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val) :=
  (Finsupp.lsum k fun m : MCCochainIdx G p ↦ LinearMap.toSpanSingleton k _ <|
    if hv : v ∉ m.val.verts then
      if _hr : monomialSing G v m = r then
        if hμ : monomialInc G v m = μ' then
          let mDel : MCCochainIdx (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val) :=
            hμ ▸ monomialDel G v m hv
          (-1 : k) ^ crossCount G v mDel.val.edges μ'.val.val • Finsupp.single mDel (1 : k)
        else 0
      else 0
    else 0).comp ((hyperDeletedData k G v).deletedSub p).subtype

lemma glueMonomial_monomialSing {p : ℕ} (r : ℕ)
    (hvOpt : r = 0 ∨ ({v} : Finset V) ∈ G.edges) (μ' : IncIdx G v p)
    (mDel : MCCochainIdx (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val)) :
    monomialSing G v (glueMonomial G v r hvOpt μ' mDel).val = r := by
  unfold monomialSing
  by_cases hv : ({v} : Finset V) ∈ G.edges
  · rw [dite_eq_left hv]
    exact glueMonomial_edges_sing G v r hv μ' mDel
  · rw [dite_eq_right hv, hvOpt.resolve_right hv]

lemma glueMonomial_monomialInc {p : ℕ} (r : ℕ)
    (hvOpt : r = 0 ∨ ({v} : Finset V) ∈ G.edges) (μ' : IncIdx G v p)
    (mDel : MCCochainIdx (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val)) :
    monomialInc G v (glueMonomial G v r hvOpt μ' mDel).val = μ' :=
  Subtype.ext (Subtype.ext (by ext eV; exact glueMonomial_edges_inc G v r hvOpt μ' mDel eV))

lemma glueMonomial_monomialDel {p : ℕ} (r : ℕ)
    (hvOpt : r = 0 ∨ ({v} : Finset V) ∈ G.edges) (μ' : IncIdx G v p)
    (mDel : MCCochainIdx (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val))
    (hμ : monomialInc G v (glueMonomial G v r hvOpt μ' mDel).val = μ') :
    (hμ ▸ monomialDel G v (glueMonomial G v r hvOpt μ' mDel).val
      (glueMonomial G v r hvOpt μ' mDel).property :
      MCCochainIdx (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val)) = mDel := by
  apply Subtype.ext; apply MCMonomial.ext
  · ext u
    have hv := (glueMonomial G v r hvOpt μ' mDel).property
    have : u ∈ (monomialDel G v (glueMonomial G v r hvOpt μ' mDel).val hv).val.verts ↔
        u ∈ mDel.val.verts := by
      simp [monomialDel, glueMonomial]
    simpa [show ∀ (a b : IncIdx G v p) (h : a = b)
      (z : MCCochainIdx (G.deleteVertex v) (p - incDegGe2 G v a.val.val)),
      u ∈ (h ▸ z : MCCochainIdx (G.deleteVertex v) (p - incDegGe2 G v b.val.val)).val.verts ↔
        u ∈ z.val.verts from fun _ _ h _ ↦ by cases h; rfl] using this
  · ext eD
    have hv := (glueMonomial G v r hvOpt μ' mDel).property
    have : (monomialDel G v (glueMonomial G v r hvOpt μ' mDel).val hv).val.edges eD =
        mDel.val.edges eD := by
      change (glueMonomial G v r hvOpt μ' mDel).val.val.edges (embedDelEdge G v eD) = _
      exact glueMonomial_edges_del G v r hvOpt μ' mDel eD
    simpa [show ∀ (a b : IncIdx G v p) (h : a = b)
      (z : MCCochainIdx (G.deleteVertex v) (p - incDegGe2 G v a.val.val)),
      (h ▸ z : MCCochainIdx (G.deleteVertex v) (p - incDegGe2 G v b.val.val)).val.edges eD =
        z.val.edges eD from fun _ _ h _ ↦ by cases h; rfl] using this

open scoped Classical in
@[simp]
lemma extractSlice_apply {p : ℕ} (r : ℕ)
    (hvOpt : r = 0 ∨ ({v} : Finset V) ∈ G.edges) (μ' : IncIdx G v p)
    (x : (hyperDeletedData k G v).deletedSub p)
    (mDel : MCCochainIdx (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val)) :
    extractSlice k G v r hvOpt μ' x mDel =
      (-1 : k) ^ crossCount G v mDel.val.edges μ'.val.val *
        (x.val : MCCochain k G p) (glueMonomial G v r hvOpt μ' mDel).val := by
  have hmem_single : ∀ (m : MCCochainIdx G p) (c : k),
      (Finsupp.lsum k fun m' : MCCochainIdx G p ↦ LinearMap.toSpanSingleton k _ <|
        if hv : v ∉ m'.val.verts then
          if _hr : monomialSing G v m' = r then
            if hμ : monomialInc G v m' = μ' then
              let mD : MCCochainIdx (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val) :=
                hμ ▸ monomialDel G v m' hv
              (-1 : k) ^ crossCount G v mD.val.edges μ'.val.val • Finsupp.single mD (1 : k)
            else 0
          else 0
        else 0) (Finsupp.single m c) mDel =
      (-1 : k) ^ crossCount G v mDel.val.edges μ'.val.val *
        (Finsupp.single m c) (glueMonomial G v r hvOpt μ' mDel).val := fun m c ↦ by
    rw [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
    by_cases hEq : m = (glueMonomial G v r hvOpt μ' mDel).val
    · subst hEq
      have hv := (glueMonomial G v r hvOpt μ' mDel).property
      have hr := glueMonomial_monomialSing G v r hvOpt μ' mDel
      have hμ := glueMonomial_monomialInc G v r hvOpt μ' mDel
      have hd := glueMonomial_monomialDel G v r hvOpt μ' mDel hμ
      rw [dite_eq_left hv, dite_eq_left hr, dite_eq_left hμ]
      dsimp only; rw [hd, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Finsupp.single_eq_same, Finsupp.single_eq_same, mul_one, mul_comm]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hEq), mul_zero]
      by_cases hv : v ∉ m.val.verts
      · by_cases hr : monomialSing G v m = r
        · by_cases hμ : monomialInc G v m = μ'
          · have hne_d : mDel ≠ hμ ▸ monomialDel G v m hv := fun hD ↦ hEq <| by
              have hg := glueMonomial_decompose G v m hv
              have hstep : (glueMonomial G v r hvOpt μ' mDel).val =
                  (glueMonomial G v (monomialSing G v m) (hr.symm ▸ hvOpt)
                    (monomialInc G v m) (monomialDel G v m hv)).val := by
                cases hr; cases hμ; rw [hD]
              rw [hstep, hg]
            rw [dite_eq_left hv, dite_eq_left hr, dite_eq_left hμ, smul_apply, smul_apply,
              Finsupp.single_eq_of_ne hne_d, smul_zero, smul_zero]
          · rw [dite_eq_left hv, dite_eq_left hr, dite_eq_right hμ]; simp
        · rw [dite_eq_left hv, dite_eq_right hr]; simp
      · rw [dite_eq_right hv]; simp
  rw [extractSlice, LinearMap.comp_apply, Submodule.subtype_apply]
  generalize (x : MCCochain k G p) = y
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, add_apply, add_apply, ha, hb, mul_add]
  | single m c => exact hmem_single m c

lemma glueMonomial_mDel_injective {p : ℕ} (r : ℕ)
    (hvOpt : r = 0 ∨ ({v} : Finset V) ∈ G.edges) (μ' : IncIdx G v p)
    {m₁ m₂ : MCCochainIdx (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val)}
    (hEq : (glueMonomial G v r hvOpt μ' m₁).val = (glueMonomial G v r hvOpt μ' m₂).val) :
    m₁ = m₂ := by
  apply Subtype.ext; apply MCMonomial.ext
  · ext u
    have := congrArg (fun z : MCCochainIdx G p ↦ u.val ∈ z.val.verts) hEq
    simpa [glueMonomial] using this
  · ext eD
    have := congrArg (fun z : MCCochainIdx G p ↦ z.val.edges (embedDelEdge G v eD)) hEq
    simpa [glueMonomial_edges_del] using this

lemma extractSlice_embedSlice_self {p : ℕ} (r : ℕ)
    (hvOpt : r = 0 ∨ ({v} : Finset V) ∈ G.edges) (μ' : IncIdx G v p)
    (y : MCCochain k (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val)) :
    extractSlice k G v r hvOpt μ' (embedSlice k G v r hvOpt μ' y) = y := by
  refine Finsupp.induction_linear y (by simp)
    (fun a b ha hb ↦ by simp [map_add, ha, hb]) fun mDel c ↦ ?_
  ext m'
  rw [embedSlice, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
    extractSlice_apply, Submodule.coe_smul_of_tower, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul]
  by_cases hEq : m' = mDel
  · subst hEq
    rw [Finsupp.single_eq_same, Finsupp.single_eq_same, mul_one, mul_left_comm, ← pow_add,
      show crossCount G v m'.val.edges μ'.val.val + crossCount G v m'.val.edges μ'.val.val =
        2 * crossCount G v m'.val.edges μ'.val.val by omega, pow_mul]
    norm_num
  · have hne : (glueMonomial G v r hvOpt μ' m').val ≠
        (glueMonomial G v r hvOpt μ' mDel).val := fun h ↦
      hEq (glueMonomial_mDel_injective G v r hvOpt μ' h)
    rw [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hEq]; ring

lemma extractSlice_embedSlice_ne {p : ℕ} {r₁ r₂ : ℕ}
    {h₁ : r₁ = 0 ∨ ({v} : Finset V) ∈ G.edges} {h₂ : r₂ = 0 ∨ ({v} : Finset V) ∈ G.edges}
    {μ₁ μ₂ : IncIdx G v p} (hne : r₁ ≠ r₂ ∨ μ₁ ≠ μ₂)
    (y : MCCochain k (G.deleteVertex v) (p - incDegGe2 G v μ₂.val.val)) :
    extractSlice k G v r₁ h₁ μ₁ (embedSlice k G v r₂ h₂ μ₂ y) = 0 := by
  refine Finsupp.induction_linear y (by simp)
    (fun a b ha hb ↦ by simp [map_add, ha, hb]) fun mDel c ↦ ?_
  ext m'
  rw [embedSlice, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
    extractSlice_apply, Submodule.coe_smul_of_tower, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul]
  have hneq : (glueMonomial G v r₁ h₁ μ₁ m').val ≠
      (glueMonomial G v r₂ h₂ μ₂ mDel).val := fun h ↦ by
    rcases glueMonomial_injective G v h with ⟨hr, hμ⟩
    exact hne.elim (fun h' ↦ h' hr) (fun h' ↦ h' hμ)
  rw [Finsupp.single_eq_of_ne hneq]; simp

/-- Reconstruct an element of `deletedSub p` from its slices over `r ≤ R` and
`μ' : IncIdx G v p`. -/
lemma deletedSub_eq_sum_embedSlice [Fintype V] {p R : ℕ}
    (x : (hyperDeletedData k G v).deletedSub p)
    (hR : ∀ m ∈ x.val.support, monomialSing G v m ≤ R)
    (hvOpt : ∀ r, r = 0 ∨ ({v} : Finset V) ∈ G.edges) :
    x = ∑ r ∈ Finset.range (R + 1), ∑ μ' : IncIdx G v p,
      embedSlice k G v r (hvOpt r) μ' (extractSlice k G v r (hvOpt r) μ' x) := by
  classical
  let s := ∑ r ∈ Finset.range (R + 1), ∑ μ' : IncIdx G v p,
    embedSlice k G v r (hvOpt r) μ' (extractSlice k G v r (hvOpt r) μ' x)
  have hdiff : ∀ (r : ℕ) (μ' : IncIdx G v p),
      r ∈ Finset.range (R + 1) →
      extractSlice k G v r (hvOpt r) μ' (x - s) = 0 := fun r μ' hr ↦ by
    rw [map_sub, map_sum, Finset.sum_eq_single r]
    · rw [map_sum, Finset.sum_eq_single μ']
      · rw [extractSlice_embedSlice_self, sub_self]
      · intro μ₂ _ hne; exact extractSlice_embedSlice_ne k G v (Or.inr hne.symm) _
      · intro h; exact absurd (Finset.mem_univ μ') h
    · intro r₂ _ hne; rw [map_sum]
      exact Finset.sum_eq_zero fun μ₂ _ ↦
        extractSlice_embedSlice_ne k G v (Or.inl hne.symm) _
    · intro h; exact absurd hr h
  apply sub_eq_zero.mp; apply Subtype.ext; ext m
  by_cases hm : m ∈ (x - s).val.support
  · have hv : v ∉ m.val.verts := (mem_hyperDeletedSub_iff k G v).mp (x - s).property m hm
    let r₀ := monomialSing G v m
    let μ₀ := monomialInc G v m
    let m₀ := monomialDel G v m hv
    have hr₀ : r₀ ∈ Finset.range (R + 1) := by
      by_cases hmx : m ∈ x.val.support
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hR m hmx))
      · have hsm : s.val m ≠ 0 := by
          have := Finsupp.mem_support_iff.mp hm
          rw [Submodule.coe_sub, sub_apply, Finsupp.notMem_support_iff.mp hmx,
            zero_sub, neg_ne_zero] at this
          exact this
        have hmem_s : ∃ r ∈ Finset.range (R + 1), ∃ μ' : IncIdx G v p,
            (embedSlice k G v r (hvOpt r) μ'
              (extractSlice k G v r (hvOpt r) μ' x)).val m ≠ 0 := by
          by_contra hnone; push Not at hnone
          exact hsm (by
            dsimp only [s]; rw [Submodule.coe_sum, sum_apply]
            exact Finset.sum_eq_zero fun r hr ↦ by
              rw [Submodule.coe_sum, sum_apply]
              exact Finset.sum_eq_zero fun μ' _ ↦ hnone r hr μ')
        obtain ⟨r, hr, μ', hne⟩ := hmem_s
        have h0' : r = r₀ := by
          by_contra hrne
          have h1 := congrArg (fun z ↦ z m₀)
            (extractSlice_embedSlice_ne k G v (h₁ := hvOpt r₀) (h₂ := hvOpt r)
              (Or.inl (Ne.symm hrne)) (extractSlice k G v r (hvOpt r) μ' x))
          rw [extractSlice_apply, glueMonomial_decompose G v m hv] at h1
          have hne_s : (-1 : k) ^ crossCount G v m₀.val.edges μ₀.val.val ≠ 0 :=
            pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
          exact hne ((mul_eq_zero.mp h1).resolve_left hne_s)
        exact h0' ▸ hr
    have h0 := congrArg (fun z ↦ z m₀) (hdiff r₀ μ₀ hr₀)
    rw [extractSlice_apply, glueMonomial_decompose G v m hv] at h0
    have hne_s : (-1 : k) ^ crossCount G v m₀.val.edges μ₀.val.val ≠ 0 :=
      pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    exact (mul_eq_zero.mp h0).resolve_left hne_s
  · exact Finsupp.notMem_support_iff.mp hm

end DeletedSlices

end Hypergraph
