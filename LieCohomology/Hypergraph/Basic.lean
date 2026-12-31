/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Simple hypergraphs and 2-step nilpotent `L_∞`-algebras

Formalizes Definition 6 of Aldi–Bevins (2024), *2-step nilpotent `L_∞`-algebras and Hypergraphs*
(`arXiv:2212.13608`, *JPAA* **228**(6), 2024, 107593):

* `Hypergraph.SimpleHypergraph`: finite simple hypergraphs with nonempty hyperedges.
* `Hypergraph.HypergraphIso` (`G ≃h H`): hypergraph isomorphisms.
* `Hypergraph.DaniMainkarHypergraph k G`: the 2-step nilpotent `L_∞`-algebra `L(G)` over any
  field `k`, with multilinear alternating brackets `bracket m` satisfying eq. (2).
* `Hypergraph.LInfEquiv k G H`: graded `L_∞`-algebra isomorphisms, together with
  `LInfEquiv.ofHypergraphIso`.
* `Hypergraph.equivDaniMainkar`: exact bridge recovering `DaniMainkar k G` from
  `SimpleHypergraph.ofSimpleGraph G`.
-/

@[expose] public section

universe u

namespace Hypergraph

/-- A simple hypergraph on vertex type `V`, given by a finite collection of nonempty edges. -/
@[ext]
structure SimpleHypergraph (V : Type u) where
  /-- The finite set of hyperedges. -/
  edges : Finset (Finset V)
  /-- Every hyperedge is nonempty. -/
  nonempty_of_mem : ∀ e ∈ edges, e.Nonempty

namespace SimpleHypergraph

variable {V : Type u}

/-- The subtype of hyperedges of `G`. -/
abbrev Edge (G : SimpleHypergraph V) : Type u := { e : Finset V // e ∈ G.edges }

/-- The hyperedges of `G` having cardinality exactly `m`. -/
def edgesOfCard (G : SimpleHypergraph V) (m : ℕ) : Finset (Finset V) :=
  G.edges.filter (·.card = m)

/-- A hypergraph is `m`-uniform if every hyperedge has cardinality `m`. -/
def IsUniform (G : SimpleHypergraph V) (m : ℕ) : Prop :=
  ∀ e ∈ G.edges, e.card = m

/-- View a finite simple graph as a `2`-uniform simple hypergraph. -/
def ofSimpleGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleHypergraph V where
  edges := (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2).image fun p ↦ {p.1, p.2}
  nonempty_of_mem := by
    intro e he
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
    exact ⟨p.1, by simp⟩

/-- Membership characterization for edges of `ofSimpleGraph G`. -/
lemma mem_ofSimpleGraph_edges_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : Finset V) :
    e ∈ (ofSimpleGraph G).edges ↔ ∃ u v : V, G.Adj u v ∧ e = {u, v} := by
  simp only [ofSimpleGraph, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨u, v⟩, huv, he⟩ ↦ ⟨u, v, huv, he.symm⟩,
    fun ⟨u, v, huv, he⟩ ↦ ⟨⟨u, v⟩, huv, he.symm⟩⟩

/-- `ofSimpleGraph G` is `2`-uniform. -/
lemma ofSimpleGraph_isUniform [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (ofSimpleGraph G).IsUniform 2 := by
  intro e he
  obtain ⟨u, v, huv, rfl⟩ := (mem_ofSimpleGraph_edges_iff G e).mp he
  exact Finset.card_pair (G.ne_of_adj huv)

/-- The complete `m`-uniform hypergraph on a finite type `V` (for `m > 0`). -/
def completeUniform (V : Type u) [Fintype V] (m : ℕ) (hm : 0 < m) : SimpleHypergraph V where
  edges := (Finset.univ : Finset (Finset V)).filter (·.card = m)
  nonempty_of_mem := fun _ he ↦ Finset.card_pos.mp ((Finset.mem_filter.mp he).2 ▸ hm)

/-- `completeUniform V m hm` is `m`-uniform. -/
lemma completeUniform_isUniform [Fintype V] (m : ℕ) (hm : 0 < m) :
    (completeUniform V m hm).IsUniform m :=
  fun _ he ↦ (Finset.mem_filter.mp he).2

/-- The hypergraph on `Fin m` with a single `m`-edge `Finset.univ` (for `m > 0`). -/
def singleEdge (m : ℕ) (hm : 0 < m) : SimpleHypergraph (Fin m) where
  edges := {Finset.univ}
  nonempty_of_mem := by
    intro e he
    rw [Finset.mem_singleton.mp he]
    exact ⟨⟨0, hm⟩, Finset.mem_univ _⟩

/-- `singleEdge m hm` is `m`-uniform. -/
lemma singleEdge_isUniform (m : ℕ) (hm : 0 < m) : (singleEdge m hm).IsUniform m := by
  intro e he
  rw [Finset.mem_singleton.mp he, Finset.card_fin]

/-- Delete vertex `v` and every hyperedge containing `v` from `G`. -/
noncomputable def deleteVertex (G : SimpleHypergraph V) (v : V) :
    SimpleHypergraph { u : V // u ≠ v } := by
  classical
  refine
    { edges := (G.edges.filter fun e ↦ v ∉ e).image fun e ↦
        e.preimage (Subtype.val : { u : V // u ≠ v } → V) Subtype.val_injective.injOn
      nonempty_of_mem := ?_ }
  intro e' he'
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
  obtain ⟨heG, hvne⟩ := Finset.mem_filter.mp he
  obtain ⟨u, hu⟩ := G.nonempty_of_mem e heG
  refine ⟨⟨u, fun h ↦ hvne (h ▸ hu)⟩, ?_⟩
  simp [hu]

/-- Membership characterization for edges of `G.deleteVertex v`. -/
lemma mem_deleteVertex_edges_iff (G : SimpleHypergraph V) (v : V)
    (e' : Finset { u : V // u ≠ v }) :
    e' ∈ (G.deleteVertex v).edges ↔ e'.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ G.edges := by
  classical
  simp only [deleteVertex, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e, ⟨heG, hvne⟩, rfl⟩
    have hEq : (e.preimage (Subtype.val : { u : V // u ≠ v } → V)
          Subtype.val_injective.injOn).map ⟨Subtype.val, Subtype.val_injective⟩ = e := by
      ext u; simp only [Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨x, hx, hxu⟩ ↦ hxu ▸ hx,
        fun hu ↦ ⟨⟨u, fun h ↦ hvne (h ▸ hu)⟩, hu, rfl⟩⟩
    rwa [hEq]
  · intro hmap
    refine ⟨e'.map ⟨Subtype.val, Subtype.val_injective⟩, ⟨hmap, ?_⟩, ?_⟩
    · simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro x _ hx; exact x.property hx
    · ext x; simp

end SimpleHypergraph

/-- An isomorphism of simple hypergraphs `G ≃h H`. -/
structure HypergraphIso {V W : Type u} (G : SimpleHypergraph V) (H : SimpleHypergraph W) where
  /-- Underlying bijection on vertex sets. -/
  toEquiv : V ≃ W
  /-- The bijection preserves and reflects hyperedges. -/
  mapMemEdgesIff' : ∀ e : Finset V, e.map toEquiv.toEmbedding ∈ H.edges ↔ e ∈ G.edges

/-- Notation for hypergraph isomorphism. -/
infixl:50 " ≃h " => HypergraphIso

namespace HypergraphIso

variable {V W Z : Type u} {G : SimpleHypergraph V} {H : SimpleHypergraph W} {K : SimpleHypergraph Z}

/-- An isomorphism maps hyperedges to hyperedges bidirectionally. -/
lemma map_mem_edges_iff (φ : G ≃h H) (e : Finset V) :
    e.map φ.toEquiv.toEmbedding ∈ H.edges ↔ e ∈ G.edges :=
  φ.mapMemEdgesIff' e

/-- Identity hypergraph isomorphism. -/
def refl (G : SimpleHypergraph V) : G ≃h G where
  toEquiv := Equiv.refl V
  mapMemEdgesIff' e := by simp

/-- Inverse hypergraph isomorphism. -/
def symm (φ : G ≃h H) : H ≃h G where
  toEquiv := φ.toEquiv.symm
  mapMemEdgesIff' e := by
    have h := (φ.map_mem_edges_iff (e.map φ.toEquiv.symm.toEmbedding)).symm
    have heq : (e.map φ.toEquiv.symm.toEmbedding).map φ.toEquiv.toEmbedding = e := by
      ext w; simp
    rwa [heq] at h

/-- Composition of hypergraph isomorphisms. -/
def trans (φ : G ≃h H) (ψ : H ≃h K) : G ≃h K where
  toEquiv := φ.toEquiv.trans ψ.toEquiv
  mapMemEdgesIff' e := by
    have heq : e.map (φ.toEquiv.trans ψ.toEquiv).toEmbedding =
        (e.map φ.toEquiv.toEmbedding).map ψ.toEquiv.toEmbedding := by
      ext z; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨φ.toEquiv a, ⟨a, ha, rfl⟩, rfl⟩
      · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
    rw [heq, ψ.map_mem_edges_iff, φ.map_mem_edges_iff]

/-- A simple graph isomorphism induces a hypergraph isomorphism on `ofSimpleGraph`. -/
def ofSimpleGraphIso [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {Gs : SimpleGraph V} {Hs : SimpleGraph W} [DecidableRel Gs.Adj] [DecidableRel Hs.Adj]
    (φ : Gs ≃g Hs) : SimpleHypergraph.ofSimpleGraph Gs ≃h SimpleHypergraph.ofSimpleGraph Hs where
  toEquiv := φ.toEquiv
  mapMemEdgesIff' e := by
    rw [SimpleHypergraph.mem_ofSimpleGraph_edges_iff,
      SimpleHypergraph.mem_ofSimpleGraph_edges_iff]
    constructor
    · rintro ⟨w₁, w₂, hw, heq⟩
      refine ⟨φ.symm w₁, φ.symm w₂, φ.symm.map_rel_iff.mpr hw, ?_⟩
      ext v
      have := Finset.ext_iff.mp heq (φ v)
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_insert,
        Finset.mem_singleton] at this ⊢
      constructor
      · intro hv
        rcases this.mp ⟨v, hv, rfl⟩ with h1 | h2
        · left; exact φ.injective (h1.trans (φ.apply_symm_apply w₁).symm)
        · right; exact φ.injective (h2.trans (φ.apply_symm_apply w₂).symm)
      · rintro (rfl | rfl)
        · obtain ⟨u, hu, huw⟩ := this.mpr (Or.inl (φ.apply_symm_apply w₁))
          exact (φ.injective huw) ▸ hu
        · obtain ⟨u, hu, huw⟩ := this.mpr (Or.inr (φ.apply_symm_apply w₂))
          exact (φ.injective huw) ▸ hu
    · rintro ⟨u, v, huv, rfl⟩
      refine ⟨φ u, φ v, φ.map_rel_iff.mpr huv, ?_⟩
      ext w; simp

end HypergraphIso

/-- The underlying graded `k`-vector space of the 2-step nilpotent `L_∞`-algebra `L(G)` attached
to a simple hypergraph `G` (Aldi–Bevins 2024, Def. 6). Vertices lie in degree `0` and each
`m`-edge lies in degree `2 - m`. -/
@[ext]
structure DaniMainkarHypergraph (k : Type u) [Field k] {V : Type u}
    (G : SimpleHypergraph V) : Type u where
  /-- Coordinate on vertices (degree `0`). -/
  vert : V → k
  /-- Coordinate on hyperedges (edge `e` lies in degree `2 - |e|`). -/
  edge : G.Edge → k

namespace DaniMainkarHypergraph

section Module

variable {k : Type u} [Field k] {V : Type u} {G : SimpleHypergraph V}

/-- Zero element of `L(G)`. -/
instance : Zero (DaniMainkarHypergraph k G) := ⟨⟨0, 0⟩⟩
/-- Componentwise addition on `L(G)`. -/
instance : Add (DaniMainkarHypergraph k G) := ⟨fun x y ↦ ⟨x.vert + y.vert, x.edge + y.edge⟩⟩
/-- Componentwise negation on `L(G)`. -/
instance : Neg (DaniMainkarHypergraph k G) := ⟨fun x ↦ ⟨-x.vert, -x.edge⟩⟩
/-- Componentwise subtraction on `L(G)`. -/
instance : Sub (DaniMainkarHypergraph k G) := ⟨fun x y ↦ ⟨x.vert - y.vert, x.edge - y.edge⟩⟩
/-- Componentwise scalar multiplication on `L(G)`. -/
instance : SMul k (DaniMainkarHypergraph k G) := ⟨fun r x ↦ ⟨r • x.vert, r • x.edge⟩⟩
/-- Componentwise `ℕ`-multiplication on `L(G)`. -/
instance : SMul ℕ (DaniMainkarHypergraph k G) := ⟨fun n x ↦ ⟨n • x.vert, n • x.edge⟩⟩
/-- Componentwise `ℤ`-multiplication on `L(G)`. -/
instance : SMul ℤ (DaniMainkarHypergraph k G) := ⟨fun z x ↦ ⟨z • x.vert, z • x.edge⟩⟩

/-- Vertex part of `0`. -/
@[simp] lemma zero_vert : (0 : DaniMainkarHypergraph k G).vert = 0 := rfl
/-- Edge part of `0`. -/
@[simp] lemma zero_edge : (0 : DaniMainkarHypergraph k G).edge = 0 := rfl
/-- Vertex part of a sum. -/
@[simp] lemma add_vert (x y : DaniMainkarHypergraph k G) : (x + y).vert = x.vert + y.vert := rfl
/-- Edge part of a sum. -/
@[simp] lemma add_edge (x y : DaniMainkarHypergraph k G) : (x + y).edge = x.edge + y.edge := rfl
/-- Vertex part of a negation. -/
@[simp] lemma neg_vert (x : DaniMainkarHypergraph k G) : (-x).vert = -x.vert := rfl
/-- Edge part of a negation. -/
@[simp] lemma neg_edge (x : DaniMainkarHypergraph k G) : (-x).edge = -x.edge := rfl
/-- Vertex part of a difference. -/
@[simp] lemma sub_vert (x y : DaniMainkarHypergraph k G) : (x - y).vert = x.vert - y.vert := rfl
/-- Edge part of a difference. -/
@[simp] lemma sub_edge (x y : DaniMainkarHypergraph k G) : (x - y).edge = x.edge - y.edge := rfl
/-- Vertex part of a scalar multiple. -/
@[simp] lemma smul_vert (r : k) (x : DaniMainkarHypergraph k G) : (r • x).vert = r • x.vert := rfl
/-- Edge part of a scalar multiple. -/
@[simp] lemma smul_edge (r : k) (x : DaniMainkarHypergraph k G) : (r • x).edge = r • x.edge := rfl
/-- Vertex part of an `ℕ`-multiple. -/
@[simp] lemma nsmul_vert (n : ℕ) (x : DaniMainkarHypergraph k G) : (n • x).vert = n • x.vert := rfl
/-- Edge part of an `ℕ`-multiple. -/
@[simp] lemma nsmul_edge (n : ℕ) (x : DaniMainkarHypergraph k G) : (n • x).edge = n • x.edge := rfl
/-- Vertex part of a `ℤ`-multiple. -/
@[simp] lemma zsmul_vert (z : ℤ) (x : DaniMainkarHypergraph k G) : (z • x).vert = z • x.vert := rfl
/-- Edge part of a `ℤ`-multiple. -/
@[simp] lemma zsmul_edge (z : ℤ) (x : DaniMainkarHypergraph k G) : (z • x).edge = z • x.edge := rfl

/-- `L(G)` is an additive commutative group (componentwise). -/
instance : AddCommGroup (DaniMainkarHypergraph k G) :=
  { add_assoc := fun _ _ _ ↦ by ext <;> simp [add_assoc]
    zero_add := fun _ ↦ by ext <;> simp
    add_zero := fun _ ↦ by ext <;> simp
    nsmul := (· • ·)
    nsmul_zero := fun _ ↦ by ext <;> simp
    nsmul_succ := fun n x ↦ by ext <;> simp [add_mul]
    zsmul := (· • ·)
    zsmul_zero' := fun _ ↦ by ext <;> simp
    zsmul_succ' := fun n x ↦ by ext <;> simp [Nat.cast_add, add_mul]
    zsmul_neg' := fun n x ↦ by ext <;> (simp [Int.negSucc_eq]; ring)
    neg_add_cancel := fun _ ↦ by ext <;> simp
    add_comm := fun _ _ ↦ by ext <;> simp [add_comm]
    sub_eq_add_neg := fun _ _ ↦ by ext <;> simp [sub_eq_add_neg] }

/-- `L(G)` is a `k`-vector space (componentwise). -/
instance : Module k (DaniMainkarHypergraph k G) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

/-- Helper: `vert` commutes with finite sums. -/
lemma sum_vert {ι : Type*} (s : Finset ι) (g : ι → DaniMainkarHypergraph k G) :
    (∑ i ∈ s, g i).vert = ∑ i ∈ s, (g i).vert := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, add_vert, ih, Finset.sum_insert ha]

/-- Helper: `edge` commutes with finite sums. -/
lemma sum_edge {ι : Type*} (s : Finset ι) (g : ι → DaniMainkarHypergraph k G) :
    (∑ i ∈ s, g i).edge = ∑ i ∈ s, (g i).edge := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, add_edge, ih, Finset.sum_insert ha]

/-- Canonical vertex generator `x_v` of `DaniMainkarHypergraph k G`. -/
noncomputable def vertGen (k : Type u) [Field k] {V : Type u} (G : SimpleHypergraph V) (v : V) :
    DaniMainkarHypergraph k G := by
  classical exact ⟨Pi.single v 1, 0⟩

/-- Canonical hyperedge generator `x_e` of `DaniMainkarHypergraph k G`. -/
noncomputable def edgeGen (k : Type u) [Field k] {V : Type u} (G : SimpleHypergraph V)
    (e : G.Edge) : DaniMainkarHypergraph k G := by
  classical exact ⟨0, Pi.single e 1⟩

/-- Vertex coordinates of the vertex generator `x_v`: the indicator of `v`. -/
@[simp] lemma vertGen_vert (v w : V) :
    (vertGen k G v).vert w = open scoped Classical in if w = v then 1 else 0 := by
  classical
  change Pi.single (M := fun _ : V ↦ k) v 1 w = if w = v then 1 else 0
  simp [Pi.single_apply]

/-- The vertex generator `x_v` has no edge part. -/
@[simp] lemma vertGen_edge (v : V) (e : G.Edge) : (vertGen k G v).edge e = 0 := rfl

/-- The edge generator `x_e` has no vertex part. -/
@[simp] lemma edgeGen_vert (e : G.Edge) (v : V) : (edgeGen k G e).vert v = 0 := rfl

/-- Edge coordinates of the edge generator `x_e`: the indicator of `e`. -/
@[simp] lemma edgeGen_edge (e e' : G.Edge) :
    (edgeGen k G e).edge e' = open scoped Classical in if e' = e then 1 else 0 := by
  classical
  change Pi.single (M := fun _ : G.Edge ↦ k) e 1 e' = if e' = e then 1 else 0
  simp [Pi.single_apply]

/-- The commutator/edge submodule `{ x ∈ L(G) | x.vert = 0 }`. -/
def edgeSubmodule (k : Type u) [Field k] {V : Type u} (G : SimpleHypergraph V) :
    Submodule k (DaniMainkarHypergraph k G) where
  carrier := { x | x.vert = 0 }
  add_mem' {a b} ha hb := by change a.vert + b.vert = 0; rw [ha, hb, add_zero]
  zero_mem' := rfl
  smul_mem' r a ha := by change r • a.vert = 0; rw [ha, smul_zero]

/-- Membership in `edgeSubmodule k G`. -/
@[simp] lemma mem_edgeSubmodule_iff (x : DaniMainkarHypergraph k G) :
    x ∈ edgeSubmodule k G ↔ x.vert = 0 := Iff.rfl

/-- The degree-`d` homogeneous component of `L(G)`. Vertices lie in degree `0` and each edge `e`
lies in degree `2 - |e|`. -/
def gradedComp (k : Type u) [Field k] {V : Type u} (G : SimpleHypergraph V) (d : ℤ) :
    Submodule k (DaniMainkarHypergraph k G) where
  carrier := { x | (d ≠ 0 → x.vert = 0) ∧ ∀ e : G.Edge, 2 - (e.val.card : ℤ) ≠ d → x.edge e = 0 }
  add_mem' {a b} ha hb :=
    ⟨fun hd ↦ by change a.vert + b.vert = 0; rw [ha.1 hd, hb.1 hd, add_zero],
     fun e he ↦ by change a.edge e + b.edge e = 0; rw [ha.2 e he, hb.2 e he, add_zero]⟩
  zero_mem' := ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  smul_mem' r a ha :=
    ⟨fun hd ↦ by change r • a.vert = 0; rw [ha.1 hd, smul_zero],
     fun e he ↦ by change r * a.edge e = 0; rw [ha.2 e he, mul_zero]⟩

/-- Every vertex generator lies in degree `0`. -/
lemma vertGen_mem_gradedComp (v : V) : vertGen k G v ∈ gradedComp k G 0 :=
  ⟨fun hd ↦ (hd rfl).elim, fun _ _ ↦ rfl⟩

/-- Every edge generator `x_e` lies in degree `2 - |e|`. -/
lemma edgeGen_mem_gradedComp (e : G.Edge) :
    edgeGen k G e ∈ gradedComp k G (2 - (e.val.card : ℤ)) := by
  classical
  refine ⟨fun _ ↦ rfl, fun e' he' ↦ ?_⟩
  have hne : e' ≠ e := fun h ↦ he' (by rw [h])
  simp [edgeGen, hne]

/-- Canonical linear equivalence between `DaniMainkarHypergraph k G` and `V ⊕ G.Edge → k`. -/
def equivFun (k : Type u) [Field k] {V : Type u} (G : SimpleHypergraph V) :
    DaniMainkarHypergraph k G ≃ₗ[k] (V ⊕ G.Edge → k) where
  toFun x := Sum.elim x.vert x.edge
  invFun g := ⟨fun v ↦ g (Sum.inl v), fun e ↦ g (Sum.inr e)⟩
  left_inv _ := rfl
  right_inv g := funext fun s ↦ by cases s <;> rfl
  map_add' _ _ := funext fun s ↦ by cases s <;> rfl
  map_smul' _ _ := funext fun s ↦ by cases s <;> rfl

/-- Canonical `k`-basis of `DaniMainkarHypergraph k G` indexed by `V ⊕ G.Edge`. -/
noncomputable def basis (k : Type u) [Field k] {V : Type u} [Fintype V] (G : SimpleHypergraph V) :
    Module.Basis (V ⊕ G.Edge) k (DaniMainkarHypergraph k G) :=
  Module.Basis.ofEquivFun (equivFun k G)

/-- `basis` evaluates to `vertGen` on `Sum.inl v`. -/
lemma basis_inl [Fintype V] (v : V) : basis k G (Sum.inl v) = vertGen k G v := by
  classical
  apply (equivFun k G).injective
  funext s
  have h1 : equivFun k G (basis k G (Sum.inl v)) =
      Pi.single (M := fun _ : V ⊕ G.Edge ↦ k) (Sum.inl v) 1 := by
    simp [basis]
  rw [h1]
  cases s with
  | inl w =>
    change Pi.single (M := fun _ : V ⊕ G.Edge ↦ k) (Sum.inl v) 1 (Sum.inl w) =
      (vertGen k G v).vert w
    simp [Pi.single_apply]
  | inr e =>
    change Pi.single (M := fun _ : V ⊕ G.Edge ↦ k) (Sum.inl v) 1 (Sum.inr e) =
      (vertGen k G v).edge e
    simp

/-- `basis` evaluates to `edgeGen` on `Sum.inr e`. -/
lemma basis_inr [Fintype V] (e : G.Edge) : basis k G (Sum.inr e) = edgeGen k G e := by
  classical
  apply (equivFun k G).injective
  funext s
  have h1 : equivFun k G (basis k G (Sum.inr e)) =
      Pi.single (M := fun _ : V ⊕ G.Edge ↦ k) (Sum.inr e) 1 := by
    simp [basis]
  rw [h1]
  cases s with
  | inl w =>
    change Pi.single (M := fun _ : V ⊕ G.Edge ↦ k) (Sum.inr e) 1 (Sum.inl w) =
      (edgeGen k G e).vert w
    simp
  | inr e' =>
    change Pi.single (M := fun _ : V ⊕ G.Edge ↦ k) (Sum.inr e) 1 (Sum.inr e') =
      (edgeGen k G e).edge e'
    simp [Pi.single_apply]

/-- Dimension of `DaniMainkarHypergraph k G`. -/
lemma finrank_eq [Fintype V] :
    Module.finrank k (DaniMainkarHypergraph k G) = Fintype.card V + G.edges.card := by
  rw [Module.finrank_eq_card_basis (basis k G), Fintype.card_sum, Fintype.card_coe]

/-- Dimension of `edgeSubmodule k G`. -/
lemma finrank_edgeSubmodule :
    Module.finrank k (edgeSubmodule k G) = G.edges.card := by
  let e : edgeSubmodule k G ≃ₗ[k] (G.Edge → k) :=
    { toFun := fun x ↦ x.val.edge
      invFun := fun g ↦ ⟨⟨0, g⟩, rfl⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
        ext i
        · exact congrFun hx.symm i
        · rfl)
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_pi k, Fintype.card_coe]

/-- The `m`-ary alternating `L_∞`-bracket `l_m : ∧^m L(G) → L(G)` (Aldi–Bevins 2024, Def. 6). -/
noncomputable def bracket (k : Type u) [Field k] {V : Type u} [LinearOrder V]
    (G : SimpleHypergraph V) (m : ℕ) :
    DaniMainkarHypergraph k G [⋀^Fin m]→ₗ[k] DaniMainkarHypergraph k G where
  toFun x :=
    ⟨0, fun e ↦ if h : e.val.card = m then
      (Matrix.of fun i j : Fin m ↦ (x i).vert (e.val.orderEmbOfFin h j)).det else 0⟩
  map_update_add' x i a b := by
    ext v
    · simp
    · dsimp only [add_edge, Pi.add_apply]
      split_ifs with h
      · let M : Matrix (Fin m) (Fin m) k :=
          Matrix.of fun p q ↦ (x p).vert (v.val.orderEmbOfFin h q)
        let ra : Fin m → k := fun q ↦ a.vert (v.val.orderEmbOfFin h q)
        let rb : Fin m → k := fun q ↦ b.vert (v.val.orderEmbOfFin h q)
        have h1 : Matrix.of (fun p q : Fin m ↦ (Function.update x i (a + b) p).vert
            (v.val.orderEmbOfFin h q)) = Matrix.updateRow M i (ra + rb) := by
          ext p q; by_cases hp : p = i
          · subst hp; rw [Matrix.of_apply, Function.update_self, Matrix.updateRow_self]; rfl
          · rw [Matrix.of_apply, Function.update_of_ne hp, Matrix.updateRow_ne hp]; rfl
        have h2 : Matrix.of (fun p q : Fin m ↦ (Function.update x i a p).vert
            (v.val.orderEmbOfFin h q)) = Matrix.updateRow M i ra := by
          ext p q; by_cases hp : p = i
          · subst hp; rw [Matrix.of_apply, Function.update_self, Matrix.updateRow_self]
          · rw [Matrix.of_apply, Function.update_of_ne hp, Matrix.updateRow_ne hp]; rfl
        have h3 : Matrix.of (fun p q : Fin m ↦ (Function.update x i b p).vert
            (v.val.orderEmbOfFin h q)) = Matrix.updateRow M i rb := by
          ext p q; by_cases hp : p = i
          · subst hp; rw [Matrix.of_apply, Function.update_self, Matrix.updateRow_self]
          · rw [Matrix.of_apply, Function.update_of_ne hp, Matrix.updateRow_ne hp]; rfl
        rw [h1, h2, h3]
        convert Matrix.det_updateRow_add M i ra rb
      · simp
  map_update_smul' x i r a := by
    ext v
    · simp
    · dsimp only [smul_edge, Pi.smul_apply, smul_eq_mul]
      split_ifs with h
      · let M : Matrix (Fin m) (Fin m) k :=
          Matrix.of fun p q ↦ (x p).vert (v.val.orderEmbOfFin h q)
        let ra : Fin m → k := fun q ↦ a.vert (v.val.orderEmbOfFin h q)
        have h1 : Matrix.of (fun p q : Fin m ↦ (Function.update x i (r • a) p).vert
            (v.val.orderEmbOfFin h q)) = Matrix.updateRow M i (r • ra) := by
          ext p q; by_cases hp : p = i
          · subst hp; rw [Matrix.of_apply, Function.update_self, Matrix.updateRow_self]; rfl
          · rw [Matrix.of_apply, Function.update_of_ne hp, Matrix.updateRow_ne hp]; rfl
        have h2 : Matrix.of (fun p q : Fin m ↦ (Function.update x i a p).vert
            (v.val.orderEmbOfFin h q)) = Matrix.updateRow M i ra := by
          ext p q; by_cases hp : p = i
          · subst hp; rw [Matrix.of_apply, Function.update_self, Matrix.updateRow_self]
          · rw [Matrix.of_apply, Function.update_of_ne hp, Matrix.updateRow_ne hp]; rfl
        rw [h1, h2]; convert Matrix.det_updateRow_smul M i r ra
      · simp
  map_eq_zero_of_eq' x i j hij hne := by
    ext v
    · rfl
    · dsimp only [zero_edge, Pi.zero_apply]
      split_ifs with h
      · exact Matrix.det_zero_of_row_eq hne (by funext q; simp [hij])
      · rfl

/-- The multibracket of `L(G)` has zero vertex part (it lands in the edge ideal). -/
@[simp]
lemma bracket_vert [LinearOrder V] (m : ℕ) (x : Fin m → DaniMainkarHypergraph k G) :
    (bracket k G m x).vert = 0 := rfl

/-- Edge coordinate of `bracket k G m x` for an `m`-edge `e`. -/
lemma bracket_edge_of_card_eq [LinearOrder V] (m : ℕ)
    (x : Fin m → DaniMainkarHypergraph k G) (e : G.Edge) (h : e.val.card = m) :
    (bracket k G m x).edge e =
      Matrix.det (fun i j : Fin m ↦ (x i).vert (e.val.orderEmbOfFin h j)) :=
  dite_eq_left h

/-- Edge coordinate of `bracket k G m x` vanishes when `|e| ≠ m`. -/
lemma bracket_edge_of_card_ne [LinearOrder V] (m : ℕ)
    (x : Fin m → DaniMainkarHypergraph k G) (e : G.Edge) (h : e.val.card ≠ m) :
    (bracket k G m x).edge e = 0 :=
  dite_eq_right h

/-- Every bracket output lies in `edgeSubmodule k G`. -/
lemma bracket_mem_edgeSubmodule [LinearOrder V] (m : ℕ)
    (x : Fin m → DaniMainkarHypergraph k G) :
    bracket k G m x ∈ edgeSubmodule k G := rfl

/-- The `0`-ary bracket vanishes identically because all hyperedges are nonempty. -/
lemma bracket_zero [LinearOrder V] (x : Fin 0 → DaniMainkarHypergraph k G) :
    bracket k G 0 x = 0 := by
  ext i
  · rfl
  · exact bracket_edge_of_card_ne 0 x i
      (Nat.pos_iff_ne_zero.mp (Finset.card_pos.mpr (G.nonempty_of_mem i.val i.property)))

/-- Evaluating `bracket m` on the sorted vertex generators of an `m`-edge `e` returns `edgeGen e`.
-/
lemma bracket_vertGen_orderEmb [LinearOrder V] {m : ℕ} (e : G.Edge) (h : e.val.card = m) :
    bracket k G m (fun i : Fin m ↦ vertGen k G (e.val.orderEmbOfFin h i)) = edgeGen k G e := by
  classical
  ext v
  · simp
  · rw [edgeGen_edge]
    by_cases he' : v.val.card = m
    · rw [bracket_edge_of_card_eq m _ v he']
      by_cases hve : v = e
      · subst hve; simp only [↓reduceIte]
        have hmat : (fun i j : Fin m ↦ (vertGen k G (v.val.orderEmbOfFin h i)).vert
            (v.val.orderEmbOfFin h j)) = (1 : Matrix (Fin m) (Fin m) k) := by
          funext i j; simp [Matrix.one_apply, (v.val.orderEmbOfFin h).injective.eq_iff, eq_comm]
        rw [hmat, Matrix.det_one]
      · simp only [hve, ↓reduceIte]
        have hnot : ¬(v.val ⊆ e.val) := fun hsub ↦ hve (Subtype.ext
          (Finset.eq_of_subset_of_card_le hsub (by rw [h, he'])))
        obtain ⟨w, hwv, hwe⟩ := Finset.not_subset.mp hnot
        have hw_rng : w ∈ Set.range (v.val.orderEmbOfFin he') := by
          rw [Finset.range_orderEmbOfFin]; exact hwv
        obtain ⟨j, hj⟩ := hw_rng
        refine Matrix.det_eq_zero_of_column_eq_zero j fun i ↦ ?_
        have hne : v.val.orderEmbOfFin he' j ≠ e.val.orderEmbOfFin h i := fun heq ↦
          hwe (by rw [← hj, heq]; exact Finset.orderEmbOfFin_mem e.val h i)
        simp [hne]
    · rw [bracket_edge_of_card_ne m _ v he', ite_eq_right (fun heq ↦ he' (by rw [heq]; exact h))]

/-- 2-step nilpotency of `L(G)` (Aldi–Bevins 2024, eq. (2)):
`l_m(..., l_j(...), ...) = 0` for all `m, j ≥ 0`. -/
theorem bracket_twoStep_nilpotent [LinearOrder V] (m j : ℕ) (i : Fin m)
    (x : Fin m → DaniMainkarHypergraph k G) (y : Fin j → DaniMainkarHypergraph k G) :
    bracket k G m (Function.update x i (bracket k G j y)) = 0 := by
  ext v
  · rfl
  · by_cases h : v.val.card = m
    · rw [bracket_edge_of_card_eq m _ v h]
      exact Matrix.det_eq_zero_of_row_eq_zero i fun q ↦ by simp
    · exact bracket_edge_of_card_ne m _ v h

/-- The commutator `l(L(G)) = ∑_{m ≥ 1} l_m(L(G), ..., L(G))` equals `edgeSubmodule k G`. -/
theorem commutatorSubmodule_eq_edgeSubmodule [Finite V] [LinearOrder V] :
    (⨆ m : ℕ, Submodule.span k (Set.range (bracket k G m))) = edgeSubmodule k G := by
  let _ := Fintype.ofFinite V
  classical
  apply le_antisymm
  · refine iSup_le fun m ↦ Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩; exact bracket_mem_edgeSubmodule m x
  · intro x hx
    have hsum : x = ∑ e : G.Edge, x.edge e • edgeGen k G e := by
      ext i
      · rw [sum_vert, Finset.sum_apply]; simp [edgeGen, show x.vert = 0 from hx]
      · rw [sum_edge, Finset.sum_apply]; simp [edgeGen, Pi.single_apply]
    rw [hsum]
    refine Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ _ ?_
    refine Submodule.mem_iSup_of_mem e.val.card ?_
    refine Submodule.subset_span ⟨fun i ↦ vertGen k G (e.val.orderEmbOfFin rfl i), ?_⟩
    exact bracket_vertGen_orderEmb e rfl

end Module

end DaniMainkarHypergraph

/-- A graded `L_∞`-algebra isomorphism between `DaniMainkarHypergraph k G` and
`DaniMainkarHypergraph k H` (Aldi–Bevins 2024, §2). -/
structure LInfEquiv (k : Type u) [Field k] {V W : Type u} [LinearOrder V] [LinearOrder W]
    (G : SimpleHypergraph V) (H : SimpleHypergraph W) where
  /-- Underlying `k`-linear equivalence. -/
  toLinearEquiv : DaniMainkarHypergraph k G ≃ₗ[k] DaniMainkarHypergraph k H
  /-- Preserves and reflects every homogeneous graded component. -/
  mapGradedComp' : ∀ (d : ℤ) (x : DaniMainkarHypergraph k G),
    x ∈ DaniMainkarHypergraph.gradedComp k G d ↔
      toLinearEquiv x ∈ DaniMainkarHypergraph.gradedComp k H d
  /-- Intertwines all `m`-ary `L_∞`-brackets. -/
  mapBracket' : ∀ (m : ℕ) (x : Fin m → DaniMainkarHypergraph k G),
    toLinearEquiv (DaniMainkarHypergraph.bracket k G m x) =
      DaniMainkarHypergraph.bracket k H m (toLinearEquiv ∘ x)

namespace LInfEquiv

open DaniMainkarHypergraph

variable {k : Type u} [Field k] {V W : Type u} [LinearOrder V] [LinearOrder W]
variable {G : SimpleHypergraph V} {H : SimpleHypergraph W}

/-- Preserve and reflect homogeneous graded components. -/
lemma map_gradedComp (φ : LInfEquiv k G H) (d : ℤ) (x : DaniMainkarHypergraph k G) :
    x ∈ gradedComp k G d ↔ φ.toLinearEquiv x ∈ gradedComp k H d :=
  φ.mapGradedComp' d x

/-- Intertwine all `m`-ary brackets. -/
lemma map_bracket (φ : LInfEquiv k G H) (m : ℕ) (x : Fin m → DaniMainkarHypergraph k G) :
    φ.toLinearEquiv (bracket k G m x) = bracket k H m (φ.toLinearEquiv ∘ x) :=
  φ.mapBracket' m x

/-- Inverse `L_∞`-algebra isomorphism. -/
def symm (φ : LInfEquiv k G H) : LInfEquiv k H G where
  toLinearEquiv := φ.toLinearEquiv.symm
  mapGradedComp' d y := by
    simpa using (φ.map_gradedComp d (φ.toLinearEquiv.symm y)).symm
  mapBracket' m y := φ.toLinearEquiv.injective <| by
    rw [φ.toLinearEquiv.apply_symm_apply, φ.map_bracket]
    congr 1; funext i; exact (φ.toLinearEquiv.apply_symm_apply (y i)).symm

/-- Permutation sorting the image of an edge `e` under a vertex bijection `σ`. -/
noncomputable def edgeSortPerm (σ : V ≃ W) (e : Finset V) (m : ℕ)
    (h1 : e.card = m) (h2 : (e.map σ.toEmbedding).card = m) : Equiv.Perm (Fin m) :=
  let memSymm : ∀ w : { w : W // w ∈ e.map σ.toEmbedding },
      σ.symm w.val ∈ Set.range (e.orderEmbOfFin h1) := fun w ↦ by
    rw [Finset.range_orderEmbOfFin]
    obtain ⟨v, hv, hvw⟩ := Finset.mem_map.mp w.property
    exact (σ.injective (hvw.trans (σ.apply_symm_apply w.val).symm)) ▸ hv
  let memImg : ∀ w : { w : W // w ∈ e.map σ.toEmbedding },
      w.val ∈ Set.range ((e.map σ.toEmbedding).orderEmbOfFin h2) := fun w ↦ by
    rw [Finset.range_orderEmbOfFin]; exact w.property
  let e1 : Fin m ≃ { w : W // w ∈ e.map σ.toEmbedding } :=
    { toFun := fun i ↦ ⟨σ (e.orderEmbOfFin h1 i),
        Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem e h1 i)⟩
      invFun := fun w ↦ (memSymm w).choose
      left_inv := fun i ↦ (e.orderEmbOfFin h1).injective <| σ.injective <| by
        have hspec := (memSymm ⟨σ (e.orderEmbOfFin h1 i),
          Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem e h1 i)⟩).choose_spec
        dsimp only at hspec ⊢
        rw [hspec, σ.apply_symm_apply]
      right_inv := fun w ↦ Subtype.ext <| by
        have hspec := (memSymm w).choose_spec
        dsimp only; rw [hspec, σ.apply_symm_apply] }
  let e2 : Fin m ≃ { w : W // w ∈ e.map σ.toEmbedding } :=
    { toFun := fun j ↦ ⟨(e.map σ.toEmbedding).orderEmbOfFin h2 j,
        Finset.orderEmbOfFin_mem _ h2 j⟩
      invFun := fun w ↦ (memImg w).choose
      left_inv := fun j ↦ ((e.map σ.toEmbedding).orderEmbOfFin h2).injective <|
        (memImg ⟨(e.map σ.toEmbedding).orderEmbOfFin h2 j,
          Finset.orderEmbOfFin_mem _ h2 j⟩).choose_spec
      right_inv := fun w ↦ Subtype.ext (memImg w).choose_spec }
  e1.trans e2.symm

/-- Specification of `edgeSortPerm`. -/
lemma edgeSortPerm_spec (σ : V ≃ W) (e : Finset V) (m : ℕ)
    (h1 : e.card = m) (h2 : (e.map σ.toEmbedding).card = m) (i : Fin m) :
    (e.map σ.toEmbedding).orderEmbOfFin h2 (edgeSortPerm σ e m h1 h2 i) =
      σ (e.orderEmbOfFin h1 i) := by
  have hmem : σ (e.orderEmbOfFin h1 i) ∈ Set.range ((e.map σ.toEmbedding).orderEmbOfFin h2) := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_map_of_mem σ.toEmbedding (Finset.orderEmbOfFin_mem e h1 i)
  exact hmem.choose_spec

/-- Sign factor `sign(edgeSortPerm) ∈ {±1}` in `k`. -/
noncomputable def edgeSortSign (k : Type u) [Field k] (σ : V ≃ W) (e : Finset V) : k :=
  ((Equiv.Perm.sign (edgeSortPerm σ e e.card rfl (Finset.card_map _)) : ℤ) : k)

/-- `edgeSortSign` squares to `1`. -/
lemma edgeSortSign_mul_self (k : Type u) [Field k] (σ : V ≃ W) (e : Finset V) :
    edgeSortSign k σ e * edgeSortSign k σ e = 1 := by
  unfold edgeSortSign
  rcases Int.units_eq_one_or
      (Equiv.Perm.sign (edgeSortPerm σ e e.card rfl (Finset.card_map _))) with h | h <;>
    rw [h] <;> simp

/-- `edgeSortSign` is nonzero. -/
lemma edgeSortSign_ne_zero (k : Type u) [Field k] (σ : V ≃ W) (e : Finset V) :
    edgeSortSign k σ e ≠ 0 := fun h0 ↦ by
  have h1 := edgeSortSign_mul_self k σ e
  rw [h0, zero_mul] at h1; exact zero_ne_one h1

/-- A hypergraph isomorphism induces a graded `L_∞`-algebra isomorphism over every field `k`. -/
noncomputable def ofHypergraphIso (k : Type u) [Field k] (φ : G ≃h H) : LInfEquiv k G H :=
  let σ := φ.toEquiv
  let eMap : G.Edge ≃ H.Edge :=
    { toFun := fun e ↦ ⟨e.val.map σ.toEmbedding, (φ.map_mem_edges_iff e.val).mpr e.property⟩
      invFun := fun e' ↦ ⟨e'.val.map σ.symm.toEmbedding,
        (φ.symm.map_mem_edges_iff e'.val).mpr e'.property⟩
      left_inv := fun e ↦ Subtype.ext (by ext v; simp)
      right_inv := fun e' ↦ Subtype.ext (by ext w; simp) }
  let lin : DaniMainkarHypergraph k G ≃ₗ[k] DaniMainkarHypergraph k H :=
    { toFun := fun x ↦ ⟨fun w ↦ x.vert (σ.symm w),
        fun e' ↦ edgeSortSign k σ (eMap.symm e').val * x.edge (eMap.symm e')⟩
      invFun := fun y ↦ ⟨fun v ↦ y.vert (σ v),
        fun e ↦ edgeSortSign k σ e.val * y.edge (eMap e)⟩
      left_inv := fun x ↦ by
        ext i
        · simp
        · dsimp only
          rw [eMap.symm_apply_apply, ← mul_assoc, edgeSortSign_mul_self, one_mul]
      right_inv := fun y ↦ by
        ext j
        · simp
        · dsimp only
          rw [← mul_assoc, edgeSortSign_mul_self, one_mul, eMap.apply_symm_apply]
      map_add' := fun _ _ ↦ by ext <;> [rfl; exact mul_add _ _ _]
      map_smul' := fun r x ↦ by
        ext i
        · rfl
        · exact mul_left_comm (edgeSortSign k σ (eMap.symm i).val) r (x.edge (eMap.symm i)) }
  { toLinearEquiv := lin
    mapGradedComp' := fun d x ↦ by
      constructor
      · rintro ⟨hv, he⟩
        refine ⟨fun hd ↦ funext fun w ↦ by
          change x.vert (σ.symm w) = 0; rw [hv hd]; rfl, fun e' he' ↦ ?_⟩
        have hcard : (eMap.symm e').val.card = e'.val.card := Finset.card_map _
        change edgeSortSign k σ (eMap.symm e').val * x.edge (eMap.symm e') = 0
        rw [he (eMap.symm e') (by rwa [hcard]), mul_zero]
      · rintro ⟨hv, he⟩
        refine ⟨fun hd ↦ funext fun v ↦ ?_, fun e he' ↦ ?_⟩
        · have h := congrFun (hv hd) (σ v)
          change x.vert (σ.symm (σ v)) = 0 at h
          simpa using h
        · have hcard : (eMap e).val.card = e.val.card := Finset.card_map _
          have h := he (eMap e) (by rwa [hcard])
          change edgeSortSign k σ (eMap.symm (eMap e)).val * x.edge (eMap.symm (eMap e)) = 0 at h
          rw [eMap.symm_apply_apply] at h
          exact (mul_eq_zero.mp h).resolve_left (edgeSortSign_ne_zero k σ e.val)
    mapBracket' := fun m x ↦ by
      ext j
      · rfl
      · let e : G.Edge := eMap.symm j
        have hj_eq : j.val = e.val.map σ.toEmbedding := by
          have := congrArg Subtype.val (eMap.apply_symm_apply j)
          exact this.symm
        have hcard_eq : e.val.card = j.val.card := by
          rw [hj_eq, Finset.card_map]
        by_cases hm : j.val.card = m
        · have hm_e : e.val.card = m := hcard_eq.trans hm
          change edgeSortSign k σ e.val * (bracket k G m x).edge e =
            (bracket k H m (lin ∘ x)).edge j
          rw [bracket_edge_of_card_eq m x e hm_e, bracket_edge_of_card_eq m _ j hm]
          let π := edgeSortPerm σ e.val e.val.card rfl (Finset.card_map _)
          let castE : Fin m ≃ Fin e.val.card := finCongr hm_e.symm
          let πm : Equiv.Perm (Fin m) := (castE.trans π).trans castE.symm
          have hperm : ∀ i : Fin m,
              j.val.orderEmbOfFin hm (πm i) = σ (e.val.orderEmbOfFin hm_e i) := fun i ↦ by
            have hspec := edgeSortPerm_spec σ e.val e.val.card rfl (Finset.card_map _) (castE i)
            have h1 : (e.val.map σ.toEmbedding).orderEmbOfFin (Finset.card_map _)
                (π (castE i)) = j.val.orderEmbOfFin hm (πm i) := by
              have hgen : ∀ (A B : Finset W) (_ : A = B) (p q : ℕ) (hA : A.card = p)
                  (hB : B.card = q) (hpq : p = q) (r : Fin p),
                  A.orderEmbOfFin hA r = B.orderEmbOfFin hB (finCongr hpq r) := by
                intro A B hAB p q hA hB hpq r; subst hAB; subst hpq; rfl
              exact hgen _ _ hj_eq.symm _ _ _ _ hm_e (π (castE i))
            have h2 : e.val.orderEmbOfFin rfl (castE i) = e.val.orderEmbOfFin hm_e i := by
              have hgen : ∀ (A : Finset V) (p q : ℕ) (hA : A.card = p) (hB : A.card = q)
                  (hpq : q = p) (r : Fin q),
                  A.orderEmbOfFin hA (finCongr hpq r) = A.orderEmbOfFin hB r := by
                intro A p q hA hB hpq r; subst hpq; rfl
              exact hgen _ _ _ _ _ hm_e.symm i
            rw [← h1, hspec, h2]
          let M : Matrix (Fin m) (Fin m) k :=
            Matrix.of fun i r ↦ (x i).vert (σ.symm (j.val.orderEmbOfFin hm r))
          have hmat : Matrix.of (fun i r : Fin m ↦ (x i).vert (e.val.orderEmbOfFin hm_e r)) =
              M.submatrix id πm := by
            ext i r; simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, M]
            rw [hperm r, σ.symm_apply_apply]
          have hdet : (M.submatrix id πm).det = ((Equiv.Perm.sign πm : ℤ) : k) * M.det := by
            simpa [Units.smul_def, zsmul_eq_mul] using Matrix.det_permute' πm M
          have htarget : Matrix.of (fun i r : Fin m ↦
              (lin (x i)).vert (j.val.orderEmbOfFin hm r)) = M := rfl
          change edgeSortSign k σ e.val *
            (Matrix.of fun i r : Fin m ↦ (x i).vert (e.val.orderEmbOfFin hm_e r)).det =
            (Matrix.of fun i r : Fin m ↦ (lin (x i)).vert (j.val.orderEmbOfFin hm r)).det
          rw [hmat, hdet, htarget]
          have hsgn_eq : (Equiv.Perm.sign πm : ℤ) = Equiv.Perm.sign π := by
            rw [show πm = castE.symm.permCongr π from rfl, Equiv.Perm.sign_permCongr]
          rw [hsgn_eq, ← mul_assoc]
          have h1 : edgeSortSign k σ e.val * ((Equiv.Perm.sign π : ℤ) : k) = 1 :=
            edgeSortSign_mul_self k σ e.val
          rw [h1, one_mul]
        · have hm_e : e.val.card ≠ m := fun he ↦ hm (hcard_eq.symm.trans he)
          change edgeSortSign k σ e.val * (bracket k G m x).edge e =
            (bracket k H m (lin ∘ x)).edge j
          rw [bracket_edge_of_card_ne m x e hm_e, bracket_edge_of_card_ne m _ j hm, mul_zero] }

end LInfEquiv

section SimpleGraphBridge

variable {k : Type u} [Field k] {V : Type u} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Bijection between `OrderedEdge G` and edges of `SimpleHypergraph.ofSimpleGraph G`. -/
def orderedEdgeEquivHyperEdge :
    DaniMainkar.OrderedEdge G ≃ (SimpleHypergraph.ofSimpleGraph G).Edge where
  toFun e := ⟨{e.val.1, e.val.2},
    (SimpleHypergraph.mem_ofSimpleGraph_edges_iff G _).mpr ⟨e.val.1, e.val.2, e.property.2, rfl⟩⟩
  invFun e :=
    let h2 : e.val.card = 2 := SimpleHypergraph.ofSimpleGraph_isUniform G e.val e.property
    let u := e.val.orderEmbOfFin h2 0
    let v := e.val.orderEmbOfFin h2 1
    have hlt : u < v := (e.val.orderEmbOfFin h2).strictMono (by decide)
    have hadj : G.Adj u v := by
      obtain ⟨a, b, hab, heq⟩ :=
        (SimpleHypergraph.mem_ofSimpleGraph_edges_iff G e.val).mp e.property
      have hu : u ∈ ({a, b} : Finset V) := heq ▸ Finset.orderEmbOfFin_mem e.val h2 0
      have hv : v ∈ ({a, b} : Finset V) := heq ▸ Finset.orderEmbOfFin_mem e.val h2 1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · exact (ne_of_lt hlt (hu.trans hv.symm)).elim
      · rwa [hu, hv]
      · exact (hu ▸ hv ▸ hab).symm
      · exact (ne_of_lt hlt (hu.trans hv.symm)).elim
    ⟨(u, v), hlt, hadj⟩
  left_inv e := by
    apply Subtype.ext
    have h2 : ({e.val.1, e.val.2} : Finset V).card = 2 := Finset.card_pair (ne_of_lt e.property.1)
    have h0 : ({e.val.1, e.val.2} : Finset V).orderEmbOfFin h2 0 = e.val.1 := by
      have hm0 := Finset.orderEmbOfFin_mem ({e.val.1, e.val.2} : Finset V) h2 0
      have hm1 := Finset.orderEmbOfFin_mem ({e.val.1, e.val.2} : Finset V) h2 1
      have hlt : ({e.val.1, e.val.2} : Finset V).orderEmbOfFin h2 0 <
          ({e.val.1, e.val.2} : Finset V).orderEmbOfFin h2 1 :=
        (({e.val.1, e.val.2} : Finset V).orderEmbOfFin h2).strictMono (by decide)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
      rcases hm0 with h0' | h0' <;> rcases hm1 with h1' | h1'
      · exact (ne_of_lt hlt (h0'.trans h1'.symm)).elim
      · exact h0'
      · rw [h0', h1'] at hlt; exact (not_lt_of_gt e.property.1 hlt).elim
      · exact (ne_of_lt hlt (h0'.trans h1'.symm)).elim
    have h1 : ({e.val.1, e.val.2} : Finset V).orderEmbOfFin h2 1 = e.val.2 := by
      have hm0 := Finset.orderEmbOfFin_mem ({e.val.1, e.val.2} : Finset V) h2 0
      have hm1 := Finset.orderEmbOfFin_mem ({e.val.1, e.val.2} : Finset V) h2 1
      have hlt : ({e.val.1, e.val.2} : Finset V).orderEmbOfFin h2 0 <
          ({e.val.1, e.val.2} : Finset V).orderEmbOfFin h2 1 :=
        (({e.val.1, e.val.2} : Finset V).orderEmbOfFin h2).strictMono (by decide)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
      rcases hm0 with h0' | h0' <;> rcases hm1 with h1' | h1'
      · exact (ne_of_lt hlt (h0'.trans h1'.symm)).elim
      · exact h1'
      · rw [h0', h1'] at hlt; exact (not_lt_of_gt e.property.1 hlt).elim
      · exact (ne_of_lt hlt (h0'.trans h1'.symm)).elim
    exact Prod.ext h0 h1
  right_inv e := by
    apply Subtype.ext
    have h2 : e.val.card = 2 := SimpleHypergraph.ofSimpleGraph_isUniform G e.val e.property
    have hsub : ({e.val.orderEmbOfFin h2 0, e.val.orderEmbOfFin h2 1} : Finset V) ⊆ e.val := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.orderEmbOfFin_mem e.val h2 _
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [h2, Finset.card_pair (ne_of_lt ((e.val.orderEmbOfFin h2).strictMono (by decide)))]

/-- Linear equivalence between `DaniMainkarHypergraph k (ofSimpleGraph G)` and `DaniMainkar k G`.
-/
def equivDaniMainkar :
    DaniMainkarHypergraph k (SimpleHypergraph.ofSimpleGraph G) ≃ₗ[k] DaniMainkar k G where
  toFun x := ⟨x.vert, fun e ↦ x.edge (orderedEdgeEquivHyperEdge G e)⟩
  invFun y := ⟨y.vert, fun e ↦ y.edge ((orderedEdgeEquivHyperEdge G).symm e)⟩
  left_inv x := by ext <;> simp
  right_inv y := by ext <;> simp
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl

/-- `equivDaniMainkar` intertwines `bracket 2` with the Lie bracket of `DaniMainkar k G`. -/
lemma equivDaniMainkar_bracket_two
    (x y : DaniMainkarHypergraph k (SimpleHypergraph.ofSimpleGraph G)) :
    equivDaniMainkar (k := k) G (DaniMainkarHypergraph.bracket k _ 2 ![x, y]) =
      ⁅equivDaniMainkar (k := k) G x, equivDaniMainkar (k := k) G y⁆ := by
  ext i
  · rfl
  · change (DaniMainkarHypergraph.bracket k _ 2 ![x, y]).edge (orderedEdgeEquivHyperEdge G i) =
      x.vert i.val.1 * y.vert i.val.2 - x.vert i.val.2 * y.vert i.val.1
    have h2 : (orderedEdgeEquivHyperEdge G i).val.card = 2 :=
      Finset.card_pair (ne_of_lt i.property.1)
    rw [DaniMainkarHypergraph.bracket_edge_of_card_eq 2 ![x, y] _ h2]
    change (Matrix.of fun a b : Fin 2 ↦
      (![x, y] a).vert ((orderedEdgeEquivHyperEdge G i).val.orderEmbOfFin h2 b)).det = _
    rw [Matrix.det_fin_two]
    have hpair := congrArg Subtype.val ((orderedEdgeEquivHyperEdge G).left_inv i)
    have h0 : (orderedEdgeEquivHyperEdge G i).val.orderEmbOfFin h2 0 = i.val.1 :=
      congrArg Prod.fst hpair
    have h1 : (orderedEdgeEquivHyperEdge G i).val.orderEmbOfFin h2 1 = i.val.2 :=
      congrArg Prod.snd hpair
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1]

end SimpleGraphBridge

end Hypergraph
