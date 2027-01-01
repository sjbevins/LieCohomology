/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Literature.Common

/-!
# Vicinal preorder, invariant symmetric forms, and adjoint cohomology (Menet 2026)

Characteristic-free formalization (valid over **every** field `k`, including characteristic `2`)
of core results from Menet (`arXiv:2612.26226v2` and `arXiv:2612.33761v1`, December 2026):

1. **Vicinal preorder & threshold graphs** (`arXiv:2612.26226v2`, Lem. 2.4–2.5):
   * `DaniMainkar.vicinalLe`, `vicinalLe_refl`, `vicinalLe_trans`.
   * `DaniMainkar.IsThresholdGraph` (no induced `P₄`, `C₄`, or `2K₂`).
   * `DaniMainkar.isThresholdGraph_iff_vicinalLe_total`.
2. **Invariant symmetric bilinear forms** (`arXiv:2612.33761v1`, Thm. 4.1):
   * `DaniMainkar.invSymBilinSubmodule`, `DaniMainkar.triangleCount`.
   * `DaniMainkar.finrank_invSymBilin_eq`: `dim_k (S² n_G^*)^{n_G} = C(|V| + 1, 2) + t(G)`.
3. **Cartan–Koszul map** (`arXiv:2612.33761v1`, Thm. 4.3):
   * `DaniMainkar.cartanKoszulMap`.
   * `DaniMainkar.cartanKoszulMap_eq_zero_iff_cliqueFree`: vanishes iff `G` is triangle-free.
4. **Universal weight-(-3) vanishing** (`arXiv:2612.33761v1`, Thm. 7.3):
   * `DaniMainkar.IsWeightNeg3AdjointCocycle`.
   * `DaniMainkar.weightNeg3AdjointCocycle_eq_zero`.
-/

@[expose] public section

universe u

namespace DaniMainkar

open LieModule.Cohomology

/-! ### Shared bracket helpers -/

section BracketHelpers

variable (k : Type u) [Field k] {V : Type u} [LinearOrder V] (G : SimpleGraph V)

private lemma bracket_vertGen_of_lt {u v : V} (huv : u < v) (ha : G.Adj u v) :
    ⁅vertGen k G u, vertGen k G v⁆ = edgeGen k G ⟨(u, v), huv, ha⟩ := by
  ext t
  · exact congrFun (bracket_vert _ _) t
  · change (vertGen k G u).vert t.val.1 * (vertGen k G v).vert t.val.2 -
        (vertGen k G u).vert t.val.2 * (vertGen k G v).vert t.val.1 =
      (edgeGen k G ⟨(u, v), huv, ha⟩).edge t
    simp only [vertGen, edgeGen, Pi.single_apply]
    by_cases ht : t = ⟨(u, v), huv, ha⟩
    · subst ht; simp [ne_of_lt huv]
    · simp only [ht, ↓reduceIte]
      by_cases h1 : t.val.1 = u
      · have h2 : t.val.2 ≠ v := fun h2 ↦ ht (Subtype.ext (Prod.ext h1 h2))
        have h2u : t.val.2 ≠ u := ne_of_gt (h1 ▸ t.property.1)
        simp [h1, h2, h2u]
      · by_cases h2 : t.val.2 = u
        · have h1v : t.val.1 ≠ v := ne_of_lt (lt_trans t.property.1 (h2 ▸ huv))
          simp [h1, h2, h1v]
        · simp [h1, h2]

private lemma bracket_vertGen_of_not_adj {u v : V} (hna : ¬G.Adj u v) :
    ⁅vertGen k G u, vertGen k G v⁆ = 0 := by
  ext t
  · exact congrFun (bracket_vert _ _) t
  · change (vertGen k G u).vert t.val.1 * (vertGen k G v).vert t.val.2 -
        (vertGen k G u).vert t.val.2 * (vertGen k G v).vert t.val.1 = 0
    simp only [vertGen, Pi.single_apply]
    by_cases h1 : t.val.1 = u
    · have h2 : t.val.2 ≠ v := fun h2 ↦ hna (h1 ▸ h2 ▸ t.property.2)
      have h2u : t.val.2 ≠ u := ne_of_gt (h1 ▸ t.property.1)
      simp [h1, h2, h2u]
    · by_cases h2 : t.val.2 = u
      · have h1v : t.val.1 ≠ v := fun h1v ↦ hna (h1v ▸ h2 ▸ t.property.2.symm)
        simp [h1, h2, h1v]
      · simp [h1, h2]

private lemma dmBrEdgeLeft (e : OrderedEdge G) (x : DaniMainkar k G) :
    ⁅edgeGen k G e, x⁆ = 0 := by
  ext t
  · exact congrFun (bracket_vert _ _) t
  · change (edgeGen k G e).vert t.val.1 * x.vert t.val.2 -
        (edgeGen k G e).vert t.val.2 * x.vert t.val.1 = 0
    simp [edgeGen_vert]

private lemma dmBrEdgeRight (x : DaniMainkar k G) (e : OrderedEdge G) :
    ⁅x, edgeGen k G e⁆ = 0 := by
  rw [← lie_skew, dmBrEdgeLeft, neg_zero]

private lemma bracket_vertGen_cases [DecidableRel G.Adj] (u v : V) :
    ⁅vertGen k G u, vertGen k G v⁆ =
      if h : u < v then
        if ha : G.Adj u v then edgeGen k G ⟨(u, v), h, ha⟩ else 0
      else if h' : v < u then
        if ha : G.Adj v u then -edgeGen k G ⟨(v, u), h', ha⟩ else 0
      else 0 := by
  by_cases h : u < v
  · rw [dite_eq_left h]
    by_cases ha : G.Adj u v
    · rw [dite_eq_left ha]; exact bracket_vertGen_of_lt k G h ha
    · rw [dite_eq_right ha]; exact bracket_vertGen_of_not_adj k G ha
  · rw [dite_eq_right h]
    by_cases h' : v < u
    · rw [dite_eq_left h']
      by_cases ha : G.Adj v u
      · rw [dite_eq_left ha, ← lie_skew, bracket_vertGen_of_lt k G h' ha]
      · rw [dite_eq_right ha]; exact bracket_vertGen_of_not_adj k G fun h1 ↦ ha h1.symm
    · rw [dite_eq_right h']
      have heq : u = v := le_antisymm (not_lt.mp h') (not_lt.mp h)
      subst heq; exact lie_self _

end BracketHelpers

/-! ### 1. Vicinal preorder and threshold graphs -/

section VicinalPreorder

variable {V : Type u} (G : SimpleGraph V)

/-- The vicinal preorder on vertices of `G`: `w ⪯_G u` iff `N_G(w) ⊆ N_G[u]`. -/
def vicinalLe (w u : V) : Prop :=
  ∀ x : V, G.Adj w x → G.Adj u x ∨ x = u

/-- `vicinalLe` is reflexive. -/
lemma vicinalLe_refl (w : V) : vicinalLe G w w := fun _ hx ↦ Or.inl hx

/-- `vicinalLe` is transitive (Menet `2612.26226v2`, Lem. 2.4). -/
lemma vicinalLe_trans {x y z : V} (hxy : vicinalLe G x y) (hyz : vicinalLe G y z) :
    vicinalLe G x z := fun v hxv ↦ by
  rcases hxy v hxv with hyv | rfl
  · exact hyz v hyv
  · rcases hyz x hxv.symm with hzx | rfl
    · rcases hxy z hzx.symm with hzy | hEq
      · exact Or.inl hzy.symm
      · exact Or.inr hEq.symm
    · exact Or.inl hxv

/-- A simple graph is a *threshold graph* if it has no induced `2K₂`, `P₄`, or `C₄` (i.e., no
four distinct vertices `x, u, v, y` with `x ~ u`, `v ~ y`, `x ≁ v`, `u ≁ y`). -/
def IsThresholdGraph : Prop :=
  ¬∃ (x u v y : V), x ≠ u ∧ x ≠ v ∧ x ≠ y ∧ u ≠ v ∧ u ≠ y ∧ v ≠ y ∧
    G.Adj x u ∧ G.Adj v y ∧ ¬G.Adj x v ∧ ¬G.Adj u y

/-- A simple graph is a threshold graph if and only if its vicinal preorder is total
(Chvátal–Hammer 1977; Menet `2612.26226v2`, Lem. 2.5). -/
theorem isThresholdGraph_iff_vicinalLe_total :
    IsThresholdGraph G ↔ ∀ u v : V, vicinalLe G u v ∨ vicinalLe G v u := by
  constructor
  · intro hthr u v
    by_contra hnot
    push Not at hnot
    obtain ⟨huv, hvu⟩ := hnot
    unfold vicinalLe at huv hvu
    push Not at huv hvu
    obtain ⟨x, hux, hnvx, hxv⟩ := huv
    obtain ⟨y, hvy, hnuy, hyu⟩ := hvu
    have hxu : x ≠ u := fun h ↦ G.loopless.irrefl u (h ▸ hux)
    have hyv : y ≠ v := fun h ↦ G.loopless.irrefl v (h ▸ hvy)
    have hxy : x ≠ y := fun h ↦ hnuy (h ▸ hux)
    have huv_ne : u ≠ v := fun h ↦ hnvx (h ▸ hux)
    exact hthr ⟨x, u, v, y, hxu, hxv, hxy, huv_ne, hyu.symm, hyv.symm,
      hux.symm, hvy, fun h ↦ hnvx h.symm, hnuy⟩
  · intro htot ⟨x, u, v, y, _, hxv, _, _, hyu, _, hxu, hvy, hnxv, hnuy⟩
    rcases htot u v with huv | hvu
    · rcases huv x hxu.symm with hvx | hxeq
      · exact hnxv hvx.symm
      · exact hxv hxeq
    · rcases hvu y hvy with huy | hyeq
      · exact hnuy huy
      · exact hyu hyeq.symm

end VicinalPreorder

/-! ### 2. Ordered triangles and invariant symmetric bilinear forms -/

section InvSymBilin

variable {V : Type u} [LinearOrder V] (G : SimpleGraph V)

/-- Ordered triangles `(p, q, r)` of `G` with `p < q < r` and pairwise adjacency. -/
def OrderedTriangle : Type u :=
  { t : V × V × V // t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
    G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2 }

/-- Number of triangles `t(G)` in a finite simple graph `G`. -/
noncomputable def triangleCount : ℕ :=
  Nat.card (OrderedTriangle G)

private noncomputable def gammaTri {k : Type u} [Field k]
    (τ : OrderedTriangle G → k) (e : OrderedEdge G) (w : V) : k := by
  classical
  exact if h1 : G.Adj e.val.1 w ∧ G.Adj e.val.2 w then
    if hw1 : w < e.val.1 then
      τ ⟨(w, e.val.1, e.val.2), hw1, e.property.1, h1.1.symm, h1.2.symm, e.property.2⟩
    else if hw2 : e.val.2 < w then
      τ ⟨(e.val.1, e.val.2, w), e.property.1, hw2, e.property.2, h1.1, h1.2⟩
    else
      -τ ⟨(e.val.1, w, e.val.2),
        lt_of_le_of_ne (not_lt.mp hw1) (fun h ↦ G.loopless.irrefl w (by
          change e.val.1 = w at h; exact h ▸ h1.1)),
        lt_of_le_of_ne (not_lt.mp hw2) (fun h ↦ G.loopless.irrefl w (by
          change w = e.val.2 at h; exact h ▸ h1.2)),
        h1.1, e.property.2, h1.2.symm⟩
  else 0

private lemma gammaTri_lt {k : Type u} [Field k]
    (τ : OrderedTriangle G → k) (p q r : V) (hpq : p < q) (hqr : q < r)
    (h1 : G.Adj p q) (h2 : G.Adj p r) (h3 : G.Adj q r) :
    gammaTri G τ ⟨(p, q), hpq, h1⟩ r = τ ⟨(p, q, r), hpq, hqr, h1, h2, h3⟩ := by
  unfold gammaTri
  have h1' : G.Adj p r ∧ G.Adj q r := ⟨h2, h3⟩
  have hnot : ¬(r < p) := not_lt.mpr (le_of_lt (hpq.trans hqr))
  simp [h1', hnot, hqr]

private lemma gammaTri_mid {k : Type u} [Field k]
    (τ : OrderedTriangle G → k) (p q r : V) (hpq : p < q) (hqr : q < r)
    (h1 : G.Adj p q) (h2 : G.Adj p r) (h3 : G.Adj q r) :
    gammaTri G τ ⟨(p, r), hpq.trans hqr, h2⟩ q = -τ ⟨(p, q, r), hpq, hqr, h1, h2, h3⟩ := by
  unfold gammaTri
  have h1' : G.Adj p q ∧ G.Adj r q := ⟨h1, h3.symm⟩
  have hnot1 : ¬(q < p) := not_lt.mpr (le_of_lt hpq)
  have hnot2 : ¬(r < q) := not_lt.mpr (le_of_lt hqr)
  simp [h1', hnot1, hnot2]

private lemma gammaTri_gt {k : Type u} [Field k]
    (τ : OrderedTriangle G → k) (p q r : V) (hpq : p < q) (hqr : q < r)
    (h1 : G.Adj p q) (h2 : G.Adj p r) (h3 : G.Adj q r) :
    gammaTri G τ ⟨(q, r), hqr, h3⟩ p = τ ⟨(p, q, r), hpq, hqr, h1, h2, h3⟩ := by
  unfold gammaTri
  have h1' : G.Adj q p ∧ G.Adj r p := ⟨h1.symm, h2.symm⟩
  simp [h1', hpq]

private lemma gammaTri_of_not_adj_left {k : Type u} [Field k]
    (τ : OrderedTriangle G → k) (e : OrderedEdge G) (w : V) (h : ¬G.Adj e.val.1 w) :
    gammaTri G τ e w = 0 := by
  unfold gammaTri; simp [h]

private lemma gammaTri_of_not_adj_right {k : Type u} [Field k]
    (τ : OrderedTriangle G → k) (e : OrderedEdge G) (w : V) (h : ¬G.Adj e.val.2 w) :
    gammaTri G τ e w = 0 := by
  unfold gammaTri; simp [h]

/-- The `k`-submodule of `n_G`-invariant symmetric bilinear forms `(S² n_G^*)^{n_G}` on
`DaniMainkar k G`. -/
def invSymBilinSubmodule (k : Type u) [Field k] :
    Submodule k (DaniMainkar k G →ₗ[k] DaniMainkar k G →ₗ[k] k) where
  carrier := { B | (∀ x y, B x y = B y x) ∧ (∀ x y z, B ⁅x, z⁆ y + B x ⁅y, z⁆ = 0) }
  add_mem' {B₁ B₂} h₁ h₂ :=
    ⟨fun x y ↦ by
      change B₁ x y + B₂ x y = B₁ y x + B₂ y x
      rw [h₁.1, h₂.1],
     fun x y z ↦ by
      change (B₁ ⁅x, z⁆ y + B₂ ⁅x, z⁆ y) + (B₁ x ⁅y, z⁆ + B₂ x ⁅y, z⁆) = 0
      rw [add_add_add_comm, h₁.2, h₂.2, add_zero]⟩
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ add_zero 0⟩
  smul_mem' r {B} h :=
    ⟨fun x y ↦ by
      change r * B x y = r * B y x
      rw [h.1],
     fun x y z ↦ by
      change r * B ⁅x, z⁆ y + r * B x ⁅y, z⁆ = 0
      rw [← mul_add, h.2, mul_zero]⟩

private abbrev SymVertPair (V : Type u) [LinearOrder V] := { p : V × V // p.1 ≤ p.2 }

private lemma card_symVertPair [Fintype V] :
    Fintype.card (SymVertPair V) = (Fintype.card V + 1).choose 2 := by
  classical
  set n := Fintype.card V
  have hdiag : (Finset.univ.filter fun p : V × V ↦ p.1 = p.2).card = n := by
    rw [show n = (Finset.univ : Finset V).card from (Finset.card_univ).symm]
    exact Finset.card_bij (fun p _ ↦ p.1)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ h₁ p₂ h₂ heq ↦ Prod.ext heq ((Finset.mem_filter.mp h₁).2.symm.trans
        (heq.trans (Finset.mem_filter.mp h₂).2)))
      (fun v _ ↦ ⟨(v, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
  have hlt_eq : (Finset.univ.filter fun p : V × V ↦ p.1 < p.2).card =
      (Finset.univ.filter fun p : V × V ↦ p.2 < p.1).card :=
    Finset.card_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp ↦ ⟨(p.2, p.1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
  have hle_split : Fintype.card (SymVertPair V) =
      (Finset.univ.filter fun p : V × V ↦ p.1 < p.2).card +
      (Finset.univ.filter fun p : V × V ↦ p.1 = p.2).card := by
    rw [Fintype.card_subtype, ← Finset.card_union_of_disjoint]
    · congr 1; ext p; simp [le_iff_lt_or_eq]
    · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ ne_of_lt h1 h2
  have htot : n * n =
      (Finset.univ.filter fun p : V × V ↦ p.1 < p.2).card +
      (Finset.univ.filter fun p : V × V ↦ p.1 = p.2).card +
      (Finset.univ.filter fun p : V × V ↦ p.2 < p.1).card := by
    have hprod : (Finset.univ : Finset (V × V)).card = n * n := by
      rw [Finset.card_univ, Fintype.card_prod]
    rw [← hprod, ← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
    · congr 1; ext p
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · exact Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        rcases hp1 with h | h
        · exact lt_asymm h hp2
        · exact ne_of_lt hp2 h.symm
    · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ ne_of_lt h1 h2
  have h2 : 2 * Fintype.card (SymVertPair V) = (n + 1) * n := by
    calc 2 * Fintype.card (SymVertPair V)
        = n * n + n := by omega
      _ = (n + 1) * n := by ring
  rw [Nat.choose_two_right, show n + 1 - 1 = n by omega, ← h2, Nat.mul_div_cancel_left _ (by omega)]

private noncomputable def svalAux {V : Type u} [LinearOrder V] {k : Type u}
    (S : SymVertPair V → k) (u v : V) : k :=
  if h : u ≤ v then S ⟨(u, v), h⟩ else S ⟨(v, u), le_of_not_ge h⟩

private lemma svalAux_comm {V : Type u} [LinearOrder V] {k : Type u}
    (S : SymVertPair V → k) (u v : V) : svalAux S u v = svalAux S v u := by
  unfold svalAux
  by_cases h1 : u ≤ v <;> by_cases h2 : v ≤ u
  · have : u = v := le_antisymm h1 h2; subst this; simp
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd (le_of_not_ge h1) h2

private noncomputable def buildInvSym (k : Type u) [Field k] [Fintype V]
    [Fintype (OrderedEdge G)]
    (S : SymVertPair V → k) (τ : OrderedTriangle G → k) :
    DaniMainkar k G →ₗ[k] DaniMainkar k G →ₗ[k] k where
  toFun x :=
    { toFun := fun y ↦
        (∑ u : V, ∑ v : V, x.vert u * y.vert v * svalAux S u v) +
        (∑ e : OrderedEdge G, ∑ w : V,
          (x.edge e * y.vert w + x.vert w * y.edge e) * gammaTri G τ e w)
      map_add' := fun y₁ y₂ ↦ by
        change (∑ u, ∑ v, x.vert u * (y₁.vert v + y₂.vert v) * svalAux S u v) +
          (∑ e, ∑ w, (x.edge e * (y₁.vert w + y₂.vert w) +
            x.vert w * (y₁.edge e + y₂.edge e)) * gammaTri G τ e w) = _
        have h1 : ∀ u v, x.vert u * (y₁.vert v + y₂.vert v) * svalAux S u v =
            x.vert u * y₁.vert v * svalAux S u v + x.vert u * y₂.vert v * svalAux S u v :=
          fun _ _ ↦ by ring
        have h2 : ∀ e w, (x.edge e * (y₁.vert w + y₂.vert w) +
              x.vert w * (y₁.edge e + y₂.edge e)) * gammaTri G τ e w =
            (x.edge e * y₁.vert w + x.vert w * y₁.edge e) * gammaTri G τ e w +
            (x.edge e * y₂.vert w + x.vert w * y₂.edge e) * gammaTri G τ e w :=
          fun _ _ ↦ by ring
        simp_rw [h1, h2, Finset.sum_add_distrib]
        exact (show ∀ a b c d : k, a + b + (c + d) = a + c + (b + d) from fun _ _ _ _ ↦ by abel)
          _ _ _ _
      map_smul' := fun r y ↦ by
        change (∑ u, ∑ v, x.vert u * (r * y.vert v) * svalAux S u v) +
          (∑ e, ∑ w, (x.edge e * (r * y.vert w) + x.vert w * (r * y.edge e)) *
            gammaTri G τ e w) =
          r * ((∑ u, ∑ v, x.vert u * y.vert v * svalAux S u v) +
            (∑ e, ∑ w, (x.edge e * y.vert w + x.vert w * y.edge e) * gammaTri G τ e w))
        rw [mul_add]; simp_rw [Finset.mul_sum]; congr 1 <;>
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    change (∑ u, ∑ v, (x₁.vert u + x₂.vert u) * y.vert v * svalAux S u v) +
      (∑ e, ∑ w, ((x₁.edge e + x₂.edge e) * y.vert w +
        (x₁.vert w + x₂.vert w) * y.edge e) * gammaTri G τ e w) = _
    have h1 : ∀ u v, (x₁.vert u + x₂.vert u) * y.vert v * svalAux S u v =
        x₁.vert u * y.vert v * svalAux S u v + x₂.vert u * y.vert v * svalAux S u v :=
      fun _ _ ↦ by ring
    have h2 : ∀ e w, ((x₁.edge e + x₂.edge e) * y.vert w +
          (x₁.vert w + x₂.vert w) * y.edge e) * gammaTri G τ e w =
        (x₁.edge e * y.vert w + x₁.vert w * y.edge e) * gammaTri G τ e w +
        (x₂.edge e * y.vert w + x₂.vert w * y.edge e) * gammaTri G τ e w :=
      fun _ _ ↦ by ring
    simp_rw [h1, h2, Finset.sum_add_distrib]
    exact (show ∀ a b c d : k, a + b + (c + d) = a + c + (b + d) from fun _ _ _ _ ↦ by abel)
      _ _ _ _
  map_smul' r x := LinearMap.ext fun y ↦ by
    change (∑ u, ∑ v, (r * x.vert u) * y.vert v * svalAux S u v) +
      (∑ e, ∑ w, ((r * x.edge e) * y.vert w + (r * x.vert w) * y.edge e) *
        gammaTri G τ e w) =
      r * ((∑ u, ∑ v, x.vert u * y.vert v * svalAux S u v) +
        (∑ e, ∑ w, (x.edge e * y.vert w + x.vert w * y.edge e) * gammaTri G τ e w))
    rw [mul_add]; simp_rw [Finset.mul_sum]; congr 1 <;>
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma buildInvSym_vert_vert (k : Type u) [Field k] [Fintype V]
    [Fintype (OrderedEdge G)]
    (S : SymVertPair V → k) (τ : OrderedTriangle G → k) (u v : V) :
    buildInvSym G k S τ (vertGen k G u) (vertGen k G v) =
      if h : u ≤ v then S ⟨(u, v), h⟩ else S ⟨(v, u), le_of_not_ge h⟩ := by
  classical
  dsimp only [buildInvSym, LinearMap.coe_mk, AddHom.coe_mk]
  have he0 : ∀ e : OrderedEdge G, (vertGen k G u).edge e = 0 := fun _ ↦ rfl
  have he0' : ∀ e : OrderedEdge G, (vertGen k G v).edge e = 0 := fun _ ↦ rfl
  simp only [he0, he0', zero_mul, mul_zero, add_zero, Finset.sum_const_zero]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · simp [vertGen, svalAux]
    · intro b _ hb; simp [vertGen, hb]
    · intro h; exact absurd (Finset.mem_univ v) h
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ ↦ by simp [vertGen, Pi.single_apply, ha]
  · intro h; exact absurd (Finset.mem_univ u) h

private lemma buildInvSym_edge_vert (k : Type u) [Field k] [Fintype V] [Fintype (OrderedEdge G)]
    (S : SymVertPair V → k) (τ : OrderedTriangle G → k) (e : OrderedEdge G) (w : V) :
    buildInvSym G k S τ (edgeGen k G e) (vertGen k G w) = gammaTri G τ e w := by
  classical
  dsimp only [buildInvSym, LinearMap.coe_mk, AddHom.coe_mk]; simp only [edgeGen_vert]
  rw [Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp, zero_add]
  rw [Finset.sum_eq_single e (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [edgeGen, ha])
    (fun h ↦ absurd (Finset.mem_univ e) h)]
  rw [Finset.sum_eq_single w (fun _ _ hb ↦ by simp [vertGen, hb])
    (fun h ↦ absurd (Finset.mem_univ w) h)]
  simp [edgeGen, vertGen]

private lemma buildInvSym_edge_edge (k : Type u) [Field k] [Fintype V] [Fintype (OrderedEdge G)]
    (S : SymVertPair V → k) (τ : OrderedTriangle G → k) (e₁ e₂ : OrderedEdge G) :
    buildInvSym G k S τ (edgeGen k G e₁) (edgeGen k G e₂) = 0 := by
  classical
  dsimp only [buildInvSym, LinearMap.coe_mk, AddHom.coe_mk]; simp [edgeGen_vert]

private lemma buildInvSym_mem (k : Type u) [Field k] [Fintype V]
    [Fintype (OrderedEdge G)]
    (S : SymVertPair V → k) (τ : OrderedTriangle G → k) :
    buildInvSym G k S τ ∈ invSymBilinSubmodule G k := by
  classical
  let B := buildInvSym G k S τ
  have hsym : ∀ x y, B x y = B y x := fun x y ↦ by
    dsimp only [B, buildInvSym, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by
        rw [svalAux_comm]; ring
    · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨hsym, fun x y z ↦ ?_⟩
  let b := basis k G
  have htriple : ∀ i j r : V ⊕ OrderedEdge G, B ⁅b i, b r⁆ (b j) + B (b i) ⁅b j, b r⁆ = 0 := by
    intro i j r
    cases i with
    | inr e =>
      rw [basis_inr, dmBrEdgeLeft, map_zero, LinearMap.zero_apply, zero_add]
      cases j with
      | inr e₂ => rw [basis_inr, dmBrEdgeLeft, map_zero]
      | inl b1 =>
        cases r with
        | inr e₃ => rw [basis_inr, dmBrEdgeRight, map_zero]
        | inl c =>
          rw [basis_inl, basis_inl, bracket_vertGen_cases]
          by_cases h1 : b1 < c
          · rw [dite_eq_left h1]
            by_cases ha : G.Adj b1 c
            · rw [dite_eq_left ha]; exact buildInvSym_edge_edge G k S τ e _
            · rw [dite_eq_right ha]; exact map_zero _
          · rw [dite_eq_right h1]
            by_cases h2 : c < b1
            · rw [dite_eq_left h2]
              by_cases ha : G.Adj c b1
              · rw [dite_eq_left ha, map_neg, buildInvSym_edge_edge G k S τ e _, neg_zero]
              · rw [dite_eq_right ha]; exact map_zero _
            · rw [dite_eq_right h2]; exact map_zero _
    | inl a =>
      cases j with
      | inr e =>
        rw [basis_inr, dmBrEdgeLeft, map_zero, add_zero]
        cases r with
        | inr e' => rw [basis_inr, dmBrEdgeRight, map_zero, LinearMap.zero_apply]
        | inl c =>
          rw [basis_inl, basis_inl, bracket_vertGen_cases, hsym]
          by_cases h1 : a < c
          · rw [dite_eq_left h1]
            by_cases ha : G.Adj a c
            · rw [dite_eq_left ha]; exact buildInvSym_edge_edge G k S τ e _
            · rw [dite_eq_right ha]; exact map_zero _
          · rw [dite_eq_right h1]
            by_cases h2 : c < a
            · rw [dite_eq_left h2]
              by_cases ha : G.Adj c a
              · rw [dite_eq_left ha, map_neg, buildInvSym_edge_edge G k S τ e _, neg_zero]
              · rw [dite_eq_right ha]; exact map_zero _
            · rw [dite_eq_right h2]; exact map_zero _
      | inl b1 =>
        cases r with
        | inr e =>
          rw [basis_inr, dmBrEdgeRight, dmBrEdgeRight, map_zero,
            LinearMap.zero_apply, map_zero, add_zero]
        | inl c =>
          rw [basis_inl, basis_inl, basis_inl]
          have heval : ∀ u v w : V,
              B ⁅vertGen k G u, vertGen k G v⁆ (vertGen k G w) =
                if h : u < v then
                  if ha : G.Adj u v then gammaTri G τ ⟨(u, v), h, ha⟩ w else 0
                else if h' : v < u then
                  if ha : G.Adj v u then -gammaTri G τ ⟨(v, u), h', ha⟩ w else 0
                else 0 := fun u v w ↦ by
            rw [bracket_vertGen_cases]
            split_ifs
            · exact buildInvSym_edge_vert G k S τ _ w
            · rw [map_zero, LinearMap.zero_apply]
            · rw [map_neg, LinearMap.neg_apply, buildInvSym_edge_vert]
            · rw [map_zero, LinearMap.zero_apply]
            · rw [map_zero, LinearMap.zero_apply]
          rw [hsym (vertGen k G a), heval a c b1, heval b1 c a]
          by_cases hac : G.Adj a c <;> by_cases hbc : G.Adj b1 c
          · by_cases hab : G.Adj a b1
            · rcases lt_or_gt_of_ne (fun h : a = b1 ↦ G.loopless.irrefl a (h ▸ hab)) with
                hablt | hbalt
              · rcases lt_or_gt_of_ne (fun h : c = a ↦ G.loopless.irrefl a (h ▸ hac)) with
                  hca | haclt
                · simp only [hca, not_lt.mpr (le_of_lt hca), hca.trans hablt,
                    not_lt.mpr (le_of_lt (hca.trans hablt)), hac.symm, hbc.symm, ↓reduceDIte]
                  rw [gammaTri_mid G τ c a b1 hca hablt hac.symm hbc.symm hab,
                    gammaTri_lt G τ c a b1 hca hablt hac.symm hbc.symm hab]
                  ring
                · rcases lt_or_gt_of_ne (fun h : c = b1 ↦ G.loopless.irrefl b1 (h ▸ hbc)) with
                    hcb | hbc_lt
                  · simp only [haclt, hcb, not_lt.mpr (le_of_lt hcb), hac, hbc.symm, ↓reduceDIte]
                    rw [gammaTri_lt G τ a c b1 haclt hcb hac hab hbc.symm,
                      gammaTri_gt G τ a c b1 haclt hcb hac hab hbc.symm]
                    ring
                  · simp only [haclt, hbc_lt, hac, hbc, ↓reduceDIte]
                    rw [gammaTri_mid G τ a b1 c hablt hbc_lt hab hac hbc,
                      gammaTri_gt G τ a b1 c hablt hbc_lt hab hac hbc]
                    ring
              · rcases lt_or_gt_of_ne (fun h : c = b1 ↦ G.loopless.irrefl b1 (h ▸ hbc)) with
                  hcb | hbc_lt
                · simp only [hcb, not_lt.mpr (le_of_lt hcb), hcb.trans hbalt,
                    not_lt.mpr (le_of_lt (hcb.trans hbalt)), hac.symm, hbc.symm, ↓reduceDIte]
                  rw [gammaTri_mid G τ c b1 a hcb hbalt hbc.symm hac.symm hab.symm,
                    gammaTri_lt G τ c b1 a hcb hbalt hbc.symm hac.symm hab.symm]
                  ring
                · rcases lt_or_gt_of_ne (fun h : c = a ↦ G.loopless.irrefl a (h ▸ hac)) with
                    hca | hac_lt
                  · simp only [hbc_lt, hca, not_lt.mpr (le_of_lt hca), hac.symm, hbc, ↓reduceDIte]
                    rw [gammaTri_gt G τ b1 c a hbc_lt hca hbc hab.symm hac.symm,
                      gammaTri_lt G τ b1 c a hbc_lt hca hbc hab.symm hac.symm]
                    ring
                  · simp only [hbc_lt, hac_lt, hac, hbc, ↓reduceDIte]
                    rw [gammaTri_mid G τ b1 a c hbalt hac_lt hab.symm hbc hac,
                      gammaTri_gt G τ b1 a c hbalt hac_lt hab.symm hbc hac]
                    ring
            · have hnba : ¬G.Adj b1 a := fun h ↦ hab h.symm
              split_ifs <;>
                simp [gammaTri_of_not_adj_left, gammaTri_of_not_adj_right, hab, hnba]
          · have hncb : ¬G.Adj c b1 := fun h ↦ hbc h.symm
            split_ifs <;> simp [gammaTri_of_not_adj_left, gammaTri_of_not_adj_right, hncb]
          · have hnca : ¬G.Adj c a := fun h ↦ hac h.symm
            split_ifs <;> simp [gammaTri_of_not_adj_left, gammaTri_of_not_adj_right, hnca]
          · have hnca : ¬G.Adj c a := fun h ↦ hac h.symm
            have hncb : ¬G.Adj c b1 := fun h ↦ hbc h.symm
            simp [hac, hbc, hnca, hncb]
  rw [← b.sum_repr x, ← b.sum_repr y, ← b.sum_repr z]
  have hlin : ∀ (i j r : V ⊕ OrderedEdge G),
      B ⁅b.repr x i • b i, b.repr z r • b r⁆ (b.repr y j • b j) +
      B (b.repr x i • b i) ⁅b.repr y j • b j, b.repr z r • b r⁆ = 0 := fun i j r ↦ by
    simp only [smul_lie, lie_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [show b.repr y j * (b.repr z r * (b.repr x i * B ⁅b i, b r⁆ (b j))) +
        b.repr z r * (b.repr y j * (b.repr x i * B (b i) ⁅b j, b r⁆)) =
        b.repr x i * b.repr y j * b.repr z r * (B ⁅b i, b r⁆ (b j) + B (b i) ⁅b j, b r⁆) by ring,
      htriple i j r, mul_zero]
  simp only [sum_lie, lie_sum, map_sum, LinearMap.sum_apply]
  have hr1 : ∑ r, ∑ j, ∑ i, B (b.repr x i • b i) ⁅b.repr y j • b j, b.repr z r • b r⁆ =
      ∑ j, ∑ r, ∑ i, B (b.repr x i • b i) ⁅b.repr y j • b j, b.repr z r • b r⁆ :=
    Finset.sum_comm
  change (∑ j, ∑ r, ∑ i, B ⁅b.repr x i • b i, b.repr z r • b r⁆ (b.repr y j • b j)) +
      (∑ r, ∑ j, ∑ i, B (b.repr x i • b i) ⁅b.repr y j • b j, b.repr z r • b r⁆) = 0
  rw [hr1]
  simp_rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun r _ ↦
    Finset.sum_eq_zero fun i _ ↦ hlin i j r

/-- Dimension of the space of `n_G`-invariant symmetric bilinear forms over any field `k`
(including characteristic `2`): `dim_k (S² n_G^*)^{n_G} = C(|V| + 1, 2) + t(G)`
(Menet `2612.33761v1`, Thm. 4.1). -/
theorem finrank_invSymBilin_eq (k : Type u) [Field k] [Fintype V] :
    Module.finrank k (invSymBilinSubmodule G k) =
      (Fintype.card V + 1).choose 2 + triangleCount G := by
  classical
  let _ : Fintype (OrderedEdge G) := Fintype.ofFinite _
  have _ : Finite (OrderedTriangle G) :=
    Finite.of_injective (fun t : OrderedTriangle G ↦ t.val) Subtype.val_injective
  let _ : Fintype (OrderedTriangle G) := Fintype.ofFinite _
  let φ : ((SymVertPair V → k) × (OrderedTriangle G → k)) →ₗ[k] invSymBilinSubmodule G k :=
    { toFun := fun p ↦ ⟨buildInvSym G k p.1 p.2, buildInvSym_mem G k p.1 p.2⟩
      map_add' := fun p q ↦ Subtype.ext (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by
        have hs : ∀ u v, svalAux (p.1 + q.1) u v = svalAux p.1 u v + svalAux q.1 u v := by
          intro u v; unfold svalAux; split_ifs <;> rfl
        have hg : ∀ e w, gammaTri G (p.2 + q.2) e w = gammaTri G p.2 e w + gammaTri G q.2 e w := by
          intro e w; unfold gammaTri
          split_ifs <;> first | rfl | exact (add_zero 0).symm | (change -(p.2 _ + q.2 _) = _; ring)
        change (∑ u, ∑ v, x.vert u * y.vert v * svalAux (p.1 + q.1) u v) +
          (∑ e, ∑ w, (x.edge e * y.vert w + x.vert w * y.edge e) *
            gammaTri G (p.2 + q.2) e w) =
          buildInvSym G k p.1 p.2 x y + buildInvSym G k q.1 q.2 x y
        dsimp only [buildInvSym, LinearMap.coe_mk, AddHom.coe_mk]
        simp_rw [hs, hg, mul_add, Finset.sum_add_distrib]; abel)
      map_smul' := fun r p ↦ Subtype.ext (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by
        have hs : ∀ u v, svalAux (r • p.1) u v = r * svalAux p.1 u v := by
          intro u v; unfold svalAux; split_ifs <;> rfl
        have hg : ∀ e w, gammaTri G (r • p.2) e w = r * gammaTri G p.2 e w := by
          intro e w; unfold gammaTri
          split_ifs <;> first | rfl | exact (mul_zero r).symm | (change -(r * p.2 _) = _; ring)
        change (∑ u, ∑ v, x.vert u * y.vert v * svalAux (r • p.1) u v) +
          (∑ e, ∑ w, (x.edge e * y.vert w + x.vert w * y.edge e) *
            gammaTri G (r • p.2) e w) =
          r * buildInvSym G k p.1 p.2 x y
        dsimp only [buildInvSym, LinearMap.coe_mk, AddHom.coe_mk]
        rw [mul_add]; simp_rw [hs, hg, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring) }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨S, τ⟩ h0
    have hB : buildInvSym G k S τ = 0 := congrArg Subtype.val h0
    apply Prod.ext
    · funext ⟨(u, v), huv⟩
      have := LinearMap.congr_fun (LinearMap.congr_fun hB (vertGen k G u)) (vertGen k G v)
      rw [buildInvSym_vert_vert, dite_eq_left huv] at this; exact this
    · funext ⟨(p, q, r), hpq, hqr, h1, h2, h3⟩
      have := LinearMap.congr_fun
        (LinearMap.congr_fun hB (edgeGen k G ⟨(p, q), hpq, h1⟩)) (vertGen k G r)
      rw [buildInvSym_edge_vert, gammaTri_lt G τ p q r hpq hqr h1 h2 h3] at this; exact this
  have hsurj : Function.Surjective φ := by
    rintro ⟨B, hsym, hinv⟩
    let S : SymVertPair V → k := fun p ↦ B (vertGen k G p.val.1) (vertGen k G p.val.2)
    let τ : OrderedTriangle G → k := fun t ↦
      B (edgeGen k G ⟨(t.val.1, t.val.2.1), t.property.1, t.property.2.2.1⟩) (vertGen k G t.val.2.2)
    have hEE : ∀ e₁ e₂ : OrderedEdge G, B (edgeGen k G e₁) (edgeGen k G e₂) = 0 := fun e₁ e₂ ↦ by
      have h := hinv (vertGen k G e₁.val.1) (edgeGen k G e₂) (vertGen k G e₁.val.2)
      rw [bracket_vertGen_of_lt k G e₁.property.1 e₁.property.2,
        dmBrEdgeLeft, map_zero, add_zero] at h
      exact h
    have hEV : ∀ (e : OrderedEdge G) (w : V),
        B (edgeGen k G e) (vertGen k G w) = gammaTri G τ e w :=
      fun e w ↦ by
        by_cases h1 : G.Adj e.val.1 w
        · by_cases h2 : G.Adj e.val.2 w
          · by_cases hw1 : w < e.val.1
            · rw [gammaTri_gt G τ w e.val.1 e.val.2 hw1 e.property.1 h1.symm h2.symm e.property.2]
              dsimp only [τ]
              have h' := hinv (vertGen k G w) (vertGen k G e.val.2) (vertGen k G e.val.1)
              have hbr4 : ⁅vertGen k G e.val.2, vertGen k G e.val.1⁆ = -edgeGen k G e := by
                rw [← lie_skew, bracket_vertGen_of_lt k G e.property.1 e.property.2]
              rw [bracket_vertGen_of_lt k G hw1 h1.symm, hbr4, map_neg,
                hsym (vertGen k G w)] at h'
              exact eq_of_sub_eq_zero (by
                have h2' := add_eq_zero_iff_eq_neg.mp h'
                rw [neg_neg] at h2'
                rw [h2', sub_self])
            · by_cases hw2 : e.val.2 < w
              · rw [gammaTri_lt G τ e.val.1 e.val.2 w e.property.1 hw2 e.property.2 h1 h2]
              · have h1w : e.val.1 < w := lt_of_le_of_ne (not_lt.mp hw1)
                  (fun h ↦ G.loopless.irrefl w (h ▸ h1))
                have hw2' : w < e.val.2 := lt_of_le_of_ne (not_lt.mp hw2)
                  (fun h ↦ G.loopless.irrefl w (h ▸ h2))
                rw [gammaTri_mid G τ e.val.1 w e.val.2 h1w hw2' h1 e.property.2 h2.symm]
                dsimp only [τ]
                have h' := hinv (vertGen k G e.val.2) (vertGen k G w) (vertGen k G e.val.1)
                have hbr1 : ⁅vertGen k G e.val.2, vertGen k G e.val.1⁆ = -edgeGen k G e := by
                  rw [← lie_skew, bracket_vertGen_of_lt k G e.property.1 e.property.2]
                have hbr2 : ⁅vertGen k G w, vertGen k G e.val.1⁆ =
                    -edgeGen k G ⟨(e.val.1, w), h1w, h1⟩ := by
                  rw [← lie_skew, bracket_vertGen_of_lt k G h1w h1]
                rw [hbr1, hbr2, map_neg, LinearMap.neg_apply, map_neg,
                  hsym (vertGen k G e.val.2)] at h'
                exact eq_neg_of_add_eq_zero_left (by
                have h2' := add_eq_zero_iff_eq_neg.mp h'
                rw [neg_neg] at h2'
                rw [← h2', add_neg_cancel])
          · rw [gammaTri_of_not_adj_right G τ e w h2]
            have h := hinv (vertGen k G e.val.1) (vertGen k G w) (vertGen k G e.val.2)
            rw [bracket_vertGen_of_lt k G e.property.1 e.property.2,
              bracket_vertGen_of_not_adj k G (fun ha ↦ h2 ha.symm), map_zero, add_zero] at h
            exact h
        · rw [gammaTri_of_not_adj_left G τ e w h1]
          have h := hinv (vertGen k G e.val.2) (vertGen k G w) (vertGen k G e.val.1)
          have hbr1 : ⁅vertGen k G e.val.2, vertGen k G e.val.1⁆ = -edgeGen k G e := by
            rw [← lie_skew, bracket_vertGen_of_lt k G e.property.1 e.property.2]
          rw [hbr1, bracket_vertGen_of_not_adj k G (fun ha ↦ h1 ha.symm), map_zero, add_zero,
            map_neg, LinearMap.neg_apply, neg_eq_zero] at h
          exact h
    refine ⟨(S, τ), Subtype.ext ?_⟩
    let b := basis k G
    refine b.ext fun i ↦ b.ext fun j ↦ ?_
    change buildInvSym G k S τ (b i) (b j) = B (b i) (b j)
    cases i with
    | inl u =>
      cases j with
      | inl v =>
        simp only [b, basis_inl, buildInvSym_vert_vert, S]
        split_ifs with huv
        · rfl
        · exact hsym _ _
      | inr e =>
        simp only [b, basis_inl, basis_inr]
        rw [(buildInvSym_mem G k S τ).1, buildInvSym_edge_vert, hsym, hEV]
    | inr e =>
      cases j with
      | inl w => simp only [b, basis_inr, basis_inl, buildInvSym_edge_vert, hEV]
      | inr e₂ => simp only [b, basis_inr, buildInvSym_edge_edge, hEE]
  rw [← (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).finrank_eq,
    Module.finrank_prod, Module.finrank_pi k, Module.finrank_pi k,
    card_symVertPair]
  simp [triangleCount, Nat.card_eq_fintype_card]

end InvSymBilin

/-! ### 3. Cartan–Koszul map and triangle-free criterion -/

section CartanKoszul

variable {V : Type u} [LinearOrder V] (G : SimpleGraph V)

/-- The cochain-level Cartan–Koszul map `Θ : (S² n_G^*)^{n_G} → C³(n_G, k)` sending an invariant
symmetric bilinear form `B` to `(x, y, z) ↦ B ⁅x, y⁆ z`. -/
def cartanKoszulMap (k : Type u) [Field k] :
    invSymBilinSubmodule G k →ₗ[k] (DaniMainkar k G [⋀^Fin 3]→ₗ[k] k) where
  toFun B :=
    { toFun := fun v ↦ B.val ⁅v 0, v 1⁆ (v 2)
      map_update_add' := fun v i x y ↦ by
        rcases i with ⟨iv, hi⟩; interval_cases iv
        · simp only [show (⟨0, hi⟩ : Fin 3) = 0 from rfl, Function.update_self,
            Function.update_of_ne (Fin.ne_of_val_ne (by omega) : (1 : Fin 3) ≠ 0),
            Function.update_of_ne (Fin.ne_of_val_ne (by omega) : (2 : Fin 3) ≠ 0),
            add_lie, map_add, LinearMap.add_apply]
        · simp only [show (⟨1, hi⟩ : Fin 3) = 1 from rfl, Function.update_self,
            Function.update_of_ne (Fin.ne_of_val_ne (by omega) : (0 : Fin 3) ≠ 1),
            Function.update_of_ne (Fin.ne_of_val_ne (by omega) : (2 : Fin 3) ≠ 1),
            lie_add, map_add, LinearMap.add_apply]
        · simp only [show (⟨2, hi⟩ : Fin 3) = 2 from rfl, Function.update_self,
            Function.update_of_ne (Fin.ne_of_val_ne (by omega) : (0 : Fin 3) ≠ 2),
            Function.update_of_ne (Fin.ne_of_val_ne (by omega) : (1 : Fin 3) ≠ 2), map_add]
      map_update_smul' := fun v i r x ↦ by
        rcases i with ⟨iv, hi⟩; interval_cases iv
        · simp only [show (⟨0, hi⟩ : Fin 3) = 0 from rfl, Function.update_self,
            Function.update_of_ne (Fin.ne_of_val_ne (by omega) : (1 : Fin 3) ≠ 0),
            Function.update_of_ne (Fin.ne_of_val_ne (by omega) : (2 : Fin 3) ≠ 0),
            smul_lie, map_smul, LinearMap.smul_apply]; rfl
        · simp only [show (⟨1, hi⟩ : Fin 3) = 1 from rfl, Function.update_self,
            Function.update_of_ne (Fin.ne_of_val_ne (by omega) : (0 : Fin 3) ≠ 1),
            Function.update_of_ne (Fin.ne_of_val_ne (by omega) : (2 : Fin 3) ≠ 1),
            lie_smul, map_smul, LinearMap.smul_apply]; rfl
        · simp only [show (⟨2, hi⟩ : Fin 3) = 2 from rfl, Function.update_self,
            Function.update_of_ne (Fin.ne_of_val_ne (by omega) : (0 : Fin 3) ≠ 2),
            Function.update_of_ne (Fin.ne_of_val_ne (by omega) : (1 : Fin 3) ≠ 2),
            map_smul]; rfl
      map_eq_zero_of_eq' := fun v i j hij hneq ↦ by
        have h12 : B.val ⁅v 0, v 1⁆ (v 1) = 0 := by
          have h := B.property.2 (v 0) (v 1) (v 1); rwa [lie_self, map_zero, add_zero] at h
        have h02 : B.val ⁅v 0, v 1⁆ (v 0) = 0 := by
          have h := B.property.2 (v 1) (v 0) (v 0); rw [lie_self, map_zero, add_zero] at h
          rw [← lie_skew (v 0) (v 1), map_neg, LinearMap.neg_apply, h, neg_zero]
        rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
        interval_cases iv <;> interval_cases jv
        · exact absurd rfl hneq
        · change v 0 = v 1 at hij; rw [hij, lie_self, map_zero, LinearMap.zero_apply]
        · change v 0 = v 2 at hij; rw [← hij]; exact h02
        · change v 1 = v 0 at hij; rw [hij, lie_self, map_zero, LinearMap.zero_apply]
        · exact absurd rfl hneq
        · change v 1 = v 2 at hij; rw [← hij]; exact h12
        · change v 2 = v 0 at hij; rw [hij]; exact h02
        · change v 2 = v 1 at hij; rw [hij]; exact h12
        · exact absurd rfl hneq }
  map_add' _ _ := by ext v; rfl
  map_smul' _ _ := by ext v; rfl

/-- Over an arbitrary field `k` (including characteristic `2`), the cochain-level Cartan–Koszul
map vanishes identically if and only if `G` is triangle-free (Menet `2612.33761v1`, Thm. 4.3). -/
theorem cartanKoszulMap_eq_zero_iff_cliqueFree (k : Type u) [Field k] [Finite V] :
    cartanKoszulMap G k = 0 ↔ G.CliqueFree 3 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (OrderedEdge G) := Fintype.ofFinite _
  constructor
  · intro h0 s hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
    have hadj_ab : G.Adj a b := hs.isClique (by simp) (by simp) hab
    have hadj_ac : G.Adj a c := hs.isClique (by simp) (by simp) hac
    have hadj_bc : G.Adj b c := hs.isClique (by simp) (by simp) hbc
    obtain ⟨t⟩ : Nonempty (OrderedTriangle G) := by
      rcases lt_or_gt_of_ne hab with h1 | h1 <;>
        rcases lt_or_gt_of_ne hac with h2 | h2 <;>
        rcases lt_or_gt_of_ne hbc with h3 | h3
      · exact ⟨⟨(a, b, c), h1, h3, hadj_ab, hadj_ac, hadj_bc⟩⟩
      · exact ⟨⟨(a, c, b), h2, h3, hadj_ac, hadj_ab, hadj_bc.symm⟩⟩
      · exact absurd (lt_trans h1 h3) (lt_asymm h2)
      · exact ⟨⟨(c, a, b), h2, h1, hadj_ac.symm, hadj_bc.symm, hadj_ab⟩⟩
      · exact ⟨⟨(b, a, c), h1, h2, hadj_ab.symm, hadj_bc, hadj_ac⟩⟩
      · exact absurd (lt_trans h2 h3) (lt_asymm h1)
      · exact ⟨⟨(b, c, a), h3, h2, hadj_bc, hadj_ab.symm, hadj_ac.symm⟩⟩
      · exact ⟨⟨(c, b, a), h3, h1, hadj_bc.symm, hadj_ac.symm, hadj_ab.symm⟩⟩
    let B : invSymBilinSubmodule G k :=
      ⟨buildInvSym G k 0 (fun _ ↦ 1), buildInvSym_mem G k 0 (fun _ ↦ 1)⟩
    have hzero : (cartanKoszulMap G k B)
        ![vertGen k G t.val.1, vertGen k G t.val.2.1, vertGen k G t.val.2.2] = 0 := by
      rw [h0]; rfl
    change buildInvSym G k 0 (fun _ ↦ 1)
      ⁅vertGen k G t.val.1, vertGen k G t.val.2.1⁆ (vertGen k G t.val.2.2) = 0 at hzero
    rw [bracket_vertGen_of_lt k G t.property.1 t.property.2.2.1, buildInvSym_edge_vert,
      gammaTri_lt G (fun _ ↦ 1) t.val.1 t.val.2.1 t.val.2.2
        t.property.1 t.property.2.1 t.property.2.2.1 t.property.2.2.2.1 t.property.2.2.2.2] at hzero
    exact one_ne_zero hzero
  · intro hcf
    refine LinearMap.ext fun B ↦ AlternatingMap.ext fun v ↦ ?_
    change B.val ⁅v 0, v 1⁆ (v 2) = 0
    have hemp : IsEmpty (OrderedTriangle G) := ⟨fun t ↦
      hcf {t.val.1, t.val.2.1, t.val.2.2} ⟨by
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact t.property.2.2.1
        · exact t.property.2.2.2.1
        · exact t.property.2.2.1.symm
        · exact absurd rfl hxy
        · exact t.property.2.2.2.2
        · exact t.property.2.2.2.1.symm
        · exact t.property.2.2.2.2.symm
        · exact absurd rfl hxy, by
        rw [Finset.card_insert_of_notMem, Finset.card_pair (ne_of_lt t.property.2.1)]
        simp [ne_of_lt t.property.1, ne_of_lt (t.property.1.trans t.property.2.1)]⟩⟩
    have hEV0 : ∀ (e : OrderedEdge G) (w : V), B.val (edgeGen k G e) (vertGen k G w) = 0 :=
      fun e w ↦ by
        by_cases h1 : G.Adj e.val.1 w
        · by_cases h2 : G.Adj e.val.2 w
          · exfalso
            rcases lt_or_gt_of_ne (fun h : w = e.val.1 ↦ G.loopless.irrefl w (h ▸ h1.symm)) with
              hw | hw
            · exact hemp.elim ⟨(w, e.val.1, e.val.2),
                hw, e.property.1, h1.symm, h2.symm, e.property.2⟩
            · rcases lt_or_gt_of_ne (fun h : w = e.val.2 ↦ G.loopless.irrefl w (h ▸ h2.symm)) with
                hw2 | hw2
              · exact hemp.elim ⟨(e.val.1, w, e.val.2), hw, hw2, h1, e.property.2, h2.symm⟩
              · exact hemp.elim ⟨(e.val.1, e.val.2, w), e.property.1, hw2, e.property.2, h1, h2⟩
          · have h := B.property.2 (vertGen k G e.val.1) (vertGen k G w) (vertGen k G e.val.2)
            rw [bracket_vertGen_of_lt k G e.property.1 e.property.2,
              bracket_vertGen_of_not_adj k G (fun ha ↦ h2 ha.symm), map_zero, add_zero] at h
            exact h
        · have h := B.property.2 (vertGen k G e.val.2) (vertGen k G w) (vertGen k G e.val.1)
          have hbr1 : ⁅vertGen k G e.val.2, vertGen k G e.val.1⁆ = -edgeGen k G e := by
            rw [← lie_skew, bracket_vertGen_of_lt k G e.property.1 e.property.2]
          rw [hbr1, bracket_vertGen_of_not_adj k G (fun ha ↦ h1 ha.symm), map_zero, add_zero,
            map_neg, LinearMap.neg_apply, neg_eq_zero] at h
          exact h
    have hEE0 : ∀ e₁ e₂ : OrderedEdge G, B.val (edgeGen k G e₁) (edgeGen k G e₂) = 0 :=
      fun e₁ e₂ ↦ by
        have h := B.property.2 (vertGen k G e₁.val.1) (edgeGen k G e₂) (vertGen k G e₁.val.2)
        rw [bracket_vertGen_of_lt k G e₁.property.1 e₁.property.2,
          dmBrEdgeLeft, map_zero, add_zero] at h
        exact h
    have hx_edge : ⁅v 0, v 1⁆ = ∑ e : OrderedEdge G, ⁅v 0, v 1⁆.edge e • edgeGen k G e := by
      have hv_s : ∀ (s : Finset (OrderedEdge G)) (f : OrderedEdge G → DaniMainkar k G) (t : V),
          (∑ i ∈ s, f i).vert t = ∑ i ∈ s, (f i).vert t := fun s f t ↦ by
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          change (f a).vert t + (∑ i ∈ s, f i).vert t = _; rw [ih]
      have he_s : ∀ (s : Finset (OrderedEdge G)) (f : OrderedEdge G → DaniMainkar k G)
          (t : OrderedEdge G), (∑ i ∈ s, f i).edge t = ∑ i ∈ s, (f i).edge t := fun s f t ↦ by
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          change (f a).edge t + (∑ i ∈ s, f i).edge t = _; rw [ih]
      ext t
      · rw [bracket_vert, hv_s]; simp [edgeGen_vert]
      · rw [he_s]; simp [edgeGen, Pi.single_apply]
    rw [hx_edge, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero]; right
    rw [show v 2 = ∑ i, (basis k G).repr (v 2) i • basis k G i from
      ((basis k G).sum_repr (v 2)).symm, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_eq_zero]; right
    cases i with
    | inl w => rw [basis_inl]; exact hEV0 e w
    | inr e₂ => rw [basis_inr]; exact hEE0 e e₂

end CartanKoszul

/-! ### 4. Universal weight-(-3) vanishing of alternating adjoint 2-cocycles -/

section WeightNeg3

variable {V : Type u} [LinearOrder V] (G : SimpleGraph V)

/-- An alternating adjoint `2`-cocycle `φ : L(G) [⋀^Fin 2]→ₗ[k] L(G)` has weight `-3` if it
vanishes whenever either input is a vertex generator (equivalently `φ(V_k, n_G) = 0` and
`φ(E_k, E_k) ⊆ V_k`). -/
def IsWeightNeg3AdjointCocycle (k : Type u) [Field k]
    (φ : DaniMainkar k G [⋀^Fin 2]→ₗ[k] DaniMainkar k G) : Prop :=
  ceDifferential k (DaniMainkar k G) (DaniMainkar k G) 2 φ = 0 ∧
  ∀ (v : V) (x : DaniMainkar k G), φ ![vertGen k G v, x] = 0

/-- Universal weight-`-3` vanishing (Menet `2612.33761v1`, Thm. 7.3): over an arbitrary field `k`
(including characteristic `2`), every alternating weight-`-3` adjoint `2`-cocycle on
`DaniMainkar k G` is identically zero. -/
theorem weightNeg3AdjointCocycle_eq_zero (k : Type u) [Field k] [Finite V]
    (φ : DaniMainkar k G [⋀^Fin 2]→ₗ[k] DaniMainkar k G)
    (hφ : IsWeightNeg3AdjointCocycle G k φ) : φ = 0 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (OrderedEdge G) := Fintype.ofFinite _
  obtain ⟨hcoc, hvan⟩ := hφ
  have hvan_r : ∀ (x : DaniMainkar k G) (v : V), φ ![x, vertGen k G v] = 0 := fun x v ↦ by
    have hsw := φ.map_swap ![vertGen k G v, x] (by decide : (0 : Fin 2) ≠ 1)
    have harg : ![vertGen k G v, x] ∘ Equiv.swap (0 : Fin 2) 1 = ![x, vertGen k G v] := by
      funext i; fin_cases i <;> rfl
    rw [harg, hvan v x, neg_zero] at hsw; exact hsw
  have hEE : ∀ e₁ e₂ : OrderedEdge G, φ ![edgeGen k G e₁, edgeGen k G e₂] = 0 := fun e₁ e₂ ↦ by
    have h0 : (ceDifferential k (DaniMainkar k G) (DaniMainkar k G) 2 φ)
        ![vertGen k G e₁.val.1, vertGen k G e₁.val.2, edgeGen k G e₂] = 0 := by rw [hcoc]; rfl
    rw [ceDifferential_succ_apply] at h0
    have hsum1 : ∑ i : Fin 3, (-1 : ℤ) ^ i.val •
        ⁅![vertGen k G e₁.val.1, vertGen k G e₁.val.2, edgeGen k G e₂] i,
          φ (i.removeNth ![vertGen k G e₁.val.1, vertGen k G e₁.val.2, edgeGen k G e₂])⁆ = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        fin_cases i
        · have : Fin.removeNth (0 : Fin 3)
              ![vertGen k G e₁.val.1, vertGen k G e₁.val.2, edgeGen k G e₂] =
              ![vertGen k G e₁.val.2, edgeGen k G e₂] := by funext j; fin_cases j <;> rfl
          change (-1 : ℤ) ^ 0 • ⁅vertGen k G e₁.val.1,
            φ (Fin.removeNth (0 : Fin 3)
              ![vertGen k G e₁.val.1, vertGen k G e₁.val.2, edgeGen k G e₂])⁆ = 0
          rw [this, hvan, lie_zero, smul_zero]
        · have : Fin.removeNth (1 : Fin 3)
              ![vertGen k G e₁.val.1, vertGen k G e₁.val.2, edgeGen k G e₂] =
              ![vertGen k G e₁.val.1, edgeGen k G e₂] := by funext j; fin_cases j <;> rfl
          change (-1 : ℤ) ^ 1 • ⁅vertGen k G e₁.val.2,
            φ (Fin.removeNth (1 : Fin 3)
              ![vertGen k G e₁.val.1, vertGen k G e₁.val.2, edgeGen k G e₂])⁆ = 0
          rw [this, hvan, lie_zero, smul_zero]
        · change (-1 : ℤ) ^ 2 • ⁅edgeGen k G e₂, _⁆ = 0; rw [dmBrEdgeLeft, smul_zero]
    rw [hsum1, zero_add] at h0
    have h01 : (0 : Fin 3) < 1 := by decide
    rw [Finset.sum_eq_single ⟨((0 : Fin 3), (1 : Fin 3)), h01⟩] at h0
    · have harg : Matrix.vecCons ⁅vertGen k G e₁.val.1, vertGen k G e₁.val.2⁆
          (removeTwo (0 : Fin 3) (1 : Fin 3) h01
            ![vertGen k G e₁.val.1, vertGen k G e₁.val.2, edgeGen k G e₂]) =
          ![edgeGen k G e₁, edgeGen k G e₂] := by
        rw [bracket_vertGen_of_lt k G e₁.property.1 e₁.property.2]
        funext j; fin_cases j <;> rfl
      change (-1 : ℤ) ^ (0 + 1) • φ (Matrix.vecCons ⁅vertGen k G e₁.val.1, vertGen k G e₁.val.2⁆
        (removeTwo (0 : Fin 3) (1 : Fin 3) h01
          ![vertGen k G e₁.val.1, vertGen k G e₁.val.2, edgeGen k G e₂])) = 0 at h0
      rw [harg] at h0; simpa using h0
    · rintro ⟨⟨a, b⟩, hab⟩ _ hne
      fin_cases a <;> fin_cases b <;> try (exfalso; exact absurd hab (by decide))
      · exact absurd rfl hne
      · change (-1 : ℤ) ^ (0 + 2) • φ (Matrix.vecCons
          ⁅vertGen k G e₁.val.1, edgeGen k G e₂⁆ _) = 0
        rw [dmBrEdgeRight, φ.map_coord_zero 0 rfl, smul_zero]
      · change (-1 : ℤ) ^ (1 + 2) • φ (Matrix.vecCons
          ⁅vertGen k G e₁.val.2, edgeGen k G e₂⁆ _) = 0
        rw [dmBrEdgeRight, φ.map_coord_zero 0 rfl, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine AlternatingMap.ext fun v ↦ ?_
  let b := basis k G
  have hupd0' : ∀ (x y z : DaniMainkar k G), Function.update ![x, y] 0 z = ![z, y] :=
    fun x y z ↦ by funext t; fin_cases t <;> rfl
  have hupd1' : ∀ (x y z : DaniMainkar k G), Function.update ![x, y] 1 z = ![x, z] :=
    fun x y z ↦ by funext t; fin_cases t <;> rfl
  rw [show v = ![v 0, v 1] from by funext i; fin_cases i <;> rfl]
  change φ ![v 0, v 1] = 0
  rw [show ![v 0, v 1] = Function.update ![v 0, v 1] 0 (v 0) from (hupd0' _ _ _).symm,
    ← b.sum_repr (v 0), φ.map_update_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [φ.map_update_smul, hupd0',
    show ![b i, v 1] = Function.update ![b i, v 1] 1 (v 1) from (hupd1' _ _ _).symm,
    ← b.sum_repr (v 1), φ.map_update_sum, smul_eq_zero]; right
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [φ.map_update_smul, hupd1']
  have hbij : φ ![b i, b j] = 0 := by
    cases i with
    | inl u => rw [basis_inl]; exact hvan u _
    | inr e₁ => cases j with
      | inl w => rw [basis_inl]; exact hvan_r _ w
      | inr e₂ => rw [basis_inr, basis_inr]; exact hEE e₁ e₂
  rw [hbij, smul_zero]

end WeightNeg3

end DaniMainkar
