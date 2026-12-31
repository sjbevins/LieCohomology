/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.Hypergraph.Basic
public import LieCohomology.DaniMainkar.Essential
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Order
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Maurer–Cartan algebra of a hypergraph `L_∞`-algebra

Formalizes the Maurer–Cartan algebra `C^•(L(G)) = (Sym(L(G)[1]^∨), d)` of Aldi–Bevins (2024)
(`arXiv:2212.13608`, Definition 1 & Remark 7):

* `Hypergraph.MCMonomial`: basis monomials (exterior in vertices and even-sized edges,
  polynomial in odd-sized edges).
* `Hypergraph.MCCochain k G p`: degree-`p` Maurer–Cartan cochains over any field `k`.
* `Hypergraph.mcDiff`: degree-`+1` differential satisfying `d ∘ d = 0` (`mcDiff_comp_mcDiff`).
* `Hypergraph.HyperCohomology` and `Hypergraph.hyperBetti`.
* Vertex-deletion operators `mcMulVert` (`Δ_v`), `mcContractVert` (`θ_v`), and
  `mcMulSingletonEdge` (`φ_v`) with all 6 algebraic identities for Lemma 13 / Example 15.
* Remark 18 (`moduleFinite_hyperCohomology_of_no_singleton`).
* Simple-graph bridge (`hyperBetti_ofSimpleGraph_eq_bettiNumber`).
-/

@[expose] public section

universe u

namespace Hypergraph

open DaniMainkarHypergraph

/-- A basis monomial of the Maurer–Cartan algebra `C^•(L(G))`: exterior in vertex variables
`x_v^*` (degree `1`) and even-sized edge variables `x_e^*` (odd degree `|e| - 1`), and polynomial
in odd-sized edge variables `x_e^*` (even degree `|e| - 1`). -/
@[ext]
structure MCMonomial {V : Type u} (G : SimpleHypergraph V) where
  /-- Exterior product of vertex generators `x_v^*`. -/
  verts : Finset V
  /-- Multiplicity vector of hyperedge generators `x_e^*`. -/
  edges : G.Edge →₀ ℕ
  /-- Even-sized hyperedge generators are exterior (multiplicity at most `1`). -/
  even_le_one : ∀ e : G.Edge, Even e.val.card → edges e ≤ 1

namespace MCMonomial

variable {V : Type u} {G : SimpleHypergraph V}

/-- Total Maurer–Cartan degree of a monomial: `|verts| + ∑_e edges(e) * (|e| - 1)`. -/
def deg (m : MCMonomial G) : ℕ :=
  m.verts.card + m.edges.sum fun e c ↦ c * (e.val.card - 1)

/-- The identity (empty) monomial of degree `0`. -/
def one : MCMonomial G where
  verts := ∅
  edges := 0
  even_le_one _ _ := Nat.zero_le 1

/-- Degree of `one` is `0`. -/
@[simp] lemma deg_one : (one : MCMonomial G).deg = 0 := by
  simp [one, deg]

/-- Equality of monomials reduces to equality of `verts` and `edges`. -/
lemma eq_iff (m₁ m₂ : MCMonomial G) :
    m₁ = m₂ ↔ m₁.verts = m₂.verts ∧ m₁.edges = m₂.edges := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩; cases m₁; cases m₂; congr

end MCMonomial

/-- Index type of basis monomials of degree `p` in `C^•(L(G))`. -/
abbrev MCCochainIdx {V : Type u} (G : SimpleHypergraph V) (p : ℕ) : Type u :=
  { m : MCMonomial G // m.deg = p }

/-- The space `C^p(L(G))` of degree-`p` Maurer–Cartan cochains over `k`. -/
abbrev MCCochain (k : Type u) [Field k] {V : Type u} (G : SimpleHypergraph V) (p : ℕ) : Type u :=
  MCCochainIdx G p →₀ k

section Signs

variable {V : Type u} [LinearOrder V]

/-- Canonical strict order on finite sets of vertices induced by `Finset.sort`. -/
def edgeLt (e₁ e₂ : Finset V) : Prop :=
  e₁.sort (· ≤ ·) < e₂.sort (· ≤ ·)

/-- `edgeLt` is a strict linear order property: trichotomy for distinct sets. -/
lemma edgeLt_trichotomy {e₁ e₂ : Finset V} (hne : e₁ ≠ e₂) :
    edgeLt e₁ e₂ ∨ edgeLt e₂ e₁ := by
  rcases lt_trichotomy (e₁.sort (· ≤ ·)) (e₂.sort (· ≤ ·)) with h | h | h
  · exact Or.inl h
  · exfalso; apply hne
    have := congrArg List.toFinset h
    simpa [Finset.sort_toFinset] using this
  · exact Or.inr h

/-- Asymmetry of `edgeLt`. -/
lemma edgeLt_asymm {e₁ e₂ : Finset V} (h : edgeLt e₁ e₂) : ¬edgeLt e₂ e₁ :=
  lt_asymm h

/-- Number of inversions `(s, t) ∈ S × T` with `t < s`. -/
def invCount (S T : Finset V) : ℕ :=
  ((S ×ˢ T).filter fun p ↦ p.2 < p.1).card

/-- Number of elements of `S` strictly less than `v`. -/
def ltCount (S : Finset V) (v : V) : ℕ :=
  (S.filter (· < v)).card

/-- For disjoint sets `A, B`, `invCount A B + invCount B A = |A| * |B|`. -/
lemma invCount_add_swap {A B : Finset V} (hdisj : Disjoint A B) :
    invCount A B + invCount B A = A.card * B.card := by
  unfold invCount
  have hbij : ((B ×ˢ A).filter fun p ↦ p.2 < p.1).card =
      ((A ×ˢ B).filter fun p ↦ p.1 < p.2).card :=
    Finset.card_bij (fun p _ ↦ (p.2, p.1))
      (fun ⟨b, a⟩ hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
      (fun ⟨a, b⟩ hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩)
  rw [hbij, ← Finset.card_union_of_disjoint]
  · have hEq : ((A ×ˢ B).filter fun p ↦ p.2 < p.1) ∪ ((A ×ˢ B).filter fun p ↦ p.1 < p.2) =
        A ×ˢ B := by
      ext ⟨a, b⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro ⟨ha, hb⟩
        have hne : a ≠ b := fun heq ↦ Finset.disjoint_left.mp hdisj ha (heq ▸ hb)
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inr ⟨⟨ha, hb⟩, h⟩
        · exact Or.inl ⟨⟨ha, hb⟩, h⟩
    rw [hEq, Finset.card_product]
  · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2

/-- Additivity of `invCount` on the left over disjoint unions. -/
lemma invCount_union_left {A B C : Finset V} (hAB : Disjoint A B) :
    invCount (A ∪ B) C = invCount A C + invCount B C := by
  unfold invCount
  rw [Finset.union_product, Finset.filter_union, Finset.card_union_of_disjoint]
  refine Finset.disjoint_left.mpr fun ⟨x, _⟩ hx1 hx2 ↦ ?_
  exact Finset.disjoint_left.mp hAB (Finset.mem_product.mp (Finset.mem_filter.mp hx1).1).1
    (Finset.mem_product.mp (Finset.mem_filter.mp hx2).1).1

/-- Additivity of `invCount` on the right over disjoint unions. -/
lemma invCount_union_right {A B C : Finset V} (hBC : Disjoint B C) :
    invCount A (B ∪ C) = invCount A B + invCount A C := by
  unfold invCount
  rw [Finset.product_union, Finset.filter_union, Finset.card_union_of_disjoint]
  refine Finset.disjoint_left.mpr fun ⟨_, y⟩ hy1 hy2 ↦ ?_
  exact Finset.disjoint_left.mp hBC (Finset.mem_product.mp (Finset.mem_filter.mp hy1).1).2
    (Finset.mem_product.mp (Finset.mem_filter.mp hy2).1).2

/-- `invCount S {v} = S.card - ltCount S v` when `v ∉ S`. -/
lemma invCount_singleton_right {S : Finset V} {v : V} (hv : v ∉ S) :
    invCount S {v} + ltCount S v = S.card := by
  unfold invCount ltCount
  have h1 : ((S ×ˢ ({v} : Finset V)).filter fun p ↦ p.2 < p.1).card = (S.filter (v < ·)).card :=
    Finset.card_bij (fun p _ ↦ p.1)
      (fun ⟨a, b⟩ hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp ⊢
        exact ⟨hp.1.1, hp.1.2 ▸ hp.2⟩)
      (fun ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 ha ↦ by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at h1 h2
        exact Prod.ext ha (h1.1.2.trans h2.1.2.symm))
      (fun a ha ↦ by
        simp only [Finset.mem_filter] at ha
        exact ⟨(a, v), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨ha.1, Finset.mem_singleton_self v⟩, ha.2⟩, rfl⟩)
  rw [h1, ← Finset.card_union_of_disjoint]
  · congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
    · intro ha
      have hne : a ≠ v := fun h ↦ hv (h ▸ ha)
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inr ⟨ha, h⟩
      · exact Or.inl ⟨ha, h⟩
  · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2

/-- Subtract one copy of edge `e` from a monomial's edge multiset. -/
noncomputable abbrev edgeDec {G : SimpleHypergraph V} (μ : G.Edge →₀ ℕ) (e : G.Edge) :
    G.Edge →₀ ℕ :=
  μ - Finsupp.single e (1 : ℕ)

omit [LinearOrder V] in
/-- Pointwise evaluation of `edgeDec`. -/
@[simp] lemma edgeDec_apply {G : SimpleHypergraph V} (μ : G.Edge →₀ ℕ) (e e' : G.Edge) :
    edgeDec μ e e' = μ e' - Finsupp.single e (1 : ℕ) e' :=
  rfl

/-- Number of even-sized edges in `μ.support` strictly less than `e` under `edgeLt`. -/
noncomputable def evenLtCount {G : SimpleHypergraph V} (μ : G.Edge →₀ ℕ) (e : G.Edge) : ℕ := by
  classical
  exact (μ.support.filter fun e' ↦ Even e'.val.card ∧ edgeLt e'.val e.val).card

/-- Removing one copy of an odd-sized edge does not change `evenLtCount`. -/
lemma evenLtCount_sub_odd {G : SimpleHypergraph V} (μ : G.Edge →₀ ℕ) (e₁ e₂ : G.Edge)
    (hodd : ¬Even e₁.val.card) :
    evenLtCount (edgeDec μ e₁) e₂ = evenLtCount μ e₂ := by
  classical
  unfold evenLtCount
  congr 1; ext e'; simp only [Finset.mem_filter, Finsupp.mem_support_iff, edgeDec_apply]
  constructor
  · rintro ⟨hne, hev, hlt⟩
    refine ⟨?_, hev, hlt⟩
    intro h0; apply hne; simp [h0]
  · rintro ⟨hne, hev, hlt⟩
    have hne1 : e' ≠ e₁ := fun h ↦ hodd (h ▸ hev)
    refine ⟨?_, hev, hlt⟩
    simp [Finsupp.single_eq_of_ne hne1, hne]

/-- Removing one copy of an even-sized edge `e₁` decreases `evenLtCount _ e₂` by `1` iff
`edgeLt e₁ e₂`. -/
lemma evenLtCount_sub_even {G : SimpleHypergraph V} (μ : G.Edge →₀ ℕ) (e₁ e₂ : G.Edge)
    (he1 : Even e₁.val.card) (hmem : e₁ ∈ μ.support)
    (hsub : edgeDec μ e₁ e₁ = 0) :
    evenLtCount (edgeDec μ e₁) e₂ =
      open scoped Classical in
      if edgeLt e₁.val e₂.val then evenLtCount μ e₂ - 1 else evenLtCount μ e₂ := by
  classical
  have hfilt : ((edgeDec μ e₁).support.filter
      fun e' ↦ Even e'.val.card ∧ edgeLt e'.val e₂.val) =
      (μ.support.filter fun e' ↦ Even e'.val.card ∧ edgeLt e'.val e₂.val).erase e₁ := by
    ext e'; simp only [Finset.mem_filter, Finset.mem_erase, Finsupp.mem_support_iff]
    by_cases h : e' = e₁
    · subst h; simp [hsub]
    · simp [h, edgeDec_apply, Finsupp.single_eq_of_ne h]
  unfold evenLtCount
  rw [hfilt]
  by_cases hc : edgeLt e₁.val e₂.val
  · rw [ite_eq_left hc, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hmem, he1, hc⟩)]
  · rw [ite_eq_right hc, Finset.erase_eq_of_notMem]
    intro h; exact hc (Finset.mem_filter.mp h).2.2

/-- Sign exponent when differentiating a monomial `m = (S, μ)` with respect to edge `e`. -/
noncomputable def diffSignExp {G : SimpleHypergraph V} (m : MCMonomial G) (e : G.Edge) : ℕ :=
  m.verts.card + invCount m.verts e.val + if Even e.val.card then evenLtCount m.edges e else 0

/-- Degree of the monomial obtained by replacing one copy of edge `e` by its vertices `e.val`. -/
lemma deg_diff_step {G : SimpleHypergraph V} (m : MCMonomial G) (e : G.Edge)
    (hmem : e ∈ m.edges.support) (hdisj : Disjoint m.verts e.val) :
    (⟨m.verts ∪ e.val, edgeDec m.edges e, fun e' he' ↦
      le_trans (Nat.sub_le _ _) (m.even_le_one e' he')⟩ : MCMonomial G).deg = m.deg + 1 := by
  classical
  have hpos : 1 ≤ m.edges e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
  have he1 : 1 ≤ e.val.card := Finset.card_pos.mpr (G.nonempty_of_mem e.val e.property)
  have hsum : (edgeDec m.edges e).sum (fun e' c ↦ c * (e'.val.card - 1)) +
      (e.val.card - 1) = m.edges.sum (fun e' c ↦ c * (e'.val.card - 1)) := by
    have hsplit : m.edges = edgeDec m.edges e + Finsupp.single e (1 : ℕ) := by
      ext e'; by_cases h : e' = e
      · subst h
        change m.edges e' = edgeDec m.edges e' e' + Finsupp.single e' (1 : ℕ) e'
        rw [edgeDec_apply, Finsupp.single_eq_same]; omega
      · change m.edges e' = edgeDec m.edges e e' + Finsupp.single e (1 : ℕ) e'
        rw [edgeDec_apply, Finsupp.single_eq_of_ne h]; simp
    conv_rhs => rw [hsplit]
    rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      Finsupp.sum_single_index (zero_mul _), one_mul]
  dsimp only [MCMonomial.deg]
  rw [Finset.card_union_of_disjoint hdisj]
  omega

end Signs

section Differential

variable (k : Type u) [Field k] {V : Type u} [LinearOrder V] (G : SimpleHypergraph V)

/-- Action of the Maurer–Cartan differential on a single basis monomial `m`. -/
noncomputable def mcDiffBasis {p : ℕ} (m : MCCochainIdx G p) : MCCochain k G (p + 1) := by
  classical
  exact m.val.edges.support.attach.sum fun ⟨e, he⟩ ↦
    if hdisj : Disjoint m.val.verts e.val then
      ((m.val.edges e : k) * (-1 : k) ^ (diffSignExp m.val e)) •
        Finsupp.single ⟨⟨m.val.verts ∪ e.val, edgeDec m.val.edges e, fun e' he' ↦
          le_trans (Nat.sub_le _ _) (m.val.even_le_one e' he')⟩,
          (deg_diff_step m.val e he hdisj).trans (congrArg (· + 1) m.property)⟩ 1
    else 0

/-- The Maurer–Cartan differential `d : C^p(L(G)) → C^{p+1}(L(G))`. -/
noncomputable def mcDiff (p : ℕ) : MCCochain k G p →ₗ[k] MCCochain k G (p + 1) :=
  Finsupp.lsum k fun m ↦ LinearMap.toSpanSingleton k _ (mcDiffBasis k G m)

/-- Evaluation of `mcDiff` on a single basis element. -/
@[simp] lemma mcDiff_single {p : ℕ} (m : MCCochainIdx G p) (c : k) :
    mcDiff k G p (Finsupp.single m c) = c • mcDiffBasis k G m := by
  simp [mcDiff]

/-- Fundamental parity cancellation lemma for two distinct edges `e₁ ≠ e₂` in `d^2 = 0`. -/
private lemma diff_pair_sign_cancel (m : MCMonomial G) (e₁ e₂ : G.Edge) (hne : e₁ ≠ e₂)
    (he₁ : e₁ ∈ m.edges.support) (he₂ : e₂ ∈ m.edges.support)
    (hd₁ : Disjoint m.verts e₁.val) (hd₂ : Disjoint m.verts e₂.val)
    (hd₁₂ : Disjoint e₁.val e₂.val) :
    let m₁ : MCMonomial G := ⟨m.verts ∪ e₁.val, edgeDec m.edges e₁, fun e' h ↦
      le_trans (Nat.sub_le _ _) (m.even_le_one e' h)⟩
    let m₂ : MCMonomial G := ⟨m.verts ∪ e₂.val, edgeDec m.edges e₂, fun e' h ↦
      le_trans (Nat.sub_le _ _) (m.even_le_one e' h)⟩
    (-1 : k) ^ (diffSignExp m e₁ + diffSignExp m₁ e₂) +
      (-1 : k) ^ (diffSignExp m e₂ + diffSignExp m₂ e₁) = 0 := by
  classical
  intro m₁ m₂
  have hev_step : ∀ (a b : G.Edge), a ≠ b → a ∈ m.edges.support →
      (if Even b.val.card then evenLtCount (edgeDec m.edges a) b else 0) =
      (if Even b.val.card then evenLtCount m.edges b else 0) -
        (if Even a.val.card ∧ Even b.val.card ∧ edgeLt a.val b.val then 1 else 0) :=
    fun a b hab ha ↦ by
      by_cases hb : Even b.val.card
      · rw [ite_eq_left hb, ite_eq_left hb]
        by_cases hae : Even a.val.card
        · have hsub0 : edgeDec m.edges a a = 0 := by
            have hle := m.even_le_one a hae
            rw [edgeDec_apply, Finsupp.single_eq_same]; omega
          have hfilt : ((edgeDec m.edges a).support.filter
              fun e' ↦ Even e'.val.card ∧ edgeLt e'.val b.val) =
              (m.edges.support.filter fun e' ↦ Even e'.val.card ∧ edgeLt e'.val b.val).erase a := by
            ext e'; simp only [Finset.mem_filter, Finset.mem_erase, Finsupp.mem_support_iff]
            by_cases h : e' = a
            · subst h; simp [hsub0]
            · simp [h, edgeDec_apply, Finsupp.single_eq_of_ne h]
          unfold evenLtCount; rw [hfilt]
          by_cases hlt : edgeLt a.val b.val
          · rw [ite_eq_left ⟨hae, hb, hlt⟩,
              Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ha, hae, hlt⟩)]
          · rw [ite_eq_right (fun h ↦ hlt h.2.2), Nat.sub_zero,
              Finset.erase_eq_of_notMem (fun h ↦ hlt (Finset.mem_filter.mp h).2.2)]
        · rw [evenLtCount_sub_odd m.edges a b hae, ite_eq_right (fun h ↦ hae h.1), Nat.sub_zero]
      · simp [hb]
  have hexp_mod : ∀ (a b : G.Edge), a ≠ b → a ∈ m.edges.support → Disjoint m.verts a.val →
      Disjoint a.val b.val →
      diffSignExp m a + diffSignExp ⟨m.verts ∪ a.val, edgeDec m.edges a, fun e' h ↦
          le_trans (Nat.sub_le _ _) (m.even_le_one e' h)⟩ b =
        (diffSignExp m a + diffSignExp m b) + a.val.card + invCount a.val b.val -
          (if Even a.val.card ∧ Even b.val.card ∧ edgeLt a.val b.val then 1 else 0) :=
    fun a b hab ha hda hdab ↦ by
      have hsub := hev_step a b hab ha
      have hle_ev : (if Even a.val.card ∧ Even b.val.card ∧ edgeLt a.val b.val then 1 else 0) ≤
          (if Even b.val.card then evenLtCount m.edges b else 0) := by
        split_ifs with h1 h2
        · exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, h1.1, h1.2.2⟩⟩
        · exact (h2 h1.2.1).elim
        · exact Nat.zero_le _
        · exact Nat.zero_le _
      dsimp only [diffSignExp]
      rw [Finset.card_union_of_disjoint hda, invCount_union_left hda, hsub]
      omega
  have h1 := hexp_mod e₁ e₂ hne he₁ hd₁ hd₁₂
  have h2 := hexp_mod e₂ e₁ hne.symm he₂ hd₂ hd₁₂.symm
  let A := diffSignExp m e₁ + diffSignExp m e₂
  have hswap := invCount_add_swap hd₁₂
  have hpow_add : ∀ x y : ℕ, (x + y) % 2 = 1 → (-1 : k) ^ x + (-1 : k) ^ y = 0 := fun x y hxy ↦ by
    have hcases : (x % 2 = 0 ∧ y % 2 = 1) ∨ (x % 2 = 1 ∧ y % 2 = 0) := by omega
    rcases hcases with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [show (-1 : k) ^ x = 1 from by rw [← Nat.div_add_mod x 2, hx, add_zero, pow_mul]; simp,
        show (-1 : k) ^ y = -1 from by rw [← Nat.div_add_mod y 2, hy, pow_add, pow_mul]; simp]
      ring
    · rw [show (-1 : k) ^ x = -1 from by rw [← Nat.div_add_mod x 2, hx, pow_add, pow_mul]; simp,
        show (-1 : k) ^ y = 1 from by rw [← Nat.div_add_mod y 2, hy, add_zero, pow_mul]; simp]
      ring
  have hle_ev1 : (if Even e₁.val.card ∧ Even e₂.val.card ∧ edgeLt e₁.val e₂.val then 1 else 0) ≤
      A := by
    split_ifs with h
    · have : 1 ≤ diffSignExp m e₂ := by
        dsimp only [diffSignExp]; rw [ite_eq_left h.2.1]
        have hne_f : (m.edges.support.filter
            fun e' ↦ Even e'.val.card ∧ edgeLt e'.val e₂.val).Nonempty :=
          ⟨e₁, Finset.mem_filter.mpr ⟨he₁, h.1, h.2.2⟩⟩
        have hpos := Finset.card_pos.mpr hne_f
        unfold evenLtCount; omega
      omega
    · exact Nat.zero_le _
  have hle_ev2 : (if Even e₂.val.card ∧ Even e₁.val.card ∧ edgeLt e₂.val e₁.val then 1 else 0) ≤
      A := by
    split_ifs with h
    · have : 1 ≤ diffSignExp m e₁ := by
        dsimp only [diffSignExp]; rw [ite_eq_left h.2.1]
        have hne_f : (m.edges.support.filter
            fun e' ↦ Even e'.val.card ∧ edgeLt e'.val e₁.val).Nonempty :=
          ⟨e₂, Finset.mem_filter.mpr ⟨he₂, h.1, h.2.2⟩⟩
        have hpos := Finset.card_pos.mpr hne_f
        unfold evenLtCount; omega
      omega
    · exact Nat.zero_le _
  have hpar : (diffSignExp m e₁ + diffSignExp m₁ e₂ +
      (diffSignExp m e₂ + diffSignExp m₂ e₁)) % 2 = 1 := by
    rw [h1, h2]
    have htri : (if Even e₁.val.card ∧ Even e₂.val.card ∧ edgeLt e₁.val e₂.val then 1 else 0) +
        (if Even e₂.val.card ∧ Even e₁.val.card ∧ edgeLt e₂.val e₁.val then 1 else 0) =
        if Even e₁.val.card ∧ Even e₂.val.card then 1 else 0 := by
      by_cases hev : Even e₁.val.card ∧ Even e₂.val.card
      · rw [ite_eq_left hev]
        rcases edgeLt_trichotomy (fun h ↦ hne (Subtype.ext h)) with hlt | hgt
        · rw [ite_eq_left ⟨hev.1, hev.2, hlt⟩, ite_eq_right (fun h ↦ edgeLt_asymm hlt h.2.2)]
        · rw [ite_eq_right (fun h ↦ edgeLt_asymm hgt h.2.2), ite_eq_left ⟨hev.2, hev.1, hgt⟩]
      · rw [ite_eq_right hev, ite_eq_right (fun h ↦ hev ⟨h.1, h.2.1⟩),
          ite_eq_right (fun h ↦ hev ⟨h.2.1, h.1⟩)]
    have hparity_prod : (e₁.val.card + e₂.val.card + e₁.val.card * e₂.val.card +
        if Even e₁.val.card ∧ Even e₂.val.card then 1 else 0) % 2 = 1 := by
      rcases Nat.even_or_odd e₁.val.card with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
        rcases Nat.even_or_odd e₂.val.card with ⟨b, hb⟩ | ⟨b, hb⟩
      · have he1 : Even e₁.val.card := ⟨a, ha⟩
        have he2 : Even e₂.val.card := ⟨b, hb⟩
        rw [ite_eq_left ⟨he1, he2⟩, ha, hb]
        have : (a + a + (b + b) + (a + a) * (b + b) + 1) =
            2 * (a + b + 2 * a * b) + 1 := by ring
        omega
      · have hne2 : ¬Even e₂.val.card := by rw [hb]; exact Nat.not_even_bit1 b
        rw [ite_eq_right (fun h ↦ hne2 h.2), ha, hb]
        have : (a + a + (2 * b + 1) + (a + a) * (2 * b + 1) + 0) =
            2 * (a + b + a * (2 * b + 1)) + 1 := by ring
        omega
      · have hne1 : ¬Even e₁.val.card := by rw [ha]; exact Nat.not_even_bit1 a
        rw [ite_eq_right (fun h ↦ hne1 h.1), ha, hb]
        have : (2 * a + 1 + (b + b) + (2 * a + 1) * (b + b) + 0) =
            2 * (a + b + (2 * a + 1) * b) + 1 := by ring
        omega
      · have hne1 : ¬Even e₁.val.card := by rw [ha]; exact Nat.not_even_bit1 a
        rw [ite_eq_right (fun h ↦ hne1 h.1), ha, hb]
        have : (2 * a + 1 + (2 * b + 1) + (2 * a + 1) * (2 * b + 1) + 0) =
            2 * (a + b + 2 * a * b + a + b + 1) + 1 := by ring
        omega
    omega
  exact hpow_add _ _ hpar

/-- Fundamental cochain complex identity `d ∘ d = 0` for the Maurer–Cartan algebra `C^•(L(G))`. -/
theorem mcDiff_comp_mcDiff (p : ℕ) :
    (mcDiff k G (p + 1)).comp (mcDiff k G p) = 0 := by
  classical
  refine Finsupp.lhom_ext' fun m ↦ LinearMap.ext fun c ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply, mcDiff_single,
    map_smul]
  let term (e₁ e₂ : G.Edge) : MCCochain k G (p + 2) :=
    if h : e₁ ≠ e₂ ∧ e₁ ∈ m.val.edges.support ∧ e₂ ∈ m.val.edges.support ∧
        Disjoint m.val.verts e₁.val ∧ Disjoint m.val.verts e₂.val ∧
        Disjoint e₁.val e₂.val then
      ((m.val.edges e₁ : k) * (m.val.edges e₂ : k) *
        (-1 : k) ^ (diffSignExp m.val e₁ +
          diffSignExp ⟨m.val.verts ∪ e₁.val, edgeDec m.val.edges e₁,
            fun e' he' ↦ le_trans (Nat.sub_le _ _) (m.val.even_le_one e' he')⟩ e₂)) •
        Finsupp.single ⟨⟨(m.val.verts ∪ e₁.val) ∪ e₂.val,
          edgeDec (edgeDec m.val.edges e₁) e₂,
          fun e' he' ↦ le_trans (Nat.sub_le _ _)
            (le_trans (Nat.sub_le _ _) (m.val.even_le_one e' he'))⟩, by
          let m₁ : MCMonomial G := ⟨m.val.verts ∪ e₁.val, edgeDec m.val.edges e₁,
            fun e' he' ↦ le_trans (Nat.sub_le _ _) (m.val.even_le_one e' he')⟩
          have hd2 : Disjoint m₁.verts e₂.val :=
            Finset.disjoint_union_left.mpr ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
          have hm2 : e₂ ∈ m₁.edges.support := by
            rw [Finsupp.mem_support_iff]
            have : m₁.edges e₂ = m.val.edges e₂ := by
              change edgeDec m.val.edges e₁ e₂ = m.val.edges e₂
              rw [edgeDec_apply, Finsupp.single_eq_of_ne h.1.symm, Nat.sub_zero]
            rw [this]; exact Finsupp.mem_support_iff.mp h.2.2.1
          have hstep2 := deg_diff_step m₁ e₂ hm2 hd2
          have hstep1 := deg_diff_step m.val e₁ h.2.1 h.2.2.2.1
          dsimp only [m₁] at hstep2; rw [hstep2, hstep1, m.property]⟩ 1
    else 0
  have hexpand : mcDiff k G (p + 1) (mcDiffBasis k G m) =
      ∑ e₁ ∈ m.val.edges.support, ∑ e₂ ∈ m.val.edges.support, term e₁ e₂ := by
    unfold mcDiffBasis
    rw [map_sum, ← Finset.sum_attach m.val.edges.support
      (fun e₁ ↦ ∑ e₂ ∈ m.val.edges.support, term e₁ e₂)]
    refine Finset.sum_congr rfl fun ⟨e₁, he₁⟩ _ ↦ ?_
    dsimp only
    by_cases hd₁ : Disjoint m.val.verts e₁.val
    · rw [dite_eq_left hd₁, map_smul, mcDiff_single, one_smul]
      unfold mcDiffBasis
      rw [Finset.smul_sum]
      let m₁ : MCMonomial G := ⟨m.val.verts ∪ e₁.val, edgeDec m.val.edges e₁,
        fun e' he' ↦ le_trans (Nat.sub_le _ _) (m.val.even_le_one e' he')⟩
      have hsub : m₁.edges.support ⊆ m.val.edges.support := fun e₂ he₂ ↦ by
        rw [Finsupp.mem_support_iff] at he₂ ⊢
        intro h0; apply he₂
        change edgeDec m.val.edges e₁ e₂ = 0
        rw [edgeDec_apply, h0, Nat.zero_sub]
      rw [← Finset.sum_attach m.val.edges.support (fun e₂ ↦ term e₁ e₂)]
      rw [← Finset.sum_subset (Finset.image_subset_iff.mpr fun ⟨e₂, he₂⟩ _ ↦
          Finset.mem_attach _ ⟨e₂, hsub he₂⟩ :
          m₁.edges.support.attach.image (fun x ↦ ⟨x.val, hsub x.property⟩) ⊆
            m.val.edges.support.attach)]
      · rw [Finset.sum_image (fun a _ b _ h ↦ Subtype.ext (by
          have := congrArg (fun z : {x // x ∈ m.val.edges.support} ↦ z.val) h
          exact this))]
        refine Finset.sum_congr rfl fun ⟨e₂, he₂⟩ _ ↦ ?_
        have he₂m : e₂ ∈ m.val.edges.support := hsub he₂
        dsimp only [term]
        by_cases heq : e₁ = e₂
        · subst heq
          have hnd : ¬Disjoint (m.val.verts ∪ e₁.val) e₁.val := fun hd ↦ by
            obtain ⟨v, hv⟩ := G.nonempty_of_mem e₁.val e₁.property
            exact Finset.disjoint_left.mp hd (Finset.mem_union_right _ hv) hv
          rw [dite_eq_right hnd, dite_eq_right (fun h ↦ h.1 rfl), smul_zero]
        · have hmeq : edgeDec m.val.edges e₁ e₂ = m.val.edges e₂ := by
            rw [edgeDec_apply, Finsupp.single_eq_of_ne (Ne.symm heq), Nat.sub_zero]
          by_cases hd2 : Disjoint m₁.verts e₂.val
          · obtain ⟨hdv2, hd12⟩ := Finset.disjoint_union_left.mp hd2
            rw [dite_eq_left hd2, dite_eq_left ⟨heq, he₁, he₂m, hd₁, hdv2, hd12⟩, smul_smul]
            congr 1
            have hcoef_eq : (m.val.edges e₁ : k) * (-1 : k) ^ diffSignExp m.val e₁ *
                ((edgeDec m.val.edges e₁ e₂ : k) *
                  (-1 : k) ^ diffSignExp ⟨m.val.verts ∪ e₁.val, edgeDec m.val.edges e₁,
                    fun e' he' ↦ le_trans (Nat.sub_le _ _) (m.val.even_le_one e' he')⟩ e₂) =
                (m.val.edges e₁ : k) * (m.val.edges e₂ : k) *
                  (-1 : k) ^ (diffSignExp m.val e₁ +
                    diffSignExp ⟨m.val.verts ∪ e₁.val, edgeDec m.val.edges e₁,
                      fun e' he' ↦ le_trans (Nat.sub_le _ _) (m.val.even_le_one e' he')⟩ e₂) := by
              rw [hmeq, pow_add]; ring
            exact hcoef_eq
          · rw [dite_eq_right hd2, smul_zero, dite_eq_right fun h ↦
              hd2 (Finset.disjoint_union_left.mpr ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩)]
      · intro ⟨e₂, he₂⟩ _ hnot
        have hEq : e₁ = e₂ := by
          by_contra hne
          apply hnot
          refine Finset.mem_image.mpr ⟨⟨e₂, ?_⟩, Finset.mem_attach _ _, rfl⟩
          rw [Finsupp.mem_support_iff]
          change edgeDec m.val.edges e₁ e₂ ≠ 0
          rw [edgeDec_apply, Finsupp.single_eq_of_ne (Ne.symm hne), Nat.sub_zero]
          exact Finsupp.mem_support_iff.mp he₂
        simp [term, hEq]
    · rw [dite_eq_right hd₁, map_zero]
      exact (Finset.sum_eq_zero fun e₂ _ ↦ by simp [term, hd₁]).symm
  let S := m.val.edges.support
  have hpart : ∀ e₁ e₂ : G.Edge, term e₁ e₂ =
      (if edgeLt e₁.val e₂.val then term e₁ e₂ else 0) +
      (if edgeLt e₂.val e₁.val then term e₁ e₂ else 0) := fun e₁ e₂ ↦ by
    by_cases heq : e₁ = e₂
    · subst heq; simp [term, edgeLt]
    · rcases edgeLt_trichotomy (fun h ↦ heq (Subtype.ext h)) with hlt | hgt
      · simp [hlt, edgeLt_asymm hlt]
      · simp [hgt, edgeLt_asymm hgt]
  have hc_zero : mcDiff k G (p + 1) (mcDiffBasis k G m) = 0 := by
    rw [hexpand]
    calc ∑ e₁ ∈ S, ∑ e₂ ∈ S, term e₁ e₂
      = ∑ e₁ ∈ S, ∑ e₂ ∈ S,
          ((if edgeLt e₁.val e₂.val then term e₁ e₂ else 0) +
           (if edgeLt e₂.val e₁.val then term e₁ e₂ else 0)) :=
        Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ hpart e₁ e₂
    _ = (∑ e₁ ∈ S, ∑ e₂ ∈ S, if edgeLt e₁.val e₂.val then term e₁ e₂ else 0) +
        (∑ e₁ ∈ S, ∑ e₂ ∈ S, if edgeLt e₂.val e₁.val then term e₁ e₂ else 0) := by
        simp_rw [Finset.sum_add_distrib]
    _ = (∑ e₁ ∈ S, ∑ e₂ ∈ S, if edgeLt e₁.val e₂.val then term e₁ e₂ else 0) +
        (∑ e₁ ∈ S, ∑ e₂ ∈ S, if edgeLt e₁.val e₂.val then term e₂ e₁ else 0) := by
        congr 1; exact Finset.sum_comm
    _ = ∑ e₁ ∈ S, ∑ e₂ ∈ S,
          ((if edgeLt e₁.val e₂.val then term e₁ e₂ else 0) +
           (if edgeLt e₁.val e₂.val then term e₂ e₁ else 0)) := by
        simp_rw [← Finset.sum_add_distrib]
    _ = 0 := by
        refine Finset.sum_eq_zero fun e₁ _ ↦ Finset.sum_eq_zero fun e₂ _ ↦ ?_
        by_cases hlt : edgeLt e₁.val e₂.val
        · simp only [hlt, ↓reduceIte]; dsimp only [term]
          by_cases h : e₁ ≠ e₂ ∧ e₁ ∈ m.val.edges.support ∧ e₂ ∈ m.val.edges.support ∧
              Disjoint m.val.verts e₁.val ∧ Disjoint m.val.verts e₂.val ∧
              Disjoint e₁.val e₂.val
          · have h' : e₂ ≠ e₁ ∧ e₂ ∈ m.val.edges.support ∧ e₁ ∈ m.val.edges.support ∧
                Disjoint m.val.verts e₂.val ∧ Disjoint m.val.verts e₁.val ∧
                Disjoint e₂.val e₁.val :=
              ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.2.symm⟩
            rw [dite_eq_left h, dite_eq_left h']
            have hidx_eq : ((m.val.verts ∪ e₁.val) ∪ e₂.val) = ((m.val.verts ∪ e₂.val) ∪ e₁.val) ∧
                edgeDec (edgeDec m.val.edges e₁) e₂ =
                edgeDec (edgeDec m.val.edges e₂) e₁ := by
              constructor
              · ext v; simp [or_comm]
              · ext e; dsimp only [edgeDec]; simp only [Finsupp.tsub_apply, tsub_tsub]
                congr 1; exact add_comm _ _
            have hsing_eq : ∀ (hp₁ hp₂),
                (Finsupp.single (⟨⟨(m.val.verts ∪ e₂.val) ∪ e₁.val,
                  edgeDec (edgeDec m.val.edges e₂) e₁, fun e' he' ↦
                    le_trans (Nat.sub_le _ _)
                      (le_trans (Nat.sub_le _ _) (m.val.even_le_one e' he'))⟩, hp₁⟩ :
                    MCCochainIdx G (p + 2)) (1 : k)) =
                Finsupp.single (⟨⟨(m.val.verts ∪ e₁.val) ∪ e₂.val,
                  edgeDec (edgeDec m.val.edges e₁) e₂, fun e' he' ↦
                    le_trans (Nat.sub_le _ _)
                      (le_trans (Nat.sub_le _ _) (m.val.even_le_one e' he'))⟩, hp₂⟩ :
                    MCCochainIdx G (p + 2)) 1 := fun _ _ ↦ by
              congr 1; apply Subtype.ext; apply MCMonomial.ext
              · exact hidx_eq.1.symm
              · exact hidx_eq.2.symm
            have hp_deg : ∀ (a b : G.Edge), a ≠ b → a ∈ m.val.edges.support →
                b ∈ m.val.edges.support → Disjoint m.val.verts a.val →
                Disjoint m.val.verts b.val → Disjoint a.val b.val →
                (⟨(m.val.verts ∪ a.val) ∪ b.val, edgeDec (edgeDec m.val.edges a) b,
                  fun e' he' ↦ le_trans (Nat.sub_le _ _)
                    (le_trans (Nat.sub_le _ _) (m.val.even_le_one e' he'))⟩ :
                  MCMonomial G).deg = p + 2 := fun a b hab ha hb hda hdb hdab ↦ by
              let ma : MCMonomial G := ⟨m.val.verts ∪ a.val, edgeDec m.val.edges a,
                fun e' he' ↦ le_trans (Nat.sub_le _ _) (m.val.even_le_one e' he')⟩
              have hm2 : b ∈ ma.edges.support := by
                rw [Finsupp.mem_support_iff]
                change edgeDec m.val.edges a b ≠ 0
                rw [edgeDec_apply, Finsupp.single_eq_of_ne hab.symm, Nat.sub_zero]
                exact Finsupp.mem_support_iff.mp hb
              have hstep2 := deg_diff_step ma b hm2
                (Finset.disjoint_union_left.mpr ⟨hdb, hdab⟩)
              have hstep1 := deg_diff_step m.val a ha hda
              dsimp only [ma] at hstep2; rw [hstep2, hstep1, m.property]
            rw [hsing_eq (hp_deg e₂ e₁ h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2.1 h'.2.2.2.2.2)
              (hp_deg e₁ e₂ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2), ← add_smul]
            let m₁' : MCMonomial G := ⟨m.val.verts ∪ e₁.val, edgeDec m.val.edges e₁,
              fun e' he' ↦ le_trans (Nat.sub_le _ _) (m.val.even_le_one e' he')⟩
            let m₂' : MCMonomial G := ⟨m.val.verts ∪ e₂.val, edgeDec m.val.edges e₂,
              fun e' he' ↦ le_trans (Nat.sub_le _ _) (m.val.even_le_one e' he')⟩
            have hcoef : (m.val.edges e₁ : k) * (m.val.edges e₂ : k) *
                (-1 : k) ^ (diffSignExp m.val e₁ + diffSignExp m₁' e₂) +
                (m.val.edges e₂ : k) * (m.val.edges e₁ : k) *
                (-1 : k) ^ (diffSignExp m.val e₂ + diffSignExp m₂' e₁) =
                (m.val.edges e₁ : k) * (m.val.edges e₂ : k) *
                ((-1 : k) ^ (diffSignExp m.val e₁ + diffSignExp m₁' e₂) +
                  (-1 : k) ^ (diffSignExp m.val e₂ + diffSignExp m₂' e₁)) := by ring
            rw [hcoef, diff_pair_sign_cancel k G m.val e₁ e₂ h.1 h.2.1 h.2.2.1 h.2.2.2.1
              h.2.2.2.2.1 h.2.2.2.2.2, mul_zero, zero_smul]
          · have h' : ¬(e₂ ≠ e₁ ∧ e₂ ∈ m.val.edges.support ∧ e₁ ∈ m.val.edges.support ∧
                Disjoint m.val.verts e₂.val ∧ Disjoint m.val.verts e₁.val ∧
                Disjoint e₂.val e₁.val) := fun hc ↦
              h ⟨hc.1.symm, hc.2.2.1, hc.2.1, hc.2.2.2.2.1, hc.2.2.2.1, hc.2.2.2.2.2.symm⟩
            rw [dite_eq_right h, dite_eq_right h', add_zero]
        · simp [hlt]
  rw [hc_zero, smul_zero]

/-- Cocycles `Z^p(L(G)) = ker d_p`. -/
noncomputable def mcCocycles (p : ℕ) : Submodule k (MCCochain k G p) :=
  LinearMap.ker (mcDiff k G p)

/-- Coboundaries `B^p(L(G))`: `⊥` for `p = 0` and `range d_{p-1}` for `p = q + 1`. -/
noncomputable def mcCoboundaries : (p : ℕ) → Submodule k (MCCochain k G p)
  | 0 => ⊥
  | q + 1 => LinearMap.range (mcDiff k G q)

/-- Every coboundary is a cocycle. -/
lemma mcCoboundaries_le_mcCocycles (p : ℕ) :
    mcCoboundaries k G p ≤ mcCocycles k G p := by
  cases p with
  | zero => exact bot_le
  | succ q =>
    rintro _ ⟨x, rfl⟩
    change (mcDiff k G (q + 1)).comp (mcDiff k G q) x = 0
    rw [mcDiff_comp_mcDiff]; rfl

/-- The `p`-th Maurer–Cartan cohomology `H^p(L(G))` of a hypergraph `G`. -/
abbrev HyperCohomology (p : ℕ) : Type u :=
  mcCocycles k G p ⧸ (mcCoboundaries k G p).comap (mcCocycles k G p).subtype

/-- The `p`-th `L_∞`-Betti number `b_p(G) = dim_k H^p(L(G))` (Aldi–Bevins 2024, Def. 26). -/
noncomputable def hyperBetti (p : ℕ) : ℕ :=
  Module.finrank k (HyperCohomology k G p)

end Differential

section Remark18

/-- When `G` has no `1`-edges, `MCCochainIdx G p` is finite (Aldi–Bevins 2024, Remark 18). -/
lemma finite_mcCochainIdx_of_no_singleton {V : Type u} [Finite V] (G : SimpleHypergraph V)
    (hno1 : ∀ e ∈ G.edges, 2 ≤ e.card) (p : ℕ) : Finite (MCCochainIdx G p) := by
  let _ := Fintype.ofFinite V
  let emb : MCCochainIdx G p → Finset V × (G.Edge → Fin (p + 1)) := fun m ↦
    (m.val.verts, fun e ↦ ⟨m.val.edges e, by
      have hpos : 1 ≤ e.val.card - 1 := by
        have := hno1 e.val e.property; omega
      have hsum : m.val.edges e * (e.val.card - 1) ≤
          m.val.edges.sum fun e' c ↦ c * (e'.val.card - 1) := by
        by_cases hm : e ∈ m.val.edges.support
        · exact Finset.single_le_sum (f := fun e' ↦ m.val.edges e' * (e'.val.card - 1))
            (fun _ _ ↦ Nat.zero_le _) hm
        · rw [Finsupp.notMem_support_iff.mp hm, zero_mul]; exact Nat.zero_le _
      have hdeg := m.property; dsimp only [MCMonomial.deg] at hdeg
      nlinarith⟩)
  have hinj : Function.Injective emb := fun m₁ m₂ h ↦ by
    apply Subtype.ext; apply MCMonomial.ext
    · exact congrArg Prod.fst h
    · ext e; exact congrArg Fin.val (congrFun (congrArg Prod.snd h) e)
  exact Finite.of_injective emb hinj

/-- When `G` has no `1`-edges, `MCCochain k G p` is finite-dimensional over every field `k`. -/
lemma moduleFinite_mcCochain_of_no_singleton (k : Type u) [Field k] {V : Type u} [Finite V]
    (G : SimpleHypergraph V) (hno1 : ∀ e ∈ G.edges, 2 ≤ e.card) (p : ℕ) :
    Module.Finite k (MCCochain k G p) := by
  have _ : Finite (MCCochainIdx G p) := finite_mcCochainIdx_of_no_singleton G hno1 p
  let _ : Fintype (MCCochainIdx G p) := Fintype.ofFinite _
  exact Module.Finite.equiv (Finsupp.linearEquivFunOnFinite k k (MCCochainIdx G p)).symm

/-- When `G` has no `1`-edges, `H^p(L(G))` is finite-dimensional over every field `k`. -/
lemma moduleFinite_hyperCohomology_of_no_singleton (k : Type u) [Field k] {V : Type u} [Finite V]
    [LinearOrder V] (G : SimpleHypergraph V) (hno1 : ∀ e ∈ G.edges, 2 ≤ e.card) (p : ℕ) :
    Module.Finite k (HyperCohomology k G p) := by
  have _ := moduleFinite_mcCochain_of_no_singleton k G hno1 p
  infer_instance

end Remark18

end Hypergraph
