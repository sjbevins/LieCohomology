/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.Hypergraph.Basic
public import LieCohomology.DaniMainkar.Literature.Symplectic
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Systems of distinct representatives and symplectic `L_∞`-algebras

Formalizes Section 3 of Aldi–Bevins (2024), *2-step nilpotent `L_∞`-algebras and Hypergraphs*
(`arXiv:2212.13608`, *JPAA* **228**(6), 2024, 107593), over **every** field `k` (including
characteristic `2`):

* `Hypergraph.HasHyperSDR`: existence of an injection `f : G.Edge → V` with `f e ∈ e`.
* `Hypergraph.IsHyperSymplecticForm` and `Hypergraph.HasHyperSymplecticForm`.
* `Hypergraph.edgeSubmodule_isotropic_of_symplectic` and
  `Hypergraph.two_mul_card_edges_le_finrank` (Lemma 10).
* `Hypergraph.hasHyperSymplecticForm_iff` (Theorem 13):
  `L(G)` is symplectic iff `Even (|V| + |E|)` and `HasHyperSDR G`.
* `Hypergraph.hasHyperSymplecticForm_ofSimpleGraph_iff`: bridge to `DaniMainkar.HasSymplecticForm`.
* `Hypergraph.example9Hypergraph`: connected hypergraph with `|V| = |E| = 6` lacking an SDR
  (Example 9).
-/

@[expose] public section

universe u

namespace Hypergraph

open DaniMainkarHypergraph

/-- A system of distinct representatives (SDR) for a hypergraph `G`: an injection choosing one
incident vertex from each hyperedge (Aldi–Bevins 2024, §3). -/
def HasHyperSDR {V : Type u} (G : SimpleHypergraph V) : Prop :=
  ∃ f : G.Edge → V, Function.Injective f ∧ ∀ e : G.Edge, f e ∈ e.val

/-- Predicate stating that a bilinear form `ω` on `DaniMainkarHypergraph k G` is a (graded)
symplectic form: alternating on vertices, graded-symmetric on `L(G)[1]`, non-degenerate, and
closed under all `L_∞`-brackets `l_m` (`m ≥ 1`). -/
structure IsHyperSymplecticForm (k : Type u) [Field k] {V : Type u} [LinearOrder V]
    (G : SimpleHypergraph V)
    (ω : DaniMainkarHypergraph k G →ₗ[k] DaniMainkarHypergraph k G →ₗ[k] k) : Prop where
  /-- Alternating on the degree-`0` vertex subspace. -/
  alt_vert : ∀ v : V → k, ω ⟨v, 0⟩ ⟨v, 0⟩ = 0
  /-- Graded symmetry between a vertex and a hyperedge. -/
  symm_vert_edge : ∀ (e : G.Edge) (v : V),
    ω (vertGen k G v) (edgeGen k G e) =
      (-1 : k) ^ (e.val.card - 1) * ω (edgeGen k G e) (vertGen k G v)
  /-- Graded symmetry between two hyperedges. -/
  symm_edge_edge : ∀ e₁ e₂ : G.Edge,
    ω (edgeGen k G e₁) (edgeGen k G e₂) =
      (-1 : k) ^ ((e₁.val.card - 1) * (e₂.val.card - 1)) * ω (edgeGen k G e₂) (edgeGen k G e₁)
  /-- Non-degeneracy on the underlying vector space `L(G)`. -/
  nondegenerate : ∀ x : DaniMainkarHypergraph k G, (∀ y, ω x y = 0) → x = 0
  /-- Closedness under the Maurer–Cartan differential `d = ∑_{m ≥ 1} d_m`. -/
  closed : ∀ (m : ℕ), 1 ≤ m → ∀ x : Fin (m + 1) → DaniMainkarHypergraph k G,
    ∑ r : Fin (m + 1), (-1 : k) ^ (r : ℕ) * ω (bracket k G m (x ∘ r.succAbove)) (x r) = 0

/-- Existence of a graded symplectic form on `DaniMainkarHypergraph k G`. -/
def HasHyperSymplecticForm (k : Type u) [Field k] {V : Type u} [LinearOrder V]
    (G : SimpleHypergraph V) : Prop :=
  ∃ ω, IsHyperSymplecticForm k G ω

/-- Every finite-dimensional vector space over any field carrying a non-degenerate alternating
bilinear form has even dimension (valid in characteristic `2` as well). -/
private lemma even_finrank_of_nondeg_alt {k : Type u} [Field k]
    {E : Type u} [AddCommGroup E] [Module k E] [Module.Finite k E]
    (η : E →ₗ[k] E →ₗ[k] k)
    (halt : ∀ x : E, η x x = 0)
    (hnd : ∀ x : E, (∀ y : E, η x y = 0) → x = 0) :
    Even (Module.finrank k E) := by
  have haux : ∀ n : ℕ, ∀ (F : Type u) [AddCommGroup F] [Module k F] [Module.Finite k F],
      Module.finrank k F = n → ∀ (β : F →ₗ[k] F →ₗ[k] k),
      (∀ x : F, β x x = 0) → (∀ x : F, (∀ y : F, β x y = 0) → x = 0) → Even n := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro F _ _ _ hn β hβalt hβnd
      by_cases h0 : n = 0
      · exact h0 ▸ ⟨0, rfl⟩
      · have _ : Nontrivial F := Module.nontrivial_of_finrank_pos (by rw [hn]; omega)
        obtain ⟨x, hx⟩ := exists_ne (0 : F)
        obtain ⟨y₀, hy₀⟩ : ∃ y : F, β x y ≠ 0 := by
          by_contra h; push Not at h; exact hx (hβnd x h)
        let y : F := (β x y₀)⁻¹ • y₀
        have hsw : ∀ a b : F, β a b = -β b a := fun a b ↦ by
          have h := hβalt (a + b)
          simp only [map_add, LinearMap.add_apply, hβalt, zero_add, add_zero] at h
          exact eq_neg_of_add_eq_zero_right h
        have hxy : β x y = 1 := by simp [y, inv_mul_cancel₀ hy₀]
        have hyx : β y x = -1 := by rw [hsw, hxy]
        let W : Submodule k F :=
          { carrier := { z : F | β x z = 0 ∧ β y z = 0 }
            add_mem' := fun ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
            zero_mem' := ⟨by simp, by simp⟩
            smul_mem' := fun r a ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩ }
        let P : Submodule k F := Submodule.span k {x, y}
        have hcompl : IsCompl P W := by
          refine ⟨?_, ?_⟩
          · rw [disjoint_iff]; ext z; simp only [Submodule.mem_inf, Submodule.mem_bot]
            constructor
            · rintro ⟨hzP, hzW⟩
              obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hzP
              have h1 : b = 0 := by simpa [hβalt, hxy] using hzW.1
              have h2 : a = 0 := by simpa [hβalt, hyx] using hzW.2
              simp [h1, h2]
            · rintro rfl; exact ⟨P.zero_mem, W.zero_mem⟩
          · rw [codisjoint_iff, eq_top_iff]; intro z _
            let p : F := (β z y) • x + (β x z) • y
            have hpP : p ∈ P := Submodule.mem_span_pair.mpr ⟨β z y, β x z, rfl⟩
            have hzW : z - p ∈ W := ⟨by
              simp only [p, map_sub, map_add, map_smul, smul_eq_mul, hβalt, hxy]; ring, by
              simp only [p, map_sub, map_add, map_smul, smul_eq_mul, hβalt, hyx]
              rw [hsw z y]; ring⟩
            rw [show z = p + (z - p) by abel]; exact Submodule.add_mem_sup hpP hzW
        have hPdim : Module.finrank k P = 2 := by
          have hli : LinearIndependent k ![x, y] := by
            rw [Fintype.linearIndependent_iff]; intro c hc
            have hsum : c 0 • x + c 1 • y = 0 := by simpa [Fin.sum_univ_two] using hc
            have h1 : β x (c 0 • x + c 1 • y) = 0 := by rw [hsum, map_zero]
            have h2 : β y (c 0 • x + c 1 • y) = 0 := by rw [hsum, map_zero]
            intro i; fin_cases i
            · simpa [hβalt, hyx] using h2
            · simpa [hβalt, hxy] using h1
          have hsp : P = Submodule.span k (Set.range ![x, y]) := by
            dsimp only [P]; congr 1; ext z
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
            exact ⟨by rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩],
              by rintro ⟨i, rfl⟩; fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]⟩
          rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]
        have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq P W
        rw [hcompl.sup_eq_top, finrank_top, hcompl.inf_eq_bot, finrank_bot, add_zero, hPdim,
          hn] at hdim_sum
        let βW : W →ₗ[k] W →ₗ[k] k :=
          { toFun := fun w ↦ (β w.val).comp W.subtype
            map_add' := fun a b ↦ LinearMap.ext fun c ↦ by simp
            map_smul' := fun r a ↦ LinearMap.ext fun c ↦ by simp }
        have hndW : ∀ w : W, (∀ w' : W, βW w w' = 0) → w = 0 := by
          intro w hw; apply Subtype.ext; apply hβnd w.val; intro z
          obtain ⟨p, hp, w', hw', rfl⟩ :=
            Submodule.mem_sup.mp (hcompl.sup_eq_top.symm ▸ Submodule.mem_top (x := z))
          obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hp
          have hww' : β w.val w' = 0 := hw ⟨w', hw'⟩
          simp only [map_add, map_smul, smul_eq_mul, hww', add_zero]
          rw [hsw w.val x, hsw w.val y, w.property.1, w.property.2]; ring
        obtain ⟨m, hm⟩ := ih (Module.finrank k W) (by omega) W rfl βW
          (fun w ↦ hβalt w.val) hndW
        exact ⟨m + 1, by omega⟩
  exact haux (Module.finrank k E) E rfl η halt hnd

/-- In any symplectic 2-step nilpotent `L_∞`-algebra `L(G)`, the commutator `edgeSubmodule k G`
is isotropic for `ω` (Aldi–Bevins 2024, Lemma 10). -/
theorem edgeSubmodule_isotropic_of_symplectic {k : Type u} [Field k] {V : Type u} [Finite V]
    [LinearOrder V] {G : SimpleHypergraph V}
    {ω : DaniMainkarHypergraph k G →ₗ[k] DaniMainkarHypergraph k G →ₗ[k] k}
    (hω : IsHyperSymplecticForm k G ω)
    {x y : DaniMainkarHypergraph k G}
    (hx : x ∈ edgeSubmodule k G) (hy : y ∈ edgeSubmodule k G) :
    ω x y = 0 := by
  let _ := Fintype.ofFinite V
  classical
  have hgen : ∀ e₁ e₂ : G.Edge, ω (edgeGen k G e₁) (edgeGen k G e₂) = 0 := fun e₁ e₂ ↦ by
    let m : ℕ := e₁.val.card
    have hm1 : 1 ≤ m := Finset.card_pos.mpr (G.nonempty_of_mem e₁.val e₁.property)
    let tup : Fin (m + 1) → DaniMainkarHypergraph k G :=
      Fin.snoc (fun i : Fin m ↦ vertGen k G (e₁.val.orderEmbOfFin rfl i)) (edgeGen k G e₂)
    have hcl := hω.closed m hm1 tup
    rw [Fin.sum_univ_castSucc] at hcl
    have hinit : ∑ r : Fin m,
        (-1 : k) ^ (r.castSucc : ℕ) * ω (bracket k G m (tup ∘ r.castSucc.succAbove))
          (tup r.castSucc) = 0 := Finset.sum_eq_zero fun r _ ↦ by
      have hbr0 : bracket k G m (tup ∘ r.castSucc.succAbove) = 0 := by
        ext e
        · rfl
        · by_cases he : e.val.card = m
          · rw [bracket_edge_of_card_eq m _ e he]
            refine Matrix.det_eq_zero_of_row_eq_zero ⟨m - 1, by omega⟩ fun q ↦ ?_
            have hr_ne : r.castSucc.succAbove ⟨m - 1, by omega⟩ = Fin.last m := by
              have hlt : (⟨m - 1, by omega⟩ : Fin m).castSucc.val = m - 1 := rfl
              have hlast : r.castSucc.val < m := r.isLt
              rw [Fin.succAbove]
              split_ifs with h
              · exfalso
                have : (⟨m - 1, by omega⟩ : Fin m).castSucc.val < r.castSucc.val := h
                omega
              · exact Fin.ext (by simp; omega)
            simp [Function.comp_apply, hr_ne, tup]
          · exact bracket_edge_of_card_ne m _ e he
      rw [hbr0, map_zero, LinearMap.zero_apply, mul_zero]
    rw [hinit, zero_add] at hcl
    have hcomp : tup ∘ (Fin.last m).succAbove =
        fun i : Fin m ↦ vertGen k G (e₁.val.orderEmbOfFin rfl i) := by
      funext i; simp [tup, Fin.succAbove_last, Fin.snoc_castSucc]
    rw [hcomp, bracket_vertGen_orderEmb e₁ rfl, show tup (Fin.last m) = edgeGen k G e₂ by
      simp [tup]] at hcl
    exact (mul_eq_zero.mp hcl).resolve_left (pow_ne_zero _ (by norm_num))
  have hx_eq : x = ∑ e₁ : G.Edge, x.edge e₁ • edgeGen k G e₁ := by
    ext i
    · rw [sum_vert, Finset.sum_apply]; simp [show x.vert = 0 from hx]
    · rw [sum_edge, Finset.sum_apply]; simp [edgeGen_edge]
  have hy_eq : y = ∑ e₂ : G.Edge, y.edge e₂ • edgeGen k G e₂ := by
    ext i
    · rw [sum_vert, Finset.sum_apply]; simp [show y.vert = 0 from hy]
    · rw [sum_edge, Finset.sum_apply]; simp [edgeGen_edge]
  conv_lhs => rw [hx_eq, hy_eq, map_sum]
  refine Finset.sum_eq_zero fun e₁ _ ↦ ?_
  rw [map_smul, map_sum, LinearMap.sum_apply]
  rw [show ∑ d : G.Edge, (ω (x.edge d • edgeGen k G d)) (edgeGen k G e₁) = 0 from
    Finset.sum_eq_zero fun d _ ↦ by rw [map_smul, LinearMap.smul_apply, hgen, smul_zero],
    smul_zero]

/-- Inclusion `v ↦ ⟨v, 0⟩` of the degree-`0` vertex subspace `V → k` into `L(G)`. -/
private def vertIncl (k : Type u) [Field k] {V : Type u} (G : SimpleHypergraph V) :
    (V → k) →ₗ[k] DaniMainkarHypergraph k G where
  toFun v := ⟨v, 0⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Every element of `L(G)` is the sum of its vertex and hyperedge components. -/
private lemma eq_sum_vertGen_add_sum_edgeGen {k : Type u} [Field k] {V : Type u} [Fintype V]
    {G : SimpleHypergraph V} (y : DaniMainkarHypergraph k G) :
    y = (∑ v : V, y.vert v • vertGen k G v) + (∑ e : G.Edge, y.edge e • edgeGen k G e) := by
  classical
  ext i
  · rw [add_vert, Pi.add_apply, sum_vert, sum_vert, Finset.sum_apply, Finset.sum_apply]
    simp [vertGen_vert]
  · rw [add_edge, Pi.add_apply, sum_edge, sum_edge, Finset.sum_apply, Finset.sum_apply]
    simp [edgeGen_edge]

/-- For a symplectic form `ω` on `L(G)`, the rows `e ↦ (v ↦ ω(x_e, x_v))` are linearly
independent, because `edgeSubmodule k G` is isotropic and `ω` is non-degenerate. -/
private lemma linearIndependent_edgeVertPairing {k : Type u} [Field k] {V : Type u} [Finite V]
    [LinearOrder V] {G : SimpleHypergraph V}
    {ω : DaniMainkarHypergraph k G →ₗ[k] DaniMainkarHypergraph k G →ₗ[k] k}
    (hω : IsHyperSymplecticForm k G ω) :
    LinearIndependent k fun (e : G.Edge) (v : V) ↦ ω (edgeGen k G e) (vertGen k G v) := by
  let _ := Fintype.ofFinite V
  classical
  let φ : G.Edge → (V → k) := fun e v ↦ ω (edgeGen k G e) (vertGen k G v)
  change LinearIndependent k φ
  rw [Fintype.linearIndependent_iff]; intro c hc
  let x : DaniMainkarHypergraph k G := ∑ e : G.Edge, c e • edgeGen k G e
  have hxE : x ∈ edgeSubmodule k G := by
    change x.vert = 0; ext v; rw [sum_vert, Finset.sum_apply]; simp
  have hx0 : x = 0 := hω.nondegenerate x fun y ↦ by
    have hxy_eq : ω x y = (∑ v : V, ω x (y.vert v • vertGen k G v)) +
        (∑ e' : G.Edge, ω x (y.edge e' • edgeGen k G e')) := by
      conv_lhs => rw [eq_sum_vertGen_add_sum_edgeGen y]
      rw [map_add]; congr 1 <;> rw [map_sum]
    rw [hxy_eq]
    have h1 : ∑ v : V, ω x (y.vert v • vertGen k G v) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by
        change ω x (y.vert v • vertGen k G v) = 0
        rw [map_smul, smul_eq_mul]
        have : ω x (vertGen k G v) = ∑ e : G.Edge, c e * φ e v := by
          dsimp only [x]; rw [map_sum, LinearMap.sum_apply]
          exact Finset.sum_congr rfl fun e _ ↦ by rw [map_smul, LinearMap.smul_apply]; rfl
        rw [this, show ∑ e : G.Edge, c e * φ e v = 0 by
          simpa [Finset.sum_apply] using congrFun hc v, mul_zero]
    have h2 : ∑ e' : G.Edge, ω x (y.edge e' • edgeGen k G e') = 0 :=
      Finset.sum_eq_zero fun e' _ ↦ by
        rw [map_smul, smul_eq_mul, edgeSubmodule_isotropic_of_symplectic hω hxE
          (by change (edgeGen k G e').vert = 0; rfl), mul_zero]
    rw [h1, h2, add_zero]
  intro e
  have := congrArg (fun z : DaniMainkarHypergraph k G ↦ z.edge e) hx0
  rw [sum_edge, Finset.sum_apply] at this
  simpa [edgeGen_edge] using this

/-- Dimension bound for symplectic 2-step nilpotent `L_∞`-algebras (Aldi–Bevins 2024, Lemma 10):
`2 * |E(G)| ≤ dim L(G)`. -/
theorem two_mul_card_edges_le_finrank {k : Type u} [Field k] {V : Type u} [Finite V]
    [LinearOrder V] {G : SimpleHypergraph V} (h : HasHyperSymplecticForm k G) :
    2 * G.edges.card ≤ Module.finrank k (DaniMainkarHypergraph k G) := by
  let _ := Fintype.ofFinite V
  obtain ⟨ω, hω⟩ := h
  have hle : G.edges.card ≤ Fintype.card V := by
    have := (linearIndependent_edgeVertPairing hω).fintype_card_le_finrank
    rwa [Fintype.card_coe, Module.finrank_pi k] at this
  rw [finrank_eq]; omega

/-- The pairing `v ↦ (e ↦ ω(x_e, ⟨v, 0⟩))` of the vertex subspace against the hyperedge
generators. -/
private noncomputable def edgePairing {k : Type u} [Field k] {V : Type u}
    {G : SimpleHypergraph V}
    (ω : DaniMainkarHypergraph k G →ₗ[k] DaniMainkarHypergraph k G →ₗ[k] k) :
    (V → k) →ₗ[k] (G.Edge → k) :=
  LinearMap.pi fun e ↦ (ω (edgeGen k G e)).comp (vertIncl k G)

/-- For a symplectic form `ω`, the pairing `edgePairing ω` is surjective. -/
private lemma edgePairing_surjective {k : Type u} [Field k] {V : Type u} [Finite V]
    [LinearOrder V] {G : SimpleHypergraph V}
    {ω : DaniMainkarHypergraph k G →ₗ[k] DaniMainkarHypergraph k G →ₗ[k] k}
    (hω : IsHyperSymplecticForm k G ω) : Function.Surjective (edgePairing ω) := by
  let _ := Fintype.ofFinite V
  classical
  let φ : G.Edge → (V → k) := fun e v ↦ ω (edgeGen k G e) (vertGen k G v)
  have hli : LinearIndependent k φ := linearIndependent_edgeVertPairing hω
  let Ψ := edgePairing (V := V) ω
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨f, hfnz, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  let c : G.Edge → k := fun e ↦ f (Pi.single e 1)
  have hcz : ∑ e : G.Edge, c e • φ e = 0 := by
    ext v; rw [Finset.sum_apply, Pi.zero_apply]
    have hvan : f (Ψ (Pi.single v 1)) = 0 := hle (LinearMap.mem_range_self Ψ _)
    have hψ_eq : Ψ (Pi.single v 1) = ∑ e : G.Edge, φ e v • Pi.single e (1 : k) := by
      ext e; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
        mul_one, mul_zero]
      rw [Finset.sum_ite_eq Finset.univ e (fun e' ↦ φ e' v), ite_eq_left (Finset.mem_univ e)]
      change ω (edgeGen k G e) ⟨Pi.single v 1, 0⟩ = ω (edgeGen k G e) (vertGen k G v)
      congr 1; ext i <;> [simp [Pi.single_apply]; rfl]
    rw [hψ_eq, map_sum] at hvan
    simpa [c, map_smul, smul_eq_mul, mul_comm] using hvan
  have hc0 : ∀ e, c e = 0 := Fintype.linearIndependent_iff.mp hli c hcz
  apply hfnz; refine LinearMap.ext fun u ↦ ?_
  have hu : u = ∑ e : G.Edge, u e • Pi.single e (1 : k) := by ext e'; simp [Pi.single_apply]
  conv_lhs => rw [hu]
  rw [map_sum]; simp [c, hc0]

/-- For a symplectic form `ω`, the restriction of `ω` to the vertex vectors in the kernel of
`edgePairing ω` is non-degenerate. -/
private lemma eq_zero_of_mem_ker_edgePairing {k : Type u} [Field k] {V : Type u} [Finite V]
    [LinearOrder V] {G : SimpleHypergraph V}
    {ω : DaniMainkarHypergraph k G →ₗ[k] DaniMainkarHypergraph k G →ₗ[k] k}
    (hω : IsHyperSymplecticForm k G ω) {w : V → k} (hw : w ∈ LinearMap.ker (edgePairing ω))
    (hvan : ∀ v ∈ LinearMap.ker (edgePairing ω), ω ⟨w, 0⟩ ⟨v, 0⟩ = 0) : w = 0 := by
  let _ := Fintype.ofFinite V
  classical
  let Ψ := edgePairing (V := V) ω
  let W : Submodule k (V → k) := LinearMap.ker Ψ
  let f₀ : Module.Dual k (V → k) := (ω ⟨w, 0⟩).comp (vertIncl k G)
  let φD : G.Edge → Module.Dual k (V → k) := fun e ↦ (ω (edgeGen k G e)).comp (vertIncl k G)
  have hmem_span : f₀ ∈ Submodule.span k (Set.range φD) := by
    have hker_eq : LinearMap.ker Ψ ≤ LinearMap.ker f₀ := fun v hv ↦ hvan v hv
    obtain ⟨g, hg⟩ : ∃ g : (G.Edge → k) →ₗ[k] k, f₀ = g.comp Ψ := by
      let qf : ((V → k) ⧸ W) →ₗ[k] k := W.liftQ f₀ hker_eq
      let eQ : ((V → k) ⧸ W) ≃ₗ[k] (G.Edge → k) :=
        (LinearMap.quotKerEquivRange Ψ).trans
          (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr (edgePairing_surjective hω)))
      refine ⟨qf.comp eQ.symm.toLinearMap, LinearMap.ext fun v ↦ ?_⟩
      change f₀ v = qf (eQ.symm (Ψ v))
      have : eQ (W.mkQ v) = Ψ v := rfl
      rw [← this, eQ.symm_apply_apply]; rfl
    have hf₀_eq : f₀ = ∑ e : G.Edge, g (Pi.single e 1) • φD e :=
      LinearMap.ext fun v ↦ by
        rw [hg, LinearMap.comp_apply, LinearMap.sum_apply]
        have hψv : Ψ v = ∑ e : G.Edge, Ψ v e • Pi.single e (1 : k) := by
          ext e'; simp [Pi.single_apply]
        conv_lhs => rw [hψv]
        rw [map_sum]
        exact Finset.sum_congr rfl fun e _ ↦ by
          rw [map_smul, smul_eq_mul, mul_comm]; rfl
    rw [hf₀_eq]
    exact Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem_span
  let z : DaniMainkarHypergraph k G := ⟨w, 0⟩ - ∑ e : G.Edge, c e • edgeGen k G e
  have hz0 : z = 0 := hω.nondegenerate z fun y ↦ by
    conv_lhs => rw [eq_sum_vertGen_add_sum_edgeGen y, map_add, map_sum, map_sum]
    have h1 : ∑ v : V, ω z (y.vert v • vertGen k G v) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by
        rw [map_smul, smul_eq_mul]
        have hv : ω z (vertGen k G v) = 0 := by
          dsimp only [z]; rw [map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply]
          have hsum_eq : ∑ e : G.Edge, ω (c e • edgeGen k G e) (vertGen k G v) =
              f₀ (Pi.single v 1) := by
            rw [← hc, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), LinearMap.sum_apply]
            exact Finset.sum_congr rfl fun e _ ↦ by
              rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
              change c e * ω (edgeGen k G e) (vertGen k G v) =
                c e * ω (edgeGen k G e) ⟨Pi.single v 1, 0⟩
              congr 2; ext i <;> [simp [Pi.single_apply]; rfl]
          rw [hsum_eq]
          change ω ⟨w, 0⟩ (vertGen k G v) - ω ⟨w, 0⟩ ⟨Pi.single v 1, 0⟩ = 0
          rw [show (⟨Pi.single v 1, 0⟩ : DaniMainkarHypergraph k G) = vertGen k G v by
            ext i <;> [simp [Pi.single_apply]; rfl], sub_self]
        rw [hv, mul_zero]
    have h2 : ∑ e' : G.Edge, ω z (y.edge e' • edgeGen k G e') = 0 :=
      Finset.sum_eq_zero fun e' _ ↦ by
        rw [map_smul, smul_eq_mul]
        have he' : ω z (edgeGen k G e') = 0 := by
          dsimp only [z]; rw [map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply]
          have hsum0 : ∑ e : G.Edge, ω (c e • edgeGen k G e) (edgeGen k G e') = 0 :=
            Finset.sum_eq_zero fun e _ ↦ by
              rw [map_smul, LinearMap.smul_apply,
                edgeSubmodule_isotropic_of_symplectic hω
                  (by change (edgeGen k G e).vert = 0; rfl)
                  (by change (edgeGen k G e').vert = 0; rfl), smul_zero]
          have hw0 : ω ⟨w, 0⟩ (edgeGen k G e') = 0 := by
            have hw_eq : (⟨w, 0⟩ : DaniMainkarHypergraph k G) =
                ∑ v : V, w v • vertGen k G v := by
              ext i
              · rw [sum_vert, Finset.sum_apply]; simp [vertGen_vert]
              · rw [sum_edge, Finset.sum_apply]; simp
            rw [hw_eq, map_sum, LinearMap.sum_apply]
            have hflip : ∑ v : V, ω (w v • vertGen k G v) (edgeGen k G e') =
                (-1 : k) ^ (e'.val.card - 1) * ω (edgeGen k G e') ⟨w, 0⟩ := by
              rw [hw_eq, map_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul,
                hω.symm_vert_edge e' v]; ring
            rw [hflip, show ω (edgeGen k G e') ⟨w, 0⟩ = Ψ w e' from rfl,
              show Ψ w = 0 from hw, Pi.zero_apply, mul_zero]
          rw [hw0, hsum0, sub_self]
        rw [he', mul_zero]
    rw [h1, h2, add_zero]
  ext v
  have := congrArg (fun u : DaniMainkarHypergraph k G ↦ u.vert v) hz0
  dsimp only [z] at this; rw [sub_vert, Pi.sub_apply, sum_vert, Finset.sum_apply] at this
  simpa using this

/-- Parity half of the forward direction of Theorem 13 (Aldi–Bevins 2024): a symplectic `L(G)`
has `Even (|V| + |E|)`, via the non-degenerate alternating form on `ker (edgePairing ω)`. -/
private lemma even_card_add_card_edges_of_symplectic {k : Type u} [Field k] {V : Type u}
    [Fintype V] [LinearOrder V] {G : SimpleHypergraph V}
    {ω : DaniMainkarHypergraph k G →ₗ[k] DaniMainkarHypergraph k G →ₗ[k] k}
    (hω : IsHyperSymplecticForm k G ω) : Even (Fintype.card V + G.edges.card) := by
  classical
  have hEV : G.edges.card ≤ Fintype.card V := by
    have := (linearIndependent_edgeVertPairing hω).fintype_card_le_finrank
    rwa [Fintype.card_coe, Module.finrank_pi k] at this
  let W : Submodule k (V → k) := LinearMap.ker (edgePairing ω)
  have hWdim : Module.finrank k W = Fintype.card V - G.edges.card := by
    have h := LinearMap.finrank_range_add_finrank_ker (edgePairing (V := V) ω)
    rw [LinearMap.range_eq_top.mpr (edgePairing_surjective hω), finrank_top, Module.finrank_pi k,
      Module.finrank_pi k, Fintype.card_coe] at h
    exact Nat.eq_sub_of_add_eq' h
  let η : W →ₗ[k] W →ₗ[k] k :=
    ω.compl₁₂ ((vertIncl k G).comp W.subtype) ((vertIncl k G).comp W.subtype)
  have heven_sub : Even (Fintype.card V - G.edges.card) :=
    hWdim ▸ even_finrank_of_nondeg_alt η (fun w ↦ hω.alt_vert w.val) fun w hw ↦
      Subtype.ext (eq_zero_of_mem_ker_edgePairing hω w.property fun v hv ↦ hw ⟨v, hv⟩)
  obtain ⟨m, hm⟩ := heven_sub
  exact ⟨m + G.edges.card, by omega⟩

/-- SDR half of the forward direction of Theorem 13 (Aldi–Bevins 2024): a symplectic `L(G)`
admits a system of distinct representatives, via Hall's Marriage Theorem applied to a maximal
set violating Hall's condition. -/
private lemma hasHyperSDR_of_symplectic {k : Type u} [Field k] {V : Type u} [Finite V]
    [LinearOrder V] {G : SimpleHypergraph V}
    {ω : DaniMainkarHypergraph k G →ₗ[k] DaniMainkarHypergraph k G →ₗ[k] k}
    (hω : IsHyperSymplecticForm k G ω) : HasHyperSDR G := by
  let _ := Fintype.ofFinite V
  classical
  let φ : G.Edge → (V → k) := fun e v ↦ ω (edgeGen k G e) (vertGen k G v)
  have hli : LinearIndependent k φ := linearIndependent_edgeVertPairing hω
  have hhall : ∀ F : Finset G.Edge, F.card ≤ (F.biUnion (fun e : G.Edge ↦ e.val)).card := by
    by_contra hnot; push Not at hnot
    let bad : Finset (Finset G.Edge) := Finset.univ.filter fun F ↦
      (F.biUnion (fun e : G.Edge ↦ e.val)).card < F.card
    obtain ⟨F₀, hF₀⟩ := hnot
    have hbad_ne : bad.Nonempty := ⟨F₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF₀⟩⟩
    obtain ⟨F, hFmem, hFmax⟩ := Finset.exists_max_image bad (·.card) hbad_ne
    have hFlt : (F.biUnion (fun e : G.Edge ↦ e.val)).card < F.card :=
      (Finset.mem_filter.mp hFmem).2
    let U : Finset V := F.biUnion (fun e : G.Edge ↦ e.val)
    have hres : ∃ I ∈ F, ∃ v : V, v ∉ U ∧ φ I v ≠ 0 := by
      by_contra hall; push Not at hall
      let φF : F → (U → k) := fun e u ↦ φ e.val u.val
      have hliF : LinearIndependent k φF := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have hc_full : ∑ e : G.Edge, (if he : e ∈ F then c ⟨e, he⟩ else 0) • φ e = 0 := by
          ext v; rw [Finset.sum_apply]
          by_cases hvU : v ∈ U
          · have hsub := congrFun hc ⟨v, hvU⟩
            rw [Finset.sum_apply, Pi.zero_apply] at hsub
            trans ∑ e ∈ F, ((if he : e ∈ F then c ⟨e, he⟩ else 0) • φ e) v
            · exact (Finset.sum_subset (Finset.subset_univ F)
                (fun e _ he ↦ by simp [he])).symm
            · rw [← Finset.sum_coe_sort F (fun e ↦ ((if he : e ∈ F then c ⟨e, he⟩ else 0) • φ e) v)]
              rw [Pi.zero_apply, ← hsub]
              exact Finset.sum_congr rfl fun e _ ↦ by simp [e.property, φF]
          · exact Finset.sum_eq_zero fun e _ ↦ by
              by_cases he : e ∈ F
              · simp [he, hall e he v hvU]
              · simp [he]
        intro ⟨e, he⟩
        have := Fintype.linearIndependent_iff.mp hli _ hc_full e
        simpa [he] using this
      have hle := hliF.fintype_card_le_finrank
      rw [Fintype.card_coe, Module.finrank_pi k, Fintype.card_coe] at hle
      have hUcard : U.card < F.card := hFlt
      omega
    obtain ⟨I, hIF, v, hvU, hφIv⟩ := hres
    have hvI : v ∉ I.val := fun hv ↦ hvU (Finset.mem_biUnion.mpr ⟨I, hIF, hv⟩)
    let m : ℕ := I.val.card
    have hm1 : 1 ≤ m := Finset.card_pos.mpr (G.nonempty_of_mem I.val I.property)
    let S : Finset V := insert v I.val
    have hScard : S.card = m + 1 := Finset.card_insert_of_notMem hvI
    let tup : Fin (m + 1) → DaniMainkarHypergraph k G :=
      fun r ↦ vertGen k G (S.orderEmbOfFin hScard r)
    have hcl := hω.closed m hm1 tup
    have hv_rng : v ∈ Set.range (S.orderEmbOfFin hScard) := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self v I.val
    obtain ⟨rv, hrv⟩ := hv_rng
    have hterm_rv : (-1 : k) ^ (rv : ℕ) * ω (bracket k G m (tup ∘ rv.succAbove)) (tup rv) =
        (-1 : k) ^ (rv : ℕ) * φ I v := by
      congr 1
      have hbr_eq : bracket k G m (tup ∘ rv.succAbove) = edgeGen k G I := by
        have hseq : ∀ i : Fin m, S.orderEmbOfFin hScard (rv.succAbove i) =
            I.val.orderEmbOfFin rfl i := by
          have hmem : ∀ i : Fin m, S.orderEmbOfFin hScard (rv.succAbove i) ∈ I.val := fun i ↦ by
            have h1 := Finset.orderEmbOfFin_mem S hScard (rv.succAbove i)
            rcases Finset.mem_insert.mp h1 with hveq | hi
            · exact ((Fin.succAbove_ne rv i)
                ((S.orderEmbOfFin hScard).injective (hveq.trans hrv.symm))).elim
            · exact hi
          let g : Fin m ↪o V :=
            ⟨⟨fun i ↦ S.orderEmbOfFin hScard (rv.succAbove i),
              (S.orderEmbOfFin hScard).injective.comp (Fin.succAbove_right_injective)⟩,
              fun {i j} ↦ by
                change S.orderEmbOfFin hScard (rv.succAbove i) ≤
                  S.orderEmbOfFin hScard (rv.succAbove j) ↔ i ≤ j
                rw [(S.orderEmbOfFin hScard).le_iff_le,
                  (Fin.strictMono_succAbove rv).le_iff_le]⟩
          have hrng : Set.range g = I.val := by
            ext w; constructor
            · rintro ⟨i, rfl⟩; exact hmem i
            · intro hw
              have hwS : w ∈ Set.range (S.orderEmbOfFin hScard) := by
                rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_of_mem hw
              obtain ⟨r, hr⟩ := hwS
              have hne : r ≠ rv := fun h ↦ hvI (by rw [← hrv, ← h, hr]; exact hw)
              obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne
              exact ⟨i, by simp [g, hi, hr]⟩
          have huniq : (g : Fin m → V) = (I.val.orderEmbOfFin rfl : Fin m → V) :=
            Finset.orderEmbOfFin_unique (s := I.val) rfl
              (fun j ↦ by
                have : g j ∈ Set.range g := ⟨j, rfl⟩
                rw [hrng] at this; exact this)
              g.strictMono
          exact fun i ↦ congrFun huniq i
        have : tup ∘ rv.succAbove = fun i ↦ vertGen k G (I.val.orderEmbOfFin rfl i) := by
          funext i; simp [tup, hseq i]
        rw [this, bracket_vertGen_orderEmb I rfl]
      rw [hbr_eq]; simp [tup, hrv, φ]
    have hother_ne : ∃ r : Fin (m + 1), r ≠ rv ∧ bracket k G m (tup ∘ r.succAbove) ≠ 0 := by
      by_contra hall0; push Not at hall0
      rw [Finset.sum_eq_single rv (fun r _ hr ↦ by rw [hall0 r hr, map_zero, LinearMap.zero_apply,
        mul_zero]) (fun h ↦ absurd (Finset.mem_univ rv) h), hterm_rv] at hcl
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hφIv hcl
    obtain ⟨r', hr'ne, hr'br⟩ := hother_ne
    obtain ⟨J, hJ⟩ : ∃ J : G.Edge, (bracket k G m (tup ∘ r'.succAbove)).edge J ≠ 0 := by
      by_contra h; push Not at h; exact hr'br (by ext i <;> [rfl; exact h i])
    have hJcard : J.val.card = m := by
      by_contra hne; exact hJ (bracket_edge_of_card_ne m _ J hne)
    have hJsub : J.val ⊆ S := by
      by_contra hnot_sub
      obtain ⟨w, hwJ, hwnS⟩ := Finset.not_subset.mp hnot_sub
      have hw_rng : w ∈ Set.range (J.val.orderEmbOfFin hJcard) := by
        rw [Finset.range_orderEmbOfFin]; exact hwJ
      obtain ⟨j, hj⟩ := hw_rng
      rw [bracket_edge_of_card_eq m _ J hJcard] at hJ
      apply hJ; refine Matrix.det_eq_zero_of_column_eq_zero j fun i ↦ ?_
      simp only [Function.comp_apply, tup, vertGen_vert]
      exact ite_eq_right fun heq ↦
        hwnS (by rw [← hj, heq]; exact Finset.orderEmbOfFin_mem S hScard _)
    have hvJ : v ∈ J.val := by
      by_contra hvnJ
      have hsubI : J.val ⊆ I.val := fun w hw ↦
        (Finset.mem_insert.mp (hJsub hw)).resolve_left fun h ↦ hvnJ (h ▸ hw)
      have hJI : J.val = I.val := Finset.eq_of_subset_of_card_le hsubI (by rw [hJcard])
      rw [bracket_edge_of_card_eq m _ J hJcard] at hJ
      have hrv_miss : ∃ i : Fin m, r'.succAbove i = rv := Fin.exists_succAbove_eq hr'ne.symm
      obtain ⟨iv, hiv⟩ := hrv_miss
      apply hJ; refine Matrix.det_eq_zero_of_row_eq_zero iv fun q ↦ ?_
      simp only [Function.comp_apply, tup, hiv, hrv, vertGen_vert]
      refine ite_eq_right fun heq ↦ hvnJ ?_
      rw [← heq]; exact Finset.orderEmbOfFin_mem J.val hJcard q
    have hJnotF : J ∉ F := fun hJF ↦ hvU (Finset.mem_biUnion.mpr ⟨J, hJF, hvJ⟩)
    let F' : Finset G.Edge := insert J F
    have hU'_sub : F'.biUnion (fun e : G.Edge ↦ e.val) ⊆ insert v U := by
      intro w hw; obtain ⟨e, he, hwe⟩ := Finset.mem_biUnion.mp hw
      rcases Finset.mem_insert.mp he with rfl | heF
      · rcases Finset.mem_insert.mp (hJsub hwe) with hwv | hwI
        · rw [hwv]; exact Finset.mem_insert_self v U
        · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨I, hIF, hwI⟩)
      · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨e, heF, hwe⟩)
    have hF'lt : (F'.biUnion (fun e : G.Edge ↦ e.val)).card < F'.card := by
      have h1 := Finset.card_le_card hU'_sub
      rw [Finset.card_insert_of_notMem hvU] at h1
      rw [show F'.card = F.card + 1 from Finset.card_insert_of_notMem hJnotF]
      have hUcard : U.card < F.card := hFlt
      omega
    have hF'bad : F' ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF'lt⟩
    have hle_max := hFmax F' hF'bad
    rw [show F'.card = F.card + 1 from Finset.card_insert_of_notMem hJnotF] at hle_max
    omega
  exact (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun e : G.Edge ↦ e.val)).mp hhall

/-- Forward direction of Theorem 13 (Aldi–Bevins 2024): symplectic implies `Even (|V| + |E|)`
and `HasHyperSDR G`, proved over every field `k` via Hall's Marriage Theorem. -/
private lemma hasHyperSymplecticForm_mp {k : Type u} [Field k] {V : Type u} [Fintype V]
    [LinearOrder V] (G : SimpleHypergraph V) (h : HasHyperSymplecticForm k G) :
    Even (Fintype.card V + G.edges.card) ∧ HasHyperSDR G := by
  obtain ⟨ω, hω⟩ := h
  exact ⟨even_card_add_card_edges_of_symplectic hω, hasHyperSDR_of_symplectic hω⟩

/-- The value `ω(x, y)` of the explicit symplectic form built from an SDR `f` and an ordering `s`
of the unrepresented vertices, which are paired as `(s (2i), s (2i + 1))`. -/
private def sdrFormFun {k : Type u} [Field k] {V : Type u} [LinearOrder V]
    {G : SimpleHypergraph V} (f : G.Edge → V) {q : ℕ} (s : Fin (2 * q) ↪o V)
    (x y : DaniMainkarHypergraph k G) : k :=
  (∑ e : G.Edge, (x.edge e * y.vert (f e) +
    (-1 : k) ^ (e.val.card - 1) * x.vert (f e) * y.edge e)) +
  (∑ i : Fin q, (x.vert (s ⟨2 * i.val, by omega⟩) * y.vert (s ⟨2 * i.val + 1, by omega⟩) -
    x.vert (s ⟨2 * i.val + 1, by omega⟩) * y.vert (s ⟨2 * i.val, by omega⟩)))

/-- `sdrFormFun f s` as a bilinear form on `L(G)`. -/
private def sdrForm {k : Type u} [Field k] {V : Type u} [LinearOrder V]
    {G : SimpleHypergraph V} (f : G.Edge → V) {q : ℕ} (s : Fin (2 * q) ↪o V) :
    DaniMainkarHypergraph k G →ₗ[k] DaniMainkarHypergraph k G →ₗ[k] k :=
  LinearMap.mk₂ k (sdrFormFun f s)
    (fun x₁ x₂ y ↦ by
      simp only [sdrFormFun, add_vert, add_edge, Pi.add_apply, add_mul, mul_add,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring)
    (fun r x y ↦ by
      simp only [sdrFormFun, smul_vert, smul_edge, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun x y₁ y₂ ↦ by
      simp only [sdrFormFun, add_vert, add_edge, Pi.add_apply, mul_add,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring)
    (fun r x y ↦ by
      simp only [sdrFormFun, smul_vert, smul_edge, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Unfolding lemma for `sdrForm`. -/
private lemma sdrForm_apply {k : Type u} [Field k] {V : Type u} [LinearOrder V]
    {G : SimpleHypergraph V} (f : G.Edge → V) {q : ℕ} (s : Fin (2 * q) ↪o V)
    (x y : DaniMainkarHypergraph k G) : sdrForm f s x y = sdrFormFun f s x y := rfl

/-- Converse direction of Theorem 13 (Aldi–Bevins 2024): `Even (|V| + |E|)` and `HasHyperSDR G`
yield an explicit graded symplectic form on `L(G)` over every field `k`. -/
private lemma hasHyperSymplecticForm_mpr {k : Type u} [Field k] {V : Type u} [Fintype V]
    [LinearOrder V] (G : SimpleHypergraph V)
    (heven : Even (Fintype.card V + G.edges.card)) (hsdr : HasHyperSDR G) :
    HasHyperSymplecticForm k G := by
  classical
  obtain ⟨f, hfinj, hfmem⟩ := hsdr
  let S : Finset V := Finset.univ \ Finset.univ.image f
  have hScard_even : Even S.card := by
    have hle : G.edges.card ≤ Fintype.card V := by
      have := Fintype.card_le_of_injective f hfinj; rwa [Fintype.card_coe] at this
    have hcardS : S.card = Fintype.card V - G.edges.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_coe]
    obtain ⟨m, hm⟩ := heven
    exact ⟨m - G.edges.card, by omega⟩
  obtain ⟨q, hq⟩ := hScard_even
  have hSq : S.card = 2 * q := by omega
  let s : Fin (2 * q) ↪o V := S.orderEmbOfFin hSq
  refine ⟨sdrForm f s, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    change (∑ e : G.Edge, (0 * v (f e) + (-1 : k) ^ (e.val.card - 1) * v (f e) * 0)) +
      (∑ i : Fin q, (v (s ⟨2 * i.val, by omega⟩) * v (s ⟨2 * i.val + 1, by omega⟩) -
        v (s ⟨2 * i.val + 1, by omega⟩) * v (s ⟨2 * i.val, by omega⟩))) = 0
    simp only [zero_mul, mul_zero, add_zero, Finset.sum_const_zero, zero_add]
    exact Finset.sum_eq_zero fun _ _ ↦ by ring
  · intro e v
    have h1 : sdrForm f s (vertGen k G v) (edgeGen k G e) =
        (-1 : k) ^ (e.val.card - 1) * (if f e = v then 1 else 0) := by
      simp only [sdrForm_apply, sdrFormFun, vertGen_vert, vertGen_edge,
        edgeGen_vert, edgeGen_edge, zero_add, mul_zero, sub_self,
        Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single e (fun e' _ hne ↦ by simp [hne])
        (fun hm ↦ absurd (Finset.mem_univ e) hm)]
      simp
    have h2 : sdrForm f s (edgeGen k G e) (vertGen k G v) = if f e = v then 1 else 0 := by
      simp only [sdrForm_apply, sdrFormFun, vertGen_vert,
        edgeGen_vert, edgeGen_edge, zero_mul, mul_zero, add_zero, sub_self,
        Finset.sum_const_zero]
      rw [Finset.sum_eq_single e (fun e' _ hne ↦ by simp [hne])
        (fun hm ↦ absurd (Finset.mem_univ e) hm)]
      simp
    rw [h1, h2]
  · intro e₁ e₂; simp [sdrForm_apply, sdrFormFun, edgeGen_vert]
  · intro x hx
    have hxe : ∀ e : G.Edge, x.edge e = 0 := fun e ↦ by
      have h := hx (vertGen k G (f e))
      change sdrFormFun f s x (vertGen k G (f e)) = 0 at h
      have hne1 : ∀ i : Fin q, s ⟨2 * i.val, by omega⟩ ≠ f e := fun i h1 ↦
        (Finset.mem_sdiff.mp (h1 ▸ Finset.orderEmbOfFin_mem S hSq ⟨2 * i.val, by omega⟩)).2
          (Finset.mem_image_of_mem f (Finset.mem_univ e))
      have hne2 : ∀ i : Fin q, s ⟨2 * i.val + 1, by omega⟩ ≠ f e := fun i h2 ↦
        (Finset.mem_sdiff.mp (h2 ▸ Finset.orderEmbOfFin_mem S hSq ⟨2 * i.val + 1, by omega⟩)).2
          (Finset.mem_image_of_mem f (Finset.mem_univ e))
      simp only [sdrFormFun, vertGen_vert, vertGen_edge, mul_zero, add_zero,
        mul_ite, mul_one, hne1, hne2, ↓reduceIte, sub_self, Finset.sum_const_zero] at h
      rw [Finset.sum_eq_single e (fun e' _ hne ↦ by simp [hfinj.ne hne])
        (fun hm ↦ absurd (Finset.mem_univ e) hm)] at h
      simpa using h
    have hxv : ∀ v : V, x.vert v = 0 := fun v ↦ by
      by_cases hfv : ∃ e : G.Edge, f e = v
      · obtain ⟨e, rfl⟩ := hfv
        have h := hx (edgeGen k G e); change sdrFormFun f s x (edgeGen k G e) = 0 at h
        simp only [sdrFormFun, edgeGen_vert, edgeGen_edge, mul_zero, zero_add,
          sub_self, Finset.sum_const_zero, add_zero, mul_ite, mul_one] at h
        rw [Finset.sum_eq_single e (fun _ _ hne ↦ by simp [hne])
          (fun hm ↦ absurd (Finset.mem_univ e) hm)] at h
        simp only [↓reduceIte] at h
        exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (by norm_num))
      · have hvS : v ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hm ↦ by
          obtain ⟨e, _, he⟩ := Finset.mem_image.mp hm; exact hfv ⟨e, he⟩⟩
        have hv_rng : v ∈ Set.range s := by rw [Finset.range_orderEmbOfFin]; exact hvS
        obtain ⟨j, hj⟩ := hv_rng
        let i : Fin q := ⟨j.val / 2, by omega⟩
        by_cases hevj : j.val % 2 = 0
        · have h := hx (vertGen k G (s ⟨2 * i.val + 1, by omega⟩))
          change sdrFormFun f s x (vertGen k G (s ⟨2 * i.val + 1, by omega⟩)) = 0 at h
          have hE0 : ∑ e : G.Edge, (x.edge e * (vertGen k G (s ⟨2 * i.val + 1, by omega⟩)).vert
              (f e) + (-1 : k) ^ (e.val.card - 1) * x.vert (f e) *
              (vertGen k G (s ⟨2 * i.val + 1, by omega⟩)).edge e) = 0 :=
            Finset.sum_eq_zero fun e _ ↦ by simp [hxe e]
          dsimp only [sdrFormFun] at h; rw [hE0, zero_add] at h
          rw [Finset.sum_eq_single i (fun i' _ hne ↦ by
            have hne' : i'.val ≠ i.val := fun heq ↦ hne (Fin.ext heq)
            have h1 : s ⟨2 * i'.val, by omega⟩ ≠ s ⟨2 * i.val + 1, by omega⟩ := fun heq ↦ by
              have := congrArg Fin.val (s.injective heq); dsimp only at this; omega
            have h2 : s ⟨2 * i'.val + 1, by omega⟩ ≠ s ⟨2 * i.val + 1, by omega⟩ := fun heq ↦ by
              have := congrArg Fin.val (s.injective heq); dsimp only at this; omega
            simp [vertGen_vert, h1, h2])
            (fun hm ↦ absurd (Finset.mem_univ i) hm)] at h
          have hne' : s ⟨2 * i.val, by omega⟩ ≠ s ⟨2 * i.val + 1, by omega⟩ := fun heq ↦ by
            have := congrArg Fin.val (s.injective heq); dsimp only at this; omega
          simp only [vertGen_vert, ite_eq_right hne', ↓reduceIte, mul_one, mul_zero,
            sub_zero] at h
          rw [show (⟨2 * i.val, by omega⟩ : Fin (2 * q)) = j from Fin.ext (by dsimp [i]; omega),
            hj] at h; exact h
        · have h := hx (vertGen k G (s ⟨2 * i.val, by omega⟩))
          change sdrFormFun f s x (vertGen k G (s ⟨2 * i.val, by omega⟩)) = 0 at h
          have hE0 : ∑ e : G.Edge, (x.edge e * (vertGen k G (s ⟨2 * i.val, by omega⟩)).vert (f e) +
              (-1 : k) ^ (e.val.card - 1) * x.vert (f e) *
              (vertGen k G (s ⟨2 * i.val, by omega⟩)).edge e) = 0 :=
            Finset.sum_eq_zero fun e _ ↦ by simp [hxe e]
          dsimp only [sdrFormFun] at h; rw [hE0, zero_add] at h
          rw [Finset.sum_eq_single i (fun i' _ hne ↦ by
            have hne' : i'.val ≠ i.val := fun heq ↦ hne (Fin.ext heq)
            have h1 : s ⟨2 * i'.val, by omega⟩ ≠ s ⟨2 * i.val, by omega⟩ := fun heq ↦ by
              have := congrArg Fin.val (s.injective heq); dsimp only at this; omega
            have h2 : s ⟨2 * i'.val + 1, by omega⟩ ≠ s ⟨2 * i.val, by omega⟩ := fun heq ↦ by
              have := congrArg Fin.val (s.injective heq); dsimp only at this; omega
            simp [vertGen_vert, h1, h2])
            (fun hm ↦ absurd (Finset.mem_univ i) hm)] at h
          have hne' : s ⟨2 * i.val + 1, by omega⟩ ≠ s ⟨2 * i.val, by omega⟩ := fun heq ↦ by
            have := congrArg Fin.val (s.injective heq); dsimp only at this; omega
          simp only [vertGen_vert, ite_eq_right hne', ↓reduceIte, mul_one, mul_zero,
            zero_sub, neg_eq_zero] at h
          rw [show (⟨2 * i.val + 1, by omega⟩ : Fin (2 * q)) = j from Fin.ext (by dsimp [i]; omega),
            hj] at h; exact h
    ext i <;> [exact hxv i; exact hxe i]
  · intro m _ x
    simp only [sdrForm_apply, sdrFormFun, bracket_vert, Pi.zero_apply,
      mul_zero, zero_mul, add_zero, sub_self, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    by_cases he : e.val.card = m
    · let N : Matrix (Fin (m + 1)) (Fin (m + 1)) k := Matrix.of fun r c ↦
        Fin.cases ((x r).vert (f e)) (fun j ↦ (x r).vert (e.val.orderEmbOfFin he j)) c
      have hdet0 : N.det = 0 := by
        have hmem : f e ∈ Set.range (e.val.orderEmbOfFin he) := by
          rw [Finset.range_orderEmbOfFin]; exact hfmem e
        obtain ⟨j₀, hj₀⟩ := hmem
        exact Matrix.det_zero_of_column_eq (Fin.succ_ne_zero j₀).symm fun r ↦ by
          simp [N, hj₀]
      rw [Matrix.det_succ_column_zero] at hdet0
      rw [← hdet0]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [bracket_edge_of_card_eq m _ e he]
      have hsub : N.submatrix r.succAbove Fin.succ =
          Matrix.of (fun i j : Fin m ↦
            (x (r.succAbove i)).vert (e.val.orderEmbOfFin he j)) := by
        ext i j; simp [N]
      rw [hsub]; simp only [N, Matrix.of_apply, Fin.cases_zero, Function.comp_def]
      change (-1 : k) ^ (r : ℕ) * ((Matrix.of fun i j ↦
          (x (r.succAbove i)).vert ((e.val.orderEmbOfFin he) j)).det * (x r).vert (f e)) =
        (-1 : k) ^ (r : ℕ) * (x r).vert (f e) * (Matrix.of fun i j ↦
          (x (r.succAbove i)).vert ((e.val.orderEmbOfFin he) j)).det
      ring
    · exact Finset.sum_eq_zero fun r _ ↦ by
        rw [bracket_edge_of_card_ne m _ e he, zero_mul, mul_zero]

/-- Symplectic criterion for 2-step nilpotent `L_∞`-algebras of hypergraphs (Aldi–Bevins 2024,
Thm. 13): over every field `k`, `L(G)` is symplectic iff `|V| + |E|` is even and `G` admits a
system of distinct representatives. -/
theorem hasHyperSymplecticForm_iff (k : Type u) [Field k] {V : Type u} [Fintype V]
    [LinearOrder V] (G : SimpleHypergraph V) :
    HasHyperSymplecticForm k G ↔ Even (Fintype.card V + G.edges.card) ∧ HasHyperSDR G :=
  ⟨hasHyperSymplecticForm_mp G, fun ⟨heven, hsdr⟩ ↦ hasHyperSymplecticForm_mpr G heven hsdr⟩

/-- Bridge to simple graphs: `HasHyperSymplecticForm k (ofSimpleGraph G)` is equivalent to
`DaniMainkar.HasSymplecticForm k G`. -/
theorem hasHyperSymplecticForm_ofSimpleGraph_iff (k : Type u) [Field k] {V : Type u}
    [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasHyperSymplecticForm k (SimpleHypergraph.ofSimpleGraph G) ↔
      DaniMainkar.HasSymplecticForm k G := by
  rw [hasHyperSymplecticForm_iff k _, DaniMainkar.hasSymplecticForm_iff k G]
  have hcardE : (SimpleHypergraph.ofSimpleGraph G).edges.card =
      Fintype.card (DaniMainkar.OrderedEdge G) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (orderedEdgeEquivHyperEdge G).symm
  rw [hcardE]
  refine and_congr_right fun _ ↦ ?_
  let eE := orderedEdgeEquivHyperEdge G
  constructor
  · rintro ⟨f, hfinj, hfmem⟩
    refine ⟨f ∘ eE, hfinj.comp eE.injective, fun e ↦ ?_⟩
    simpa [eE, orderedEdgeEquivHyperEdge] using hfmem (eE e)
  · rintro ⟨f, hfinj, hfmem⟩
    refine ⟨f ∘ eE.symm, hfinj.comp eE.symm.injective, fun e ↦ ?_⟩
    have hm := hfmem (eE.symm e)
    have hEq := congrArg Subtype.val (eE.apply_symm_apply e)
    rw [← hEq]
    rcases hm with h1 | h2
    · change f (eE.symm e) ∈ ({(eE.symm e).val.1, (eE.symm e).val.2} : Finset V)
      simp [h1]
    · change f (eE.symm e) ∈ ({(eE.symm e).val.1, (eE.symm e).val.2} : Finset V)
      simp [h2]

/-- Aldi–Bevins (2024), Example 9: a connected hypergraph on `Fin 6` with `|V| = |E| = 6` that
fails Hall's condition and therefore admits no SDR and no symplectic form. -/
def example9Hypergraph : SimpleHypergraph (Fin 6) where
  edges := {{0, 1}, {0, 2}, {1, 2}, {2, 3}, {1, 3}, {3, 4, 5}}
  nonempty_of_mem := by decide

/-- `example9Hypergraph` has `6` edges (equal to `|V| = 6`). -/
lemma example9Hypergraph_card_edges : example9Hypergraph.edges.card = 6 := by decide

/-- `example9Hypergraph` does not admit a system of distinct representatives. -/
theorem example9_not_hasHyperSDR : ¬HasHyperSDR example9Hypergraph := by
  rintro ⟨f, hfinj, hfmem⟩
  let F : Finset example9Hypergraph.Edge :=
    Finset.univ.filter fun e ↦
      e.val ∈ ({{0, 1}, {0, 2}, {1, 2}, {2, 3}, {1, 3}} : Finset (Finset (Fin 6)))
  have hFcard : F.card = 5 := by decide
  have hsub : F.image f ⊆ ({0, 1, 2, 3} : Finset (Fin 6)) := by
    intro v hv
    obtain ⟨e, heF, rfl⟩ := Finset.mem_image.mp hv
    have he := (Finset.mem_filter.mp heF).2
    have hfv := hfmem e
    have hpair : e.val ⊆ ({0, 1, 2, 3} : Finset (Fin 6)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with h | h | h | h | h <;> rw [h] <;> decide
    exact hpair hfv
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hfinj, hFcard] at h1
  norm_num [show ({0, 1, 2, 3} : Finset (Fin 6)).card = 4 by decide] at h1

/-- `L(example9Hypergraph)` admits no symplectic form over any field `k`. -/
theorem example9_not_hasHyperSymplecticForm (k : Type) [Field k] :
    ¬HasHyperSymplecticForm k example9Hypergraph := fun h ↦
  example9_not_hasHyperSDR ((hasHyperSymplecticForm_iff k example9Hypergraph).mp h).2

end Hypergraph
