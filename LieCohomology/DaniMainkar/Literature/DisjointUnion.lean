/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Essential

/-!
# Poincaré polynomials and Betti numbers of disjoint unions

Proves the Künneth multiplicativity of Poincaré polynomials for disjoint unions of finite simple
graphs over an arbitrary field `k`:

* `DaniMainkar.poincarePoly_sumGraph`: `b(G₁ + G₂, x) = b(G₁, x) * b(G₂, x)`.
* `DaniMainkar.bettiNumber_sumGraph`:
  `b_p(G₁ + G₂) = ∑_{i=0}^p b_i(G₁) * b_{p - i}(G₂)`.
-/

@[expose] public section

universe u

namespace DaniMainkar

open Polynomial

/-- Helper: coefficient of `essentialPoincarePoly k G` at degree `p`. -/
private lemma coeff_essPoincare {V : Type u} [Fintype V] [LinearOrder V]
    (k : Type u) [Field k] (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ) :
    (essentialPoincarePoly k G).coeff p = essentialBetti k G p := by
  rw [essentialPoincarePoly, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  by_cases hp : p < Fintype.card V + Fintype.card (OrderedEdge G) + 1
  · rw [Finset.sum_eq_single p (fun q _ hq ↦ by simp [hq])
      (fun h ↦ absurd (Finset.mem_range.mpr hp) h)]
    simp
  · rw [essentialBetti_eq_zero_of_lt k G (by omega)]
    exact Finset.sum_eq_zero fun q hq ↦ by
      simp [ne_of_lt (by rw [Finset.mem_range] at hq; omega : q < p)]

/-- Helper: coefficient of `poincarePoly k G` at degree `p`. -/
private lemma coeff_poincare {V : Type u} [Fintype V] [LinearOrder V]
    (k : Type u) [Field k] (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ) :
    (poincarePoly k G).coeff p = bettiNumber k G p := by
  rw [poincarePoly, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  by_cases hp : p < Fintype.card V + Fintype.card (OrderedEdge G) + 1
  · rw [Finset.sum_eq_single p (fun q _ hq ↦ by simp [hq])
      (fun h ↦ absurd (Finset.mem_range.mpr hp) h)]
    simp
  · rw [bettiNumber_eq_zero_of_lt k G (by omega)]
    exact Finset.sum_eq_zero fun q hq ↦ by
      simp [ne_of_lt (by rw [Finset.mem_range] at hq; omega : q < p)]

/-- Graph isomorphism between an induced subgraph of `sumGraph G₁ G₂` and the disjoint union of
the two component induced subgraphs. -/
private def induceSumGraphIso {V₁ V₂ : Type u}
    [LinearOrder V₁] [LinearOrder V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (S₁ : Finset V₁) (S₂ : Finset V₂) :
    (sumGraph G₁ G₂).induce
      ((S₁.image (fun v ↦ toLex (Sum.inl v)) ∪
        S₂.image (fun v ↦ toLex (Sum.inr v)) : Finset (V₁ ⊕ₗ V₂)) : Set (V₁ ⊕ₗ V₂)) ≃g
      sumGraph (G₁.induce (S₁ : Set V₁)) (G₂.induce (S₂ : Set V₂)) where
  toFun := fun ⟨x, hx⟩ ↦
    match x, hx with
    | Sum.inl v, hx =>
      toLex (Sum.inl ⟨v, by
        have hx' : toLex (Sum.inl v) ∈ S₁.image (fun a ↦ toLex (Sum.inl a)) ∪
            S₂.image (fun b ↦ toLex (Sum.inr b)) := hx
        simpa [Finset.mem_union, Finset.mem_image] using hx'⟩)
    | Sum.inr w, hx =>
      toLex (Sum.inr ⟨w, by
        have hx' : toLex (Sum.inr w) ∈ S₁.image (fun a ↦ toLex (Sum.inl a)) ∪
            S₂.image (fun b ↦ toLex (Sum.inr b)) := hx
        simpa [Finset.mem_union, Finset.mem_image] using hx'⟩)
  invFun y :=
    match y with
    | Sum.inl ⟨v, hv⟩ =>
      ⟨toLex (Sum.inl v), Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)⟩
    | Sum.inr ⟨w, hw⟩ =>
      ⟨toLex (Sum.inr w), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)⟩
  left_inv := fun ⟨x, _⟩ ↦ by cases x with | _ s => cases s <;> rfl
  right_inv y := by
    cases y with
    | _ s => cases s with | inl v => cases v; rfl | inr w => cases w; rfl
  map_rel_iff' := fun {a b} ↦ by
    cases a with | mk a ha =>
    cases b with | mk b hb =>
    cases a with | _ sa =>
    cases b with | _ sb =>
    cases sa <;> cases sb <;> exact Iff.rfl

/-- Equivalence between `Finset (V₁ ⊕ₗ V₂)` and `Finset V₁ × Finset V₂`. -/
private def finsetLexSumEquiv {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂]
    [LinearOrder V₁] [LinearOrder V₂] :
    Finset V₁ × Finset V₂ ≃ Finset (V₁ ⊕ₗ V₂) where
  toFun := fun ⟨S₁, S₂⟩ ↦
    S₁.image (fun v ↦ toLex (Sum.inl v)) ∪ S₂.image (fun v ↦ toLex (Sum.inr v))
  invFun S :=
    (Finset.univ.filter fun v ↦ toLex (Sum.inl v) ∈ S,
     Finset.univ.filter fun w ↦ toLex (Sum.inr w) ∈ S)
  left_inv := fun ⟨S₁, S₂⟩ ↦ Prod.ext
    (by ext v; simp [Finset.mem_union, Finset.mem_image])
    (by ext w; simp [Finset.mem_union, Finset.mem_image])
  right_inv S := by
    ext x; cases hx : ofLex x with
    | inl v =>
      have hxe : x = toLex (Sum.inl v) := (toLex_ofLex x).symm.trans (congrArg toLex hx)
      subst hxe; simp [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    | inr w =>
      have hxe : x = toLex (Sum.inr w) := (toLex_ofLex x).symm.trans (congrArg toLex hx)
      subst hxe; simp [Finset.mem_union, Finset.mem_image, Finset.mem_filter]

/-- Multiplicativity of the full Poincaré polynomial under disjoint union over any field `k`:
`b(G₁ + G₂, x) = b(G₁, x) * b(G₂, x)`. -/
theorem poincarePoly_sumGraph (k : Type u) [Field k] {V₁ V₂ : Type u}
    [Fintype V₁] [Fintype V₂] [LinearOrder V₁] [LinearOrder V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    poincarePoly k (sumGraph G₁ G₂) = poincarePoly k G₁ * poincarePoly k G₂ := by
  classical
  rw [poincarePoly_eq_sum_essential k (sumGraph G₁ G₂),
    poincarePoly_eq_sum_essential k G₁,
    poincarePoly_eq_sum_essential k G₂,
    Finset.sum_mul_sum]
  rw [← Equiv.sum_comp finsetLexSumEquiv]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun S₁ _ ↦ Finset.sum_congr rfl fun S₂ _ ↦ ?_
  have hcongr : essentialPoincarePoly k
        ((sumGraph G₁ G₂).induce (finsetLexSumEquiv (S₁, S₂) : Set (V₁ ⊕ₗ V₂))) =
      essentialPoincarePoly k
        (sumGraph (G₁.induce (S₁ : Set V₁)) (G₂.induce (S₂ : Set V₂))) := by
    have hiso := induceSumGraphIso G₁ G₂ S₁ S₂
    ext p
    rw [coeff_essPoincare, coeff_essPoincare]
    exact essentialBetti_congr (k := k) _ _ hiso p
  rw [hcongr]
  exact essentialPoincarePoly_sum k (G₁.induce (S₁ : Set V₁)) (G₂.induce (S₂ : Set V₂))

/-- Künneth formula for Betti numbers of a disjoint union of graphs over any field `k`:
`b_p(G₁ + G₂) = ∑_{i=0}^p b_i(G₁) * b_{p - i}(G₂)`. -/
theorem bettiNumber_sumGraph (k : Type u) [Field k] {V₁ V₂ : Type u}
    [Finite V₁] [Finite V₂] [LinearOrder V₁] [LinearOrder V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (p : ℕ) :
    bettiNumber k (sumGraph G₁ G₂) p =
      ∑ i ∈ Finset.range (p + 1), bettiNumber k G₁ i * bettiNumber k G₂ (p - i) := by
  let _ := Fintype.ofFinite V₁
  let _ := Fintype.ofFinite V₂
  classical
  have h := congrArg (fun q : Polynomial ℕ ↦ q.coeff p) (poincarePoly_sumGraph k G₁ G₂)
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ (poincarePoly k G₁).coeff a * (poincarePoly k G₂).coeff b) p] at h
  rw [coeff_poincare] at h
  refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [coeff_poincare, coeff_poincare]

/-- Künneth formula for essential Betti numbers of a disjoint union of graphs over any field `k`:
`β_p(G₁ + G₂) = ∑_{i=0}^p β_i(G₁) * β_{p - i}(G₂)`. -/
theorem essentialBetti_sumGraph (k : Type u) [Field k] {V₁ V₂ : Type u}
    [Fintype V₁] [Fintype V₂] [LinearOrder V₁] [LinearOrder V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (p : ℕ) :
    essentialBetti k (sumGraph G₁ G₂) p =
      ∑ i ∈ Finset.range (p + 1), essentialBetti k G₁ i * essentialBetti k G₂ (p - i) := by
  classical
  have h := congrArg (fun q : Polynomial ℕ ↦ q.coeff p) (essentialPoincarePoly_sum k G₁ G₂)
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ (essentialPoincarePoly k G₁).coeff a * (essentialPoincarePoly k G₂).coeff b) p] at h
  rw [coeff_essPoincare] at h
  refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [coeff_essPoincare, coeff_essPoincare]

end DaniMainkar
