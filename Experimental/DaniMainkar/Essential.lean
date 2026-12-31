/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Experimental.DaniMainkar.Grading
public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.CartanMagic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.Sum.Order

/-!
# Essential cohomology and induced-subgraph decomposition

Formalizes the vertex-support decomposition of the Chevalley–Eilenberg complex of a Dani–Mainkar
Lie algebra introduced by Aldi, Butler, Gardiner, Grandini, Lichtenwalner, and Pan (JPAA 2025,
`arXiv:2402.14188`, Def. 15 & Thm. 20) and used in `arXiv:2611.17014v2` (§2.2).

## Main definitions

* `DaniMainkar.genSupport`: vertex support of a vertex or ordered-edge generator.
* `DaniMainkar.supportCochain`: the subcomplex `C•(G, S)` supported on `S : Finset V`.
* `DaniMainkar.essentialCohomology`: the essential cohomology `ℋ^p(G)`.
* `DaniMainkar.bettiNumber`, `DaniMainkar.essentialBetti`: `b_p(G)` and `β_p(G)`.
* `DaniMainkar.poincarePoly`, `DaniMainkar.essentialPoincarePoly`: `b(G, x)` and `β(G, x)`.
-/

@[expose] public section

universe u v

namespace DaniMainkar

section Support

variable (R : Type u) [CommRing R] {V : Type u} [LinearOrder V] (G : SimpleGraph V)

/-- Vertex support of a basis generator in `V ⊕ OrderedEdge G`. -/
def genSupport : V ⊕ OrderedEdge G → Finset V
  | Sum.inl a => {a}
  | Sum.inr e => {e.1.1, e.1.2}

/-- The subcomplex `C^p(G, S)` of scalar `p`-cochains supported on `p`-tuples of basis generators
whose union of vertex supports equals `S` (ABGGLP 2025, Def. 15). -/
def supportCochain (S : Finset V) (p : ℕ) :
    Submodule R (LieModule.Cohomology.cochain R (DaniMainkar R G)
      (TrivialLieModule R (DaniMainkar R G) R) p) where
  carrier := {α | ∀ f : Fin p → V ⊕ OrderedEdge G,
    (Finset.univ.biUnion fun i ↦ genSupport G (f i)) ≠ S →
    α (fun i ↦ match f i with
      | Sum.inl a => vertGen R G a
      | Sum.inr e => edgeGen R G e) = 0}
  add_mem' := by sorry
  zero_mem' := by sorry
  smul_mem' := by sorry

/-- The Chevalley–Eilenberg differential preserves exact vertex support `S`. -/
theorem ceDifferential_mem_supportCochain (S : Finset V) (p : ℕ)
    {α : LieModule.Cohomology.cochain R (DaniMainkar R G)
      (TrivialLieModule R (DaniMainkar R G) R) p}
    (hα : α ∈ supportCochain R G S p) :
    LieModule.Cohomology.ceDifferential R (DaniMainkar R G)
      (TrivialLieModule R (DaniMainkar R G) R) p α ∈ supportCochain R G S (p + 1) := by
  -- Hint: replacing `edgeGen ⟨(a, b), _⟩` by `vertGen a` and `vertGen b` leaves the union of
  -- vertex supports `{a, b}` unchanged!
  sorry

/-- For fixed degree `p`, scalar cochains split across all vertex subsets `S` (ABGGLP 2025). -/
theorem iSup_supportCochain_eq_top [Fintype V] [DecidableRel G.Adj] (p : ℕ) :
    ⨆ S : Finset V, supportCochain R G S p = ⊤ := by
  -- Hint: project any cochain `α` onto its component supported on each `S : Finset V`.
  sorry

/-- The restricted Chevalley–Eilenberg differential on `supportCochain R G S`. -/
def supportDifferential (S : Finset V) (p : ℕ) :
    supportCochain R G S p →ₗ[R] supportCochain R G S (p + 1) :=
  LinearMap.restrict (LieModule.Cohomology.ceDifferential R (DaniMainkar R G)
    (TrivialLieModule R (DaniMainkar R G) R) p)
    (fun _ hα ↦ ceDifferential_mem_supportCochain R G S p hα)

/-- The vertex-support subcomplex `C•(G, S)` as a `CochainComplex (ModuleCat R) ℕ`. -/
def supportCochainComplex (S : Finset V) : CochainComplex (ModuleCat.{u} R) ℕ :=
  CochainComplex.of
    (fun p ↦ ModuleCat.of R (supportCochain R G S p))
    (fun p ↦ ModuleCat.ofHom (supportDifferential R G S p))
    (fun p ↦ by
      -- Hint: `ext ⟨α, hα⟩; exact Subtype.ext (LinearMap.congr_fun
      -- (LieModule.Cohomology.ceDifferential_comp_ceDifferential _ _ _ p) α)`
      sorry)

/-- The `p`-th essential cohomology `ℋ^p(G)` of a Dani–Mainkar Lie algebra (ABGGLP 2025,
Def. 15). -/
noncomputable def essentialCohomology [Fintype V] (p : ℕ) : ModuleCat.{u} R :=
  (supportCochainComplex R G Finset.univ).homology p

end Support

section Invariants

variable (k : Type u) [Field k] {V : Type u} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The `p`-th Betti number `b_p(G) = dim_k H^p(L(G), k)`. -/
noncomputable def bettiNumber (p : ℕ) : ℕ :=
  Module.finrank k
    (LieModule.Cohomology.ceCohomology k (DaniMainkar k G)
      (TrivialLieModule k (DaniMainkar k G) k) p)

/-- The `p`-th essential Betti number `β_p(G) = dim_k ℋ^p(G)` (ABGGLP 2025, Def. 15). -/
noncomputable def essentialBetti (p : ℕ) : ℕ :=
  Module.finrank k (essentialCohomology k G p)

/-- The Poincaré polynomial `b(G, x) = ∑_p b_p(G) x^p`. -/
noncomputable def poincarePoly : Polynomial ℕ :=
  ∑ p ∈ Finset.range (Fintype.card V + Fintype.card (OrderedEdge G) + 1),
    Polynomial.monomial p (bettiNumber k G p)

/-- The essential Poincaré polynomial `β(G, x) = ∑_p β_p(G) x^p`. -/
noncomputable def essentialPoincarePoly : Polynomial ℕ :=
  ∑ p ∈ Finset.range (Fintype.card V + Fintype.card (OrderedEdge G) + 1),
    Polynomial.monomial p (essentialBetti k G p)

/-- Support cohomology at `S` is isomorphic to the essential cohomology of the induced subgraph
`G[S]` (ABGGLP 2025, Thm. 20). -/
noncomputable def supportCohomologyIsoEssential (S : Finset V) (p : ℕ) :
    (supportCochainComplex k G S).homology p ≅ essentialCohomology k (G.induce (S : Set V)) p := by
  -- Hint: construct a cochain complex isomorphism identifying generators supported in `S` with
  -- generators of `DaniMainkar k (G.induce (S : Set V))`.
  sorry

/-- Induced-subgraph decomposition of Betti numbers (ABGGLP 2025, Thm. 20; `2611.17014v2`,
Eq. (1)): `b_p(G) = ∑ S : Finset V, β_p(G[S])`. -/
theorem bettiNumber_eq_sum_essential (p : ℕ) :
    bettiNumber k G p = ∑ S : Finset V, essentialBetti k (G.induce (S : Set V)) p := by
  -- Hint: combine `iSup_supportCochain_eq_top` (direct sum decomposition of the complex) with
  -- `supportCohomologyIsoEssential`.
  sorry

/-- Induced-subgraph decomposition of the Poincaré polynomial (ABGGLP 2025, Thm. 20;
`2611.17014v2`, Eq. (3)): `b(G, x) = ∑ S : Finset V, β(G[S], x)`. -/
theorem poincarePoly_eq_sum_essential :
    poincarePoly k G = ∑ S : Finset V, essentialPoincarePoly k (G.induce (S : Set V)) := by
  -- Hint: compare coefficients using `bettiNumber_eq_sum_essential` (note `G[S]` has no higher
  -- cohomology beyond `|V(G)| + |E(G)|`).
  sorry

/-- Disjoint-union graph lifted to the lexicographically ordered sum `V₁ ⊕ₗ V₂`. -/
def sumGraph {V₁ V₂ : Type u} [LinearOrder V₁] [LinearOrder V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) : SimpleGraph (V₁ ⊕ₗ V₂) :=
  (G₁ ⊕g G₂).comap ofLex

instance sumGraphDecidableRel {V₁ V₂ : Type u} [LinearOrder V₁] [LinearOrder V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    DecidableRel (sumGraph G₁ G₂).Adj := fun a b ↦ by
  cases ha : ofLex a <;> cases hb : ofLex b <;>
    simp only [sumGraph, SimpleGraph.comap_adj, ha, hb, SimpleGraph.sum] <;>
    infer_instance

/-- Multiplicativity of essential Poincaré polynomials under disjoint union (`2611.17014v2`,
Eq. (2)): `β(G₁ + G₂, x) = β(G₁, x) * β(G₂, x)`. -/
theorem essentialPoincarePoly_sum {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂]
    [LinearOrder V₁] [LinearOrder V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    essentialPoincarePoly k (sumGraph G₁ G₂) =
      essentialPoincarePoly k G₁ * essentialPoincarePoly k G₂ := by
  -- Hint: `DaniMainkar k (G₁ ⊕g G₂) ≃ₗ⁅k⁆ DaniMainkar k G₁ × DaniMainkar k G₂`, then apply the
  -- Künneth formula on the full-support subcomplexes.
  sorry

/-- Monotonicity under induced subgraphs (`2611.17014v2`, Rem. 2.7):
`b_p(G[S]) ≤ b_p(G)` for every vertex subset `S`. -/
theorem bettiNumber_mono_of_induce (S : Finset V) (p : ℕ) :
    bettiNumber k (G.induce (S : Set V)) p ≤ bettiNumber k G p := by
  -- Hint: apply `bettiNumber_eq_sum_essential` to both sides; every subset of `S` is a subset of
  -- `V` and every term `essentialBetti` is nonnegative.
  sorry

/-- Vanishing Euler characteristic of a nonempty Dani–Mainkar nilmanifold (`2611.17014v2`,
Rem. 2.4): `b(G, -1) = 0`. -/
theorem poincarePoly_eval_neg_one [Nonempty V] :
    ((poincarePoly k G).map (Nat.castRingHom ℤ)).eval (-1) = 0 := by
  -- Hint: the alternating sum of Betti numbers equals the alternating sum of cochain dimensions
  -- `∑ p, (-1)^p * choose (|V| + |E|) p = (1 - 1)^(|V| + |E|) = 0`.
  sorry

/-- Alternating sum of essential Betti numbers (`2611.17014v2`, Rem. 2.4):
`β(G, -1) = (-1)^|V|`. -/
theorem essentialPoincarePoly_eval_neg_one :
    ((essentialPoincarePoly k G).map (Nat.castRingHom ℤ)).eval (-1) =
      (-1 : ℤ) ^ Fintype.card V := by
  -- Hint: induct on `Fintype.card V` using `poincarePoly_eq_sum_essential` and
  -- `poincarePoly_eval_neg_one`!
  sorry

end Invariants

end DaniMainkar
