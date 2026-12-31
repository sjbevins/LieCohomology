/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LieCohomology.DaniMainkar.Essential
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Classical literature results for Dani–Mainkar Lie algebras

Collects theorem statements from the foundational literature on Dani–Mainkar Lie algebras:

* Low-degree Betti numbers `b_0`, `b_1`, `b_2` (Pouseele–Tirao 2009; ABGGLP 2025, Thm. 26).
* Poincaré duality for unimodular (in particular nilpotent) Lie algebras.
* Symplectic criterion (Pouseele–Tirao 2009; Aldi–Bevins 2024, Thm. 13).
* Graph-isomorphism rigidity (Mainkar 2015; Aldi–Bevins 2024).
* Star graphs `S_n = K_{1,n}` (Armstrong–Cairns–Jessup 1997; ABGGLP 2025).
* Tirao's refined toral rank conjecture lower bound (Tirao 2000).
-/

@[expose] public section

universe u

namespace DaniMainkar

section Defs

/-- The star graph `S_n = K_{1,n}` on `Fin (n + 1)` with hub `0` adjacent to all leaves `i ≠ 0`.
Matches Armstrong–Cairns–Jessup (1997) and ABGGLP (2025) indexing (`|V| = n + 1`, `|E| = n`). -/
def starGraph (n : ℕ) : SimpleGraph (Fin (n + 1)) where
  Adj a b := (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ h2 h1) (fun ⟨h1, h2⟩ ↦ h2 h1)⟩

instance (n : ℕ) : DecidableRel (starGraph n).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable ((_ = 0 ∧ _ ≠ 0) ∨ (_ = 0 ∧ _ ≠ 0)))

/-- A system of distinct representatives (SDR) for the edge set of `G`: an injection choosing one
incident endpoint from each edge (Aldi–Bevins 2024, §3; equivalent to `|E(C)| ≤ |V(C)|` on each
connected component `C` for simple graphs). -/
def HasSystemOfDistinctReps {V : Type u} [LinearOrder V] (G : SimpleGraph V) : Prop :=
  ∃ f : OrderedEdge G → V, Function.Injective f ∧ ∀ e, f e = e.1.1 ∨ f e = e.1.2

/-- Existence of a symplectic form (closed non-degenerate 2-cochain) on `DaniMainkar k G`. -/
def HasSymplecticForm (k : Type u) [Field k] {V : Type u} [LinearOrder V]
    (G : SimpleGraph V) : Prop :=
  ∃ ω : LieModule.Cohomology.cochain k (DaniMainkar k G)
      (TrivialLieModule k (DaniMainkar k G) k) 2,
    LieModule.Cohomology.ceDifferential k (DaniMainkar k G)
      (TrivialLieModule k (DaniMainkar k G) k) 2 ω = 0 ∧
    ∀ x : DaniMainkar k G, (∀ y : DaniMainkar k G, ω ![x, y] = 0) → x = 0

end Defs

section Theorems

variable (k : Type u) [Field k] {V : Type u} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Degree-0 Betti number: `b_0(G) = 1` (Nomizu 1954; Aldi–Bevins 2024, Prop. 20). -/
theorem bettiNumber_zero : bettiNumber k G 0 = 1 := by
  -- Hint: `ceDifferential 0 = 0` for trivial coefficients and `cochain ... 0 ≃ₗ[k] k`.
  sorry

/-- Degree-1 Betti number: `b_1(G) = |V(G)|` (Pouseele–Tirao 2009; ABGGLP 2025, Thm. 26). -/
theorem bettiNumber_one : bettiNumber k G 1 = Fintype.card V := by
  -- Hint: `ker (d₁)` consists of 1-cochains vanishing on `[L(G), L(G)] = edgeSubmodule`.
  sorry

/-- Degree-2 Betti number formula (Pouseele–Tirao 2009; ABGGLP 2025, Thm. 26), cleared of
denominators:
`2 * b_2(G) + 2 * t_3(G) = |V| * (|V| - 1) + ∑ v, (deg v)^2`,
where `t_3(G) = (G.cliqueFinset 3).card` is the number of triangles in `G`. -/
theorem bettiNumber_two :
    2 * bettiNumber k G 2 + 2 * (G.cliqueFinset 3).card =
      Fintype.card V * (Fintype.card V - 1) + ∑ v : V, (G.degree v) ^ 2 := by
  -- Hint: compute `dim (ker d₂)` and `dim (range d₁) = |E|`, or sum essential `β_2(H)` over
  -- induced subgraphs of size `≤ 3` (`2K₁`, `P₂`, `P₃`, `K₃`).
  sorry

/-- Poincaré duality for finite-dimensional nilpotent (hence unimodular) Dani–Mainkar Lie
algebras: `b_p(G) = b_{d - p}(G)` where `d = |V| + |E|`. -/
theorem bettiNumber_poincare_duality (p : ℕ)
    (hp : p ≤ Fintype.card V + Fintype.card (OrderedEdge G)) :
    bettiNumber k G p =
      bettiNumber k G (Fintype.card V + Fintype.card (OrderedEdge G) - p) := by
  -- Hint: pair `p`-cochains and `(d - p)`-cochains via `scalarCup` into the top degree `d` and
  -- note `ceDifferential (d - 1) = 0` because every trace `tr (ad x)` vanishes.
  sorry

/-- Symplectic criterion for Dani–Mainkar Lie algebras (Pouseele–Tirao 2009; Aldi–Bevins 2024,
Thm. 13): `L(G)` is symplectic iff `|V| + |E|` is even and `G` admits a system of distinct
representatives (equivalently, `|E(C)| ≤ |V(C)|` on each connected component `C`). -/
theorem hasSymplecticForm_iff :
    HasSymplecticForm k G ↔
      Even (Fintype.card V + Fintype.card (OrderedEdge G)) ∧ HasSystemOfDistinctReps G := by
  -- Hint: (→) non-degeneracy forces even dimension and `HasSystemOfDistinctReps` via Hall's
  -- marriage theorem on closed 2-forms; (←) build `ω` pairing each edge `e` with `f e`.
  sorry

/-- Graph-isomorphism rigidity (Mainkar 2015; Aldi–Bevins 2024): over a field of characteristic
zero, two finite simple graphs are isomorphic iff their Dani–Mainkar Lie algebras are
isomorphic. -/
theorem iso_iff_lieEquiv [CharZero k] {W : Type u} [Fintype W] [LinearOrder W]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    Nonempty (G ≃g H) ↔ Nonempty (DaniMainkar k G ≃ₗ⁅k⁆ DaniMainkar k H) := by
  -- Hint: (→) `isoEquiv`; (←) analyze the 1-dimensional subspaces whose centralizer has
  -- maximal dimension (or use the `L_∞`-isomorphism argument of Aldi–Bevins 2024).
  sorry

/-- Totally disconnected graphs yield abelian Lie algebras: `b_p(n K₁) = choose n p`. -/
theorem bettiNumber_bot (p : ℕ) :
    bettiNumber k (⊥ : SimpleGraph V) p = Nat.choose (Fintype.card V) p := by
  -- Hint: all differentials vanish and `OrderedEdge (⊥ : SimpleGraph V)` is empty.
  sorry

/-- Explicit Betti numbers for star graphs `S_n = K_{1,n}` (Armstrong–Cairns–Jessup 1997;
ABGGLP 2025): `b_p(S_n) = choose (n + 1) ⌈p / 2⌉ * choose n ⌊p / 2⌋`. -/
theorem bettiNumber_starGraph (k₀ : Type) [Field k₀] (n p : ℕ) :
    bettiNumber k₀ (starGraph n) p =
      Nat.choose (n + 1) ((p + 1) / 2) * Nat.choose n (p / 2) := by
  -- Hint: apply the Dixmier sequence peeling a leaf (or use ABGGLP 2025 §4 on `S_n`).
  sorry

/-- Total cohomology dimension of star graphs (ABGGLP 2025): `b(S_n, 1) = 2 * choose (2n + 1) n`. -/
theorem totalBetti_starGraph (k₀ : Type) [Field k₀] (n : ℕ) (hn : 1 ≤ n) :
    (poincarePoly k₀ (starGraph n)).eval 1 = 2 * Nat.choose (2 * n + 1) n := by
  -- Hint: sum `bettiNumber_starGraph` over `p` and apply Vandermonde's identity.
  sorry

/-- Middle essential Betti number of star graphs (ABGGLP 2025):
`β_n(S_n) = choose n ⌊n / 2⌋ - 1` for `n > 0`. -/
theorem essentialBetti_starGraph_diag (k₀ : Type) [Field k₀] (n : ℕ) (hn : 0 < n) :
    essentialBetti k₀ (starGraph n) n = Nat.choose n (n / 2) - 1 := by
  -- Hint: analyze the `ℋ^{n, r}(S_n)` decomposition from ABGGLP 2025, Lem. 33.
  sorry

/-- Tirao's refined toral rank conjecture lower bound (Tirao 2000) specialized to a Dani–Mainkar
Lie algebra: `b(G, 1) ≥ 2^{|E| + ⌊(|V| + 1) / 2⌋}` when `G` has no isolated vertices. -/
theorem totalBetti_ge_tirao (hnoiso : ∀ v : V, 0 < G.degree v) :
    2 ^ (Fintype.card (OrderedEdge G) + (Fintype.card V + 1) / 2) ≤
      (poincarePoly k G).eval 1 := by
  -- Hint: with no isolated vertices, `center = edgeSubmodule` has dimension `|E|`, and its
  -- complement has dimension `|V|`.
  sorry

end Theorems

end DaniMainkar
