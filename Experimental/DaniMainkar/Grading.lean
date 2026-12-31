/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LieCohomology.DaniMainkar.Basic
public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.Basic

/-!
# Weight grading on Dani–Mainkar cochains

Assigning weight `1` to vertex duals and weight `2` to edge duals decomposes the scalar
Chevalley–Eilenberg complex of `DaniMainkar R G` into finite-dimensional weight subcomplexes
preserved by `ceDifferential`.

## Main definitions

* `DaniMainkar.genWeight`: weight `1` on vertices, weight `2` on edges.
* `DaniMainkar.subsetWeight`: total weight `|S ∩ V| + 2 |S ∩ E|` of a basis subset.
* `DaniMainkar.weightCochain`: weight-`w` submodule of `p`-cochains.
* `DaniMainkar.ceDifferential_mem_weightCochain`: `d` preserves weight `w`.
* `DaniMainkar.iSup_weightCochain_eq_top`: decomposition across weights `w`.
-/

@[expose] public section

universe u v

namespace DaniMainkar

section Grading

variable (R : Type u) [CommRing R] {V : Type v} [LinearOrder V] (G : SimpleGraph V)

/-- Weight of a basis element in `V ⊕ OrderedEdge G`: vertices have weight `1`, edges have
weight `2`. -/
def genWeight : V ⊕ OrderedEdge G → ℕ
  | Sum.inl _ => 1
  | Sum.inr _ => 2

/-- Weight of a subset `S` of basis indices: `|S ∩ V| + 2 |S ∩ E|`. -/
def subsetWeight (S : Finset (V ⊕ OrderedEdge G)) : ℕ :=
  S.sum (genWeight G)

/-- The weight-`w` submodule of degree-`p` scalar cochains on `DaniMainkar R G`:
cochains that vanish on any `p`-tuple of basis elements whose weights do not sum to `w`. -/
def weightCochain [DecidableEq V] (p w : ℕ) :
    Submodule R (LieModule.Cohomology.cochain R (DaniMainkar R G)
      (TrivialLieModule R (DaniMainkar R G) R) p) where
  carrier := {α | ∀ f : Fin p → V ⊕ OrderedEdge G,
    (∑ i : Fin p, genWeight G (f i)) ≠ w →
    α (fun i ↦ match f i with
      | Sum.inl a => vertGen R G a
      | Sum.inr e => edgeGen R G e) = 0}
  add_mem' := by sorry
  zero_mem' := by sorry
  smul_mem' := by sorry

/-- The Chevalley–Eilenberg differential preserves weight `w`. -/
theorem ceDifferential_mem_weightCochain [DecidableEq V] (p w : ℕ)
    {α : LieModule.Cohomology.cochain R (DaniMainkar R G)
      (TrivialLieModule R (DaniMainkar R G) R) p}
    (hα : α ∈ weightCochain R G p w) :
    LieModule.Cohomology.ceDifferential R (DaniMainkar R G)
      (TrivialLieModule R (DaniMainkar R G) R) p α ∈
      weightCochain R G (p + 1) w := by
  -- Hint: the bracket of two weight-`1` vertex generators has weight `2`, matching `1 + 1 = 2`,
  -- and all other brackets of basis elements vanish!
  sorry

/-- For fixed degree `p`, every scalar cochain decomposes as a direct sum over weights `w`
(in fact `p ≤ w ≤ 2 * p`). -/
theorem iSup_weightCochain_eq_top [Fintype V] [DecidableRel G.Adj] (p : ℕ) :
    ⨆ w : ℕ, weightCochain R G p w = ⊤ := by
  -- Hint: express any `α` as a finite sum over `Finset.powersetCard p univ` (or project onto
  -- each weight component `w` by zeroing out tuples of weight `≠ w`).
  sorry

end Grading

end DaniMainkar
