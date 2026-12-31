/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LieCohomology.DaniMainkar.Basic
public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.Dixmier
public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.Gysin
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Vertex-deletion (Dixmier) and edge-deletion (Gysin) specializations for Dani–Mainkar algebras

Deleting a vertex `v` from `G` yields a codimension-1 ideal `vertexDeletedIdeal R G v` with a
canonical `CodimOneSplitting` for the Dixmier exact sequence. Deleting an edge `e` yields a
1-dimensional central ideal `edgeCentralIdeal R G e` with a canonical `CentralLineSplitting` for
the Gysin exact sequence, and quotienting by it recovers `DaniMainkar R (G.deleteEdges ...)`.
-/

@[expose] public section

universe u v

namespace DaniMainkar

section Specializations

variable (R : Type u) [CommRing R] {V : Type v} [LinearOrder V] (G : SimpleGraph V)

/-- The codimension-1 ideal obtained by deleting vertex `v`: `{ x | x.vert v = 0 }`. -/
def vertexDeletedIdeal (v : V) : LieIdeal R (DaniMainkar R G) where
  carrier := {x | x.vert v = 0}
  add_mem' {a b} ha hb := by change a.vert v + b.vert v = 0; rw [ha, hb, add_zero]
  zero_mem' := rfl
  smul_mem' r x hx := by change r * x.vert v = 0; rw [hx, mul_zero]
  lie_mem := by
    -- Hint: `bracket_vert` is always `0`!
    sorry

/-- Canonical `CodimOneSplitting` of `vertexDeletedIdeal R G v` with `X = vertGen R G v`. -/
def vertexDeletedSplitting [DecidableEq V] (v : V) :
    LieModule.Cohomology.CodimOneSplitting (vertexDeletedIdeal R G v) where
  X := vertGen R G v
  φ :=
    { toFun := fun x ↦ x.vert v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  φ_X := by simp [vertGen]
  ker_φ := by ext x; rfl

/-- The 1-dimensional central ideal spanned by a single edge generator `edgeGen R G e`. -/
def edgeCentralIdeal [DecidableEq V] (e : OrderedEdge G) : LieIdeal R (DaniMainkar R G) where
  carrier := {x | x.vert = 0 ∧ ∀ e' : OrderedEdge G, e' ≠ e → x.edge e' = 0}
  add_mem' := by sorry
  zero_mem' := by sorry
  smul_mem' := by sorry
  lie_mem := by
    -- Hint: `edgeCentralIdeal ≤ center`; `y ∈ edgeCentralIdeal` gives `y.vert = 0`, so
    -- `⁅x, y⁆ = 0`!
    sorry

/-- Canonical `CentralLineSplitting` of `edgeCentralIdeal R G e` with `z = edgeGen R G e`. -/
def edgeCentralSplitting [DecidableEq V] (e : OrderedEdge G) :
    LieModule.Cohomology.CentralLineSplitting (edgeCentralIdeal R G e) where
  z := edgeGen R G e
  z_mem_center := by
    -- Hint: use `edgeSubmodule_le_center`.
    sorry
  ψ :=
    { toFun := fun x ↦ x.edge e
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  ψ_z := by simp [edgeGen]
  ideal_eq_span := by
    -- Hint: show `x ∈ edgeCentralIdeal ↔ x = x.edge e • edgeGen R G e`.
    sorry

/-- Quotienting by `edgeCentralIdeal R G e` produces the edge-deleted algebra
`DaniMainkar R (G.deleteEdges {s(e.1.1, e.1.2)})`. -/
def quotEdgeEquiv [DecidableEq V] (e : OrderedEdge G) :
    (DaniMainkar R G ⧸ edgeCentralIdeal R G e) ≃ₗ⁅R⁆
      DaniMainkar R (G.deleteEdges {s(e.1.1, e.1.2)}) := by
  -- Hint: use `LieHom.quotKerEquivRange` on the obvious projection map dropping edge `e`.
  sorry

end Specializations

end DaniMainkar
