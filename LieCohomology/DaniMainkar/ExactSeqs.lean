/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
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
  lie_mem {_ _} _ := congrFun (bracket_vert _ _) v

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
def edgeCentralIdeal (e : OrderedEdge G) : LieIdeal R (DaniMainkar R G) where
  carrier := {x | x.vert = 0 ∧ ∀ e' : OrderedEdge G, e' ≠ e → x.edge e' = 0}
  add_mem' {a b} ha hb :=
    ⟨by change a.vert + b.vert = 0; rw [ha.1, hb.1, add_zero],
     fun e' hne ↦ by change a.edge e' + b.edge e' = 0; rw [ha.2 e' hne, hb.2 e' hne, add_zero]⟩
  zero_mem' := ⟨rfl, fun _ _ ↦ rfl⟩
  smul_mem' r x hx :=
    ⟨by change r • x.vert = 0; rw [hx.1, smul_zero],
     fun e' hne ↦ by change r • x.edge e' = 0; rw [hx.2 e' hne, smul_zero]⟩
  lie_mem {x y} hy := by
    refine ⟨bracket_vert x y, fun e' _ ↦ ?_⟩
    simp [bracket_edge, hy.1]

/-- Canonical `CentralLineSplitting` of `edgeCentralIdeal R G e` with `z = edgeGen R G e`. -/
def edgeCentralSplitting [DecidableEq V] (e : OrderedEdge G) :
    LieModule.Cohomology.CentralLineSplitting (edgeCentralIdeal R G e) where
  z := edgeGen R G e
  z_mem_center := edgeSubmodule_le_center (edgeGen_vert R G e)
  ψ :=
    { toFun := fun x ↦ x.edge e
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  ψ_z := by simp [edgeGen]
  ideal_eq_span := by
    ext x
    simp only [LieSubmodule.mem_toSubmodule, Submodule.mem_span_singleton]
    constructor
    · intro hx
      refine ⟨x.edge e, ?_⟩
      ext i
      · simp [edgeGen, hx.1]
      · by_cases hi : i = e
        · subst hi; simp [edgeGen]
        · simp [edgeGen, Pi.single_eq_of_ne hi, hx.2 i hi]
    · rintro ⟨r, rfl⟩
      exact ⟨by ext i; simp [edgeGen], fun e' hne ↦ by simp [edgeGen, Pi.single_eq_of_ne hne]⟩

/-- The canonical quotient Lie homomorphism dropping the single edge generator `e`. -/
def edgeDeleteHom (e : OrderedEdge G) :
    DaniMainkar R G →ₗ⁅R⁆ DaniMainkar R (G.deleteEdges {s(e.val.1, e.val.2)}) where
  toFun x := ⟨x.vert, fun e' ↦ x.edge ⟨e'.val, e'.property.1, e'.property.2.1⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

/-- Quotienting by `edgeCentralIdeal R G e` produces the edge-deleted algebra
`DaniMainkar R (G.deleteEdges {s(e.val.1, e.val.2)})`. -/
noncomputable def quotEdgeEquiv [DecidableEq V] (e : OrderedEdge G) :
    (DaniMainkar R G ⧸ edgeCentralIdeal R G e) ≃ₗ⁅R⁆
      DaniMainkar R (G.deleteEdges {s(e.val.1, e.val.2)}) := by
  let φ := edgeDeleteHom R G e
  have hker : edgeCentralIdeal R G e = φ.ker := by
    ext x
    simp only [LieHom.mem_ker]
    constructor
    · intro hx
      ext i
      · exact congrFun hx.1 i
      · apply hx.2
        intro heq
        have hmem : (SimpleGraph.fromEdgeSet {s(e.val.1, e.val.2)}).Adj i.val.1 i.val.2 := by
          rw [SimpleGraph.fromEdgeSet_adj]
          refine ⟨Set.mem_singleton_iff.mpr ?_, ne_of_lt i.property.1⟩
          exact congrArg (fun e₀ : OrderedEdge G ↦ s(e₀.val.1, e₀.val.2)) heq
        exact i.property.2.2 hmem
    · intro hx
      refine ⟨by ext i; exact congrArg (fun y ↦ y.vert i) hx, fun e' hne ↦ ?_⟩
      have hnotmem : ¬(SimpleGraph.fromEdgeSet {s(e.val.1, e.val.2)}).Adj e'.val.1 e'.val.2 := by
        rw [SimpleGraph.fromEdgeSet_adj]
        rintro ⟨hmem, _⟩
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
        rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hne (Subtype.ext (Prod.ext h1 h2))
        · exact lt_asymm e'.property.1 (by rw [h1, h2]; exact e.property.1)
      exact congrArg (fun y ↦ y.edge ⟨e'.val, e'.property.1, ⟨e'.property.2, hnotmem⟩⟩) hx
  have hsurj : Function.Surjective φ := fun y ↦ by
    refine ⟨⟨y.vert, fun e₁ ↦
      if h : e₁ = e then 0
      else y.edge ⟨e₁.val, e₁.property.1, ⟨e₁.property.2, by
        rw [SimpleGraph.fromEdgeSet_adj]
        rintro ⟨hmem, _⟩
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
        rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h (Subtype.ext (Prod.ext h1 h2))
        · exact lt_asymm e₁.property.1 (by rw [h1, h2]; exact e.property.1)⟩⟩⟩, ?_⟩
    ext i
    · rfl
    · have hne : (⟨i.val, i.property.1, i.property.2.1⟩ : OrderedEdge G) ≠ e := fun heq ↦ by
        apply i.property.2.2
        rw [SimpleGraph.fromEdgeSet_adj]
        exact ⟨Set.mem_singleton_iff.mpr
          (congrArg (fun e₀ : OrderedEdge G ↦ s(e₀.val.1, e₀.val.2)) heq), ne_of_lt i.property.1⟩
      exact dite_eq_right hne
  have heq_range : φ.range = ⊤ := eq_top_iff.mpr fun y _ ↦ hsurj y
  exact (show (DaniMainkar R G ⧸ edgeCentralIdeal R G e) ≃ₗ⁅R⁆ (DaniMainkar R G ⧸ φ.ker) by
    rw [hker]; exact LieEquiv.refl).trans
    (φ.quotKerEquivRange.trans (heq_range ▸ LieSubalgebra.topEquiv))

end Specializations

end DaniMainkar
