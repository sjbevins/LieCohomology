/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Dani–Mainkar 2-step nilpotent Lie algebras

Given a commutative ring `R`, a linearly ordered vertex type `V`, and a simple graph
`G : SimpleGraph V`, the Dani–Mainkar 2-step nilpotent Lie algebra `DaniMainkar R G` has
underlying `R`-module `(V → R) × (OrderedEdge G → R)` and bracket supported solely on edges:

`⁅x, y⁆.vert = 0`,
`⁅x, y⁆.edge e = x.vert e.1.1 * y.vert e.1.2 - x.vert e.1.2 * y.vert e.1.1`.

## Main definitions

* `DaniMainkar.OrderedEdge`: canonically oriented edges
  `{ p : V × V // p.1 < p.2 ∧ G.Adj p.1 p.2 }`.
* `DaniMainkar`: the Dani–Mainkar Lie algebra over `R` attached to `G`.
* `DaniMainkar.vertGen`, `DaniMainkar.edgeGen`: canonical vertex and edge generators.
* `DaniMainkar.basis`: the `R`-basis indexed by `V ⊕ OrderedEdge G`.
* `DaniMainkar.isoEquiv`: graph isomorphisms induce Lie algebra isomorphisms.
* `DaniMainkar.lift`: universal property of `DaniMainkar R G`.
-/

@[expose] public section

universe u v w

/-- A canonically oriented edge of a simple graph `G` on a linearly ordered vertex type `V`. -/
abbrev DaniMainkar.OrderedEdge {V : Type v} [LinearOrder V] (G : SimpleGraph V) : Type v :=
  { p : V × V // p.1 < p.2 ∧ G.Adj p.1 p.2 }

/-- The Dani–Mainkar 2-step nilpotent Lie algebra over `R` attached to a simple graph `G`. -/
@[ext]
structure DaniMainkar (R : Type u) {V : Type v} [LinearOrder V] (G : SimpleGraph V) :
    Type (max u v) where
  /-- Coordinate on vertices. -/
  vert : V → R
  /-- Coordinate on canonically oriented edges. -/
  edge : DaniMainkar.OrderedEdge G → R

namespace DaniMainkar

section Module

variable {R : Type u} [CommRing R] {V : Type v} [LinearOrder V] {G : SimpleGraph V}

instance : Zero (DaniMainkar R G) := ⟨⟨0, 0⟩⟩
instance : Add (DaniMainkar R G) := ⟨fun x y ↦ ⟨x.vert + y.vert, x.edge + y.edge⟩⟩
instance : Neg (DaniMainkar R G) := ⟨fun x ↦ ⟨-x.vert, -x.edge⟩⟩
instance : Sub (DaniMainkar R G) := ⟨fun x y ↦ ⟨x.vert - y.vert, x.edge - y.edge⟩⟩
instance : SMul R (DaniMainkar R G) := ⟨fun r x ↦ ⟨r • x.vert, r • x.edge⟩⟩
instance : SMul ℕ (DaniMainkar R G) := ⟨fun n x ↦ ⟨n • x.vert, n • x.edge⟩⟩
instance : SMul ℤ (DaniMainkar R G) := ⟨fun z x ↦ ⟨z • x.vert, z • x.edge⟩⟩

@[simp] lemma zero_vert : (0 : DaniMainkar R G).vert = 0 := rfl
@[simp] lemma zero_edge : (0 : DaniMainkar R G).edge = 0 := rfl
@[simp] lemma add_vert (x y : DaniMainkar R G) : (x + y).vert = x.vert + y.vert := rfl
@[simp] lemma add_edge (x y : DaniMainkar R G) : (x + y).edge = x.edge + y.edge := rfl
@[simp] lemma neg_vert (x : DaniMainkar R G) : (-x).vert = -x.vert := rfl
@[simp] lemma neg_edge (x : DaniMainkar R G) : (-x).edge = -x.edge := rfl
@[simp] lemma sub_vert (x y : DaniMainkar R G) : (x - y).vert = x.vert - y.vert := rfl
@[simp] lemma sub_edge (x y : DaniMainkar R G) : (x - y).edge = x.edge - y.edge := rfl
@[simp] lemma smul_vert (r : R) (x : DaniMainkar R G) : (r • x).vert = r • x.vert := rfl
@[simp] lemma smul_edge (r : R) (x : DaniMainkar R G) : (r • x).edge = r • x.edge := rfl
@[simp] lemma nsmul_vert (n : ℕ) (x : DaniMainkar R G) : (n • x).vert = n • x.vert := rfl
@[simp] lemma nsmul_edge (n : ℕ) (x : DaniMainkar R G) : (n • x).edge = n • x.edge := rfl
@[simp] lemma zsmul_vert (z : ℤ) (x : DaniMainkar R G) : (z • x).vert = z • x.vert := rfl
@[simp] lemma zsmul_edge (z : ℤ) (x : DaniMainkar R G) : (z • x).edge = z • x.edge := rfl

instance : AddCommGroup (DaniMainkar R G) :=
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

instance : Module R (DaniMainkar R G) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

instance : Bracket (DaniMainkar R G) (DaniMainkar R G) where
  bracket x y :=
    ⟨0, fun e ↦ x.vert e.1.1 * y.vert e.1.2 - x.vert e.1.2 * y.vert e.1.1⟩

@[simp]
lemma bracket_vert (x y : DaniMainkar R G) : ⁅x, y⁆.vert = 0 := rfl

@[simp]
lemma bracket_edge (x y : DaniMainkar R G) (e : OrderedEdge G) :
    ⁅x, y⁆.edge e = x.vert e.1.1 * y.vert e.1.2 - x.vert e.1.2 * y.vert e.1.1 := rfl

/-- `DaniMainkar R G` is a Lie ring. -/
instance : LieRing (DaniMainkar R G) where
  add_lie x y z := by
    -- Hint: `ext <;> simp; ring`
    sorry
  lie_add x y z := by
    -- Hint: `ext <;> simp; ring`
    sorry
  lie_self x := by
    -- Hint: `ext <;> simp`
    sorry
  leibniz_lie x y z := by
    -- Hint: every triple bracket vanishes because `bracket_vert = 0`.
    sorry

/-- `DaniMainkar R G` is an `R`-Lie algebra. -/
instance : LieAlgebra R (DaniMainkar R G) where
  lie_smul r x y := by
    -- Hint: `ext <;> simp; ring`
    sorry

/-- Every triple bracket vanishes identically in `DaniMainkar R G`. -/
@[simp]
lemma bracket_bracket_eq_zero (x y z : DaniMainkar R G) : ⁅x, ⁅y, z⁆⁆ = 0 := by
  -- Hint: `ext <;> simp`
  sorry

/-- The second term of the lower central series of `DaniMainkar R G` is trivial. -/
theorem lowerCentralSeries_two_eq_bot :
    LieModule.lowerCentralSeries R (DaniMainkar R G) (DaniMainkar R G) 2 = ⊥ := by
  -- Hint: unfold `lowerCentralSeries`, `LieSubmodule.lcs_succ`, `lcs_zero`, and use
  -- `LieSubmodule.lie_le_iff` together with `bracket_bracket_eq_zero`.
  sorry

/-- `DaniMainkar R G` is nilpotent (of step at most 2). -/
instance isNilpotent : LieRing.IsNilpotent (DaniMainkar R G) := by
  -- Hint: `LieModule.IsNilpotent.mk_int` with `k := 2`, using `lowerCentralSeries_two_eq_bot`
  -- specialized to `R := ℤ` (note `DaniMainkar R G` is a `ℤ`-Lie algebra).
  sorry

/-- The vertex-supported submodule (grading weight `1`). -/
def vertSubmodule (R : Type u) [CommRing R] {V : Type v} [LinearOrder V] (G : SimpleGraph V) :
    Submodule R (DaniMainkar R G) where
  carrier := {x | x.edge = 0}
  add_mem' {a b} ha hb := by change a.edge + b.edge = 0; rw [ha, hb, add_zero]
  zero_mem' := rfl
  smul_mem' r x hx := by change r • x.edge = 0; rw [hx, smul_zero]

/-- The edge-supported submodule (grading weight `2`, contained in the center). -/
def edgeSubmodule (R : Type u) [CommRing R] {V : Type v} [LinearOrder V] (G : SimpleGraph V) :
    Submodule R (DaniMainkar R G) where
  carrier := {x | x.vert = 0}
  add_mem' {a b} ha hb := by change a.vert + b.vert = 0; rw [ha, hb, add_zero]
  zero_mem' := rfl
  smul_mem' r x hx := by change r • x.vert = 0; rw [hx, smul_zero]

/-- Brackets map weight `1 × 1` into weight `2`. -/
lemma bracket_mem_edgeSubmodule (x y : DaniMainkar R G) :
    ⁅x, y⁆ ∈ edgeSubmodule R G := by
  -- Hint: `rfl` or `exact bracket_vert x y`.
  sorry

/-- Every edge-supported element lies in the center of `DaniMainkar R G`. -/
lemma edgeSubmodule_le_center :
    edgeSubmodule R G ≤ (LieAlgebra.center R (DaniMainkar R G)).toSubmodule := by
  -- Hint: use `LieModule.mem_maxTrivSubmodule` and `ext <;> simp [hx]`.
  sorry

end Module

section GeneratorsAndBasis

variable (R : Type u) [CommRing R] {V : Type v} [LinearOrder V] (G : SimpleGraph V)

/-- The basis generator corresponding to a vertex `a : V`. -/
def vertGen [DecidableEq V] (a : V) : DaniMainkar R G where
  vert := Pi.single a 1
  edge := 0

/-- The basis generator corresponding to an ordered edge `e : OrderedEdge G`. -/
def edgeGen [DecidableEq V] (e : OrderedEdge G) : DaniMainkar R G where
  vert := 0
  edge := Pi.single e 1

/-- Bracket of two vertex generators `vertGen a` and `vertGen b`. -/
lemma bracket_vertGen [DecidableEq V] [DecidableRel G.Adj] (a b : V) :
    ⁅vertGen R G a, vertGen R G b⁆ =
      if h : a < b ∧ G.Adj a b then edgeGen R G ⟨(a, b), h⟩
      else if h' : b < a ∧ G.Adj b a then -edgeGen R G ⟨(b, a), h'⟩
      else 0 := by
  -- Hint: `ext`, split cases on `a < b`, `b < a`, `G.Adj`, and use `Pi.single_apply`.
  sorry

/-- The canonical `R`-basis of `DaniMainkar R G` indexed by `V ⊕ OrderedEdge G`. -/
noncomputable def basis [Fintype V] [DecidableRel G.Adj] :
    Module.Basis (V ⊕ OrderedEdge G) R (DaniMainkar R G) := by
  -- Hint: construct a `LinearEquiv` `DaniMainkar R G ≃ₗ[R] (V ⊕ OrderedEdge G →₀ R)` via
  -- `Finsupp.equivFunOnFinite` (since `V` and `OrderedEdge G` are `Fintype`), then call
  -- `Module.Basis.ofEquivFun` or `Module.Basis.ofRepr`.
  sorry

end GeneratorsAndBasis

section Functoriality

variable {R : Type u} [CommRing R] {V : Type v} {W : Type w}
  [LinearOrder V] [LinearOrder W] {G : SimpleGraph V} {H : SimpleGraph W}

/-- Graph isomorphisms induce Lie algebra isomorphisms between Dani–Mainkar Lie algebras,
introducing a sign `-1` on any edge whose orientation is reversed by `φ`. -/
def isoEquiv (φ : G ≃g H) : DaniMainkar R G ≃ₗ⁅R⁆ DaniMainkar R H := by
  -- Hint: on vertices send `x.vert` to `fun w ↦ x.vert (φ.symm w)`.
  -- On an edge `e' = (w₁, w₂)` of `H`, compare `φ.symm w₁` and `φ.symm w₂`:
  -- if `φ.symm w₁ < φ.symm w₂`, take `x.edge ⟨(φ.symm w₁, φ.symm w₂), ...⟩`;
  -- else negate `x.edge ⟨(φ.symm w₂, φ.symm w₁), ...⟩`.
  sorry

/-- Universal property: a Lie algebra homomorphism `DaniMainkar R G →ₗ⁅R⁆ L` is uniquely
determined by images of vertices whose non-adjacent pairs commute and whose adjacent pairs
have central brackets. -/
def lift {L : Type w} [LieRing L] [LieAlgebra R L] [Fintype V] [DecidableRel G.Adj]
    (f : V → L)
    (hnonadj : ∀ a b : V, ¬G.Adj a b → ⁅f a, f b⁆ = 0)
    (hcentral : ∀ (e : OrderedEdge G) (z : L), ⁅z, ⁅f e.1.1, f e.1.2⁆⁆ = 0) :
    DaniMainkar R G →ₗ⁅R⁆ L := by
  -- Hint: send `x` to `∑ a, x.vert a • f a + ∑ e, x.edge e • ⁅f e.1.1, f e.1.2⁆`.
  -- Check `map_lie'` using `hnonadj` and `hcentral`.
  sorry

end Functoriality

end DaniMainkar
