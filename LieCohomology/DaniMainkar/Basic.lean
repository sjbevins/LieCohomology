/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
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
    ⟨0, fun e ↦ x.vert e.val.1 * y.vert e.val.2 - x.vert e.val.2 * y.vert e.val.1⟩

@[simp]
lemma bracket_vert (x y : DaniMainkar R G) : ⁅x, y⁆.vert = 0 := rfl

@[simp]
lemma bracket_edge (x y : DaniMainkar R G) (e : OrderedEdge G) :
    ⁅x, y⁆.edge e = x.vert e.val.1 * y.vert e.val.2 - x.vert e.val.2 * y.vert e.val.1 := rfl

/-- `DaniMainkar R G` is a Lie ring. -/
instance : LieRing (DaniMainkar R G) where
  add_lie _ _ _ := by ext <;> simp; ring
  lie_add _ _ _ := by ext <;> simp; ring
  lie_self _ := by ext <;> simp [mul_comm]
  leibniz_lie _ _ _ := by ext <;> simp

/-- `DaniMainkar R G` is an `R`-Lie algebra. -/
instance : LieAlgebra R (DaniMainkar R G) where
  lie_smul _ _ _ := by ext <;> simp; ring

/-- Every triple bracket vanishes identically in `DaniMainkar R G`. -/
@[simp]
lemma bracket_bracket_eq_zero (x y z : DaniMainkar R G) : ⁅x, ⁅y, z⁆⁆ = 0 := by
  ext <;> simp

/-- The second term of the lower central series of `DaniMainkar R G` is trivial. -/
theorem lowerCentralSeries_two_eq_bot :
    LieModule.lowerCentralSeries R (DaniMainkar R G) (DaniMainkar R G) 2 = ⊥ := by
  have hedge : LieModule.lowerCentralSeries R (DaniMainkar R G) (DaniMainkar R G) 1 ≤
      ({ carrier := {x : DaniMainkar R G | x.vert = 0}
         add_mem' := fun {a b} ha hb ↦ by change a.vert + b.vert = 0; rw [ha, hb, add_zero]
         zero_mem' := rfl
         smul_mem' := fun r x hx ↦ by change r • x.vert = 0; rw [hx, smul_zero]
         lie_mem := fun {x m} _ ↦ bracket_vert x m } :
        LieSubmodule R (DaniMainkar R G) (DaniMainkar R G)) := by
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
      LieSubmodule.lie_le_iff]
    intro x _ y _
    exact bracket_vert x y
  rw [eq_bot_iff, LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
  intro x _ y hy
  have hyv : y.vert = 0 := hedge hy
  ext <;> simp [hyv]

/-- `DaniMainkar R G` is nilpotent (of step at most 2). -/
instance isNilpotent : LieRing.IsNilpotent (DaniMainkar R G) :=
  (LieModule.isNilpotent_iff R (DaniMainkar R G) (DaniMainkar R G)).mpr
    ⟨2, lowerCentralSeries_two_eq_bot (R := R) (G := G)⟩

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
    ⁅x, y⁆ ∈ edgeSubmodule R G :=
  bracket_vert x y

/-- Every edge-supported element lies in the center of `DaniMainkar R G`. -/
lemma edgeSubmodule_le_center :
    edgeSubmodule R G ≤ (LieAlgebra.center R (DaniMainkar R G)).toSubmodule := by
  intro y hy
  rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule]
  intro x
  have hyv : y.vert = 0 := hy
  ext <;> simp [hyv]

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

@[simp] lemma vertGen_vert [DecidableEq V] (a : V) : (vertGen R G a).vert = Pi.single a 1 := rfl
@[simp] lemma vertGen_edge [DecidableEq V] (a : V) : (vertGen R G a).edge = 0 := rfl
@[simp] lemma edgeGen_vert [DecidableEq V] (e : OrderedEdge G) : (edgeGen R G e).vert = 0 := rfl
@[simp] lemma edgeGen_edge [DecidableEq V] (e : OrderedEdge G) :
    (edgeGen R G e).edge = Pi.single e 1 := rfl

@[simp] lemma bracket_edgeGen_left [DecidableEq V] (e : OrderedEdge G) (y : DaniMainkar R G) :
    ⁅edgeGen R G e, y⁆ = 0 := by
  ext <;> simp

@[simp] lemma bracket_edgeGen_right [DecidableEq V] (x : DaniMainkar R G) (e : OrderedEdge G) :
    ⁅x, edgeGen R G e⁆ = 0 := by
  ext <;> simp

/-- Bracket of two vertex generators `vertGen a` and `vertGen b`. -/
lemma bracket_vertGen [DecidableEq V] [DecidableRel G.Adj] (a b : V) :
    ⁅vertGen R G a, vertGen R G b⁆ =
      if h : a < b ∧ G.Adj a b then edgeGen R G ⟨(a, b), h⟩
      else if h' : b < a ∧ G.Adj b a then -edgeGen R G ⟨(b, a), h'⟩
      else 0 := by
  ext i
  · split_ifs <;> simp
  · by_cases h : a < b ∧ G.Adj a b
    · rw [dite_eq_left h]
      simp only [bracket_edge, vertGen_vert, edgeGen_edge, Pi.single_apply]
      by_cases hi : i = ⟨(a, b), h⟩
      · subst hi
        simp only [↓reduceIte, ne_of_gt h.1, ne_of_lt h.1]
        ring
      · simp only [hi, ↓reduceIte]
        have hne : ¬(i.val.1 = a ∧ i.val.2 = b) := fun ⟨h1, h2⟩ ↦
          hi (Subtype.ext (Prod.ext h1 h2))
        have hne' : ¬(i.val.1 = b ∧ i.val.2 = a) := fun ⟨h1, h2⟩ ↦
          lt_asymm i.property.1 (by rw [h1, h2]; exact h.1)
        by_cases h1 : i.val.1 = a
        · have h2 : i.val.2 ≠ b := fun hb ↦ hne ⟨h1, hb⟩
          have ha' : i.val.2 ≠ a := ne_of_gt (h1 ▸ i.property.1)
          simp [h1, h2, ha', ne_of_lt h.1]
        · by_cases h2 : i.val.2 = a
          · have h3 : i.val.1 ≠ b := fun hb ↦ hne' ⟨hb, h2⟩
            simp [h1, h2, h3]
          · simp [h1, h2]
    · by_cases h' : b < a ∧ G.Adj b a
      · rw [dite_eq_right h, dite_eq_left h']
        simp only [bracket_edge, vertGen_vert, neg_edge, edgeGen_edge, Pi.neg_apply,
          Pi.single_apply]
        by_cases hi : i = ⟨(b, a), h'⟩
        · subst hi
          simp only [↓reduceIte, ne_of_lt h'.1, ne_of_gt h'.1]
          ring
        · simp only [hi, ↓reduceIte, neg_zero]
          have hne : ¬(i.val.1 = b ∧ i.val.2 = a) := fun ⟨h1, h2⟩ ↦
            hi (Subtype.ext (Prod.ext h1 h2))
          have hne' : ¬(i.val.1 = a ∧ i.val.2 = b) := fun ⟨h1, h2⟩ ↦
            lt_asymm i.property.1 (by rw [h1, h2]; exact h'.1)
          by_cases h1 : i.val.1 = b
          · have h2 : i.val.2 ≠ a := fun ha ↦ hne ⟨h1, ha⟩
            have hb' : i.val.2 ≠ b := ne_of_gt (h1 ▸ i.property.1)
            simp [h1, h2, hb', ne_of_lt h'.1]
          · by_cases h2 : i.val.2 = b
            · have h3 : i.val.1 ≠ a := fun ha ↦ hne' ⟨ha, h2⟩
              simp [h1, h2, h3]
            · simp [h1, h2]
      · rw [dite_eq_right h, dite_eq_right h']
        simp only [bracket_edge, vertGen_vert, zero_edge, Pi.zero_apply, Pi.single_apply]
        have h1 : ¬(i.val.1 = a ∧ i.val.2 = b) := fun ⟨ha, hb⟩ ↦
          h ⟨by rw [← ha, ← hb]; exact i.property.1, by rw [← ha, ← hb]; exact i.property.2⟩
        have h2 : ¬(i.val.1 = b ∧ i.val.2 = a) := fun ⟨hb, ha⟩ ↦
          h' ⟨by rw [← hb, ← ha]; exact i.property.1, by rw [← hb, ← ha]; exact i.property.2⟩
        by_cases ha : i.val.1 = a
        · have hb : i.val.2 ≠ b := fun h'b ↦ h1 ⟨ha, h'b⟩
          have ha' : i.val.2 ≠ a := ne_of_gt (ha ▸ i.property.1)
          simp [ha, hb, ha']
        · by_cases hb : i.val.2 = a
          · have hb' : i.val.1 ≠ b := fun h'b ↦ h2 ⟨h'b, hb⟩
            simp [ha, hb, hb']
          · simp [ha, hb]

/-- Linear equivalence identifying `DaniMainkar R G` with coordinate functions on
`V ⊕ OrderedEdge G`. -/
def equivFun : DaniMainkar R G ≃ₗ[R] (V ⊕ OrderedEdge G → R) where
  toFun x := Sum.elim x.vert x.edge
  invFun f := ⟨f ∘ Sum.inl, f ∘ Sum.inr⟩
  left_inv x := by ext <;> rfl
  right_inv f := by ext i; cases i <;> rfl
  map_add' x y := by ext i; cases i <;> rfl
  map_smul' r x := by ext i; cases i <;> rfl

/-- The canonical `R`-basis of `DaniMainkar R G` indexed by `V ⊕ OrderedEdge G`. -/
noncomputable def basis [Fintype V] :
    Module.Basis (V ⊕ OrderedEdge G) R (DaniMainkar R G) :=
  Module.Basis.ofEquivFun (equivFun R G)

@[simp]
lemma basis_repr_inl [Fintype V] (x : DaniMainkar R G) (a : V) :
    (basis R G).repr x (Sum.inl a) = x.vert a :=
  rfl

@[simp]
lemma basis_repr_inr [Fintype V] (x : DaniMainkar R G) (e : OrderedEdge G) :
    (basis R G).repr x (Sum.inr e) = x.edge e :=
  rfl

@[simp]
lemma basis_inl [Fintype V] (a : V) :
    basis R G (Sum.inl a) = vertGen R G a := by
  ext i <;> simp [basis, equivFun, vertGen, Pi.single_apply]

@[simp]
lemma basis_inr [Fintype V] (e : OrderedEdge G) :
    basis R G (Sum.inr e) = edgeGen R G e := by
  ext i <;> simp [basis, equivFun, edgeGen, Pi.single_apply]

end GeneratorsAndBasis

section Functoriality

variable {R : Type u} [CommRing R] {V : Type v} {W : Type w}
  [LinearOrder V] [LinearOrder W] {G : SimpleGraph V} {H : SimpleGraph W}

/-- Helper transporting edge coordinates along a graph isomorphism `φ : G ≃g H`,
with sign `-1` when `φ.symm` reverses the vertex order of an edge. -/
def mapEdge (φ : G ≃g H) (x : OrderedEdge G → R) (e : OrderedEdge H) : R :=
  if h : φ.symm e.val.1 < φ.symm e.val.2 then
    x ⟨(φ.symm e.val.1, φ.symm e.val.2), h, φ.symm.map_adj_iff.mpr e.property.2⟩
  else
    -x ⟨(φ.symm e.val.2, φ.symm e.val.1),
      lt_of_le_of_ne (not_lt.mp h) (fun heq ↦
        ne_of_lt e.property.1 (by simpa using congrArg φ heq.symm)),
      φ.symm.map_adj_iff.mpr e.property.2.symm⟩

private lemma mapEdge_comp_symm (φ : G ≃g H) (x : OrderedEdge G → R) :
    mapEdge φ.symm (mapEdge φ x) = x := by
  funext e
  dsimp [mapEdge]
  by_cases h : φ e.val.1 < φ e.val.2
  · simp [h, e.property.1]
  · simp [h, not_lt.mpr e.property.1.le]

/-- Graph isomorphisms induce Lie algebra isomorphisms between Dani–Mainkar Lie algebras,
introducing a sign `-1` on any edge whose orientation is reversed by `φ`. -/
def isoEquiv (φ : G ≃g H) : DaniMainkar R G ≃ₗ⁅R⁆ DaniMainkar R H where
  toFun x := ⟨fun w ↦ x.vert (φ.symm w), mapEdge φ x.edge⟩
  invFun y := ⟨fun v ↦ y.vert (φ v), mapEdge φ.symm y.edge⟩
  left_inv x := by
    ext v
    · simp
    · exact congrFun (mapEdge_comp_symm φ x.edge) v
  right_inv y := by
    ext w
    · simp
    · exact congrFun (mapEdge_comp_symm φ.symm y.edge) w
  map_add' x y := by
    ext w
    · rfl
    · dsimp [mapEdge]; split_ifs <;> simp [add_comm]
  map_smul' r x := by
    ext w
    · rfl
    · dsimp [mapEdge]; split_ifs <;> simp
  map_lie' {x y} := by
    ext w
    · rfl
    · dsimp [mapEdge]; split_ifs <;> simp [sub_eq_add_neg, add_comm]

/-- Universal property: a Lie algebra homomorphism `DaniMainkar R G →ₗ⁅R⁆ L` is uniquely
determined by images of vertices whose non-adjacent pairs commute and whose adjacent pairs
have central brackets. -/
def lift {L : Type w} [LieRing L] [LieAlgebra R L] [Fintype V] [DecidableRel G.Adj]
    (f : V → L)
    (hnonadj : ∀ a b : V, ¬G.Adj a b → ⁅f a, f b⁆ = 0)
    (hcentral : ∀ (e : OrderedEdge G) (z : L), ⁅z, ⁅f e.val.1, f e.val.2⁆⁆ = 0) :
    DaniMainkar R G →ₗ⁅R⁆ L where
  toFun x := ∑ a : V, x.vert a • f a + ∑ e : OrderedEdge G, x.edge e • ⁅f e.val.1, f e.val.2⁆
  map_add' x y := by
    simp only [add_vert, add_edge, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' r x := by
    simp only [smul_vert, smul_edge, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply,
      smul_add, Finset.smul_sum]
  map_lie' {x y} := by
    have hcl : ∀ (e : OrderedEdge G) (z : L), ⁅⁅f e.val.1, f e.val.2⁆, z⁆ = 0 := fun e z ↦ by
      rw [← lie_skew, hcentral e z, neg_zero]
    simp only [bracket_vert, Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add,
      bracket_edge, add_lie, lie_add, sum_lie, lie_sum, smul_lie, lie_smul, hcentral, hcl,
      smul_zero, Finset.sum_const_zero, add_zero]
    have hsplit : ∀ a b : V,
        (x.vert a * y.vert b) • ⁅f a, f b⁆ =
          (if a < b ∧ G.Adj a b then (x.vert a * y.vert b) • ⁅f a, f b⁆ else 0) -
          (if b < a ∧ G.Adj b a then (x.vert a * y.vert b) • ⁅f b, f a⁆ else 0) := by
      intro a b
      by_cases h : a < b ∧ G.Adj a b
      · have h' : ¬(b < a ∧ G.Adj b a) := fun ⟨hba, _⟩ ↦ lt_asymm h.1 hba
        simp [h, h']
      · by_cases h' : b < a ∧ G.Adj b a
        · rw [ite_eq_right h, ite_eq_left h', zero_sub, ← smul_neg, lie_skew]
        · have hn : ¬G.Adj a b := fun hadj ↦ by
            rcases lt_trichotomy a b with hlt | heq | hgt
            · exact h ⟨hlt, hadj⟩
            · exact G.loopless.irrefl a (heq ▸ hadj)
            · exact h' ⟨hgt, hadj.symm⟩
          simp [h, h', hnonadj a b hn]
    have h1 :
        ∑ a : V, ∑ b : V,
          (if a < b ∧ G.Adj a b then (x.vert a * y.vert b) • ⁅f a, f b⁆ else 0) =
        ∑ e : OrderedEdge G, (x.vert e.val.1 * y.vert e.val.2) • ⁅f e.val.1, f e.val.2⁆ := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
      exact Finset.sum_subtype (Finset.univ.filter fun p : V × V ↦ p.1 < p.2 ∧ G.Adj p.1 p.2)
        (fun p ↦ by simp)
        (fun p ↦ (x.vert p.1 * y.vert p.2) • ⁅f p.1, f p.2⁆)
    have h2 :
        ∑ a : V, ∑ b : V,
          (if b < a ∧ G.Adj b a then (x.vert a * y.vert b) • ⁅f b, f a⁆ else 0) =
        ∑ e : OrderedEdge G, (x.vert e.val.2 * y.vert e.val.1) • ⁅f e.val.1, f e.val.2⁆ := by
      rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← Finset.sum_filter]
      exact Finset.sum_subtype (Finset.univ.filter fun p : V × V ↦ p.1 < p.2 ∧ G.Adj p.1 p.2)
        (fun p ↦ by simp)
        (fun p ↦ (x.vert p.2 * y.vert p.1) • ⁅f p.1, f p.2⁆)
    calc
      ∑ e : OrderedEdge G,
          (x.vert e.val.1 * y.vert e.val.2 - x.vert e.val.2 * y.vert e.val.1) •
            ⁅f e.val.1, f e.val.2⁆
          = ∑ e : OrderedEdge G, (x.vert e.val.1 * y.vert e.val.2) • ⁅f e.val.1, f e.val.2⁆ -
            ∑ e : OrderedEdge G, (x.vert e.val.2 * y.vert e.val.1) • ⁅f e.val.1, f e.val.2⁆ := by
              simp [sub_smul, Finset.sum_sub_distrib]
      _ = ∑ a : V, ∑ b : V,
            (if a < b ∧ G.Adj a b then (x.vert a * y.vert b) • ⁅f a, f b⁆ else 0) -
          ∑ a : V, ∑ b : V,
            (if b < a ∧ G.Adj b a then (x.vert a * y.vert b) • ⁅f b, f a⁆ else 0) := by
              rw [h1, h2]
      _ = ∑ a : V, ∑ b : V, (x.vert a * y.vert b) • ⁅f a, f b⁆ := by
            simp only [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ (hsplit a b).symm
      _ = ∑ b : V, ∑ a : V, y.vert b • x.vert a • ⁅f a, f b⁆ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by
              rw [mul_comm, mul_smul]
      _ = ∑ b : V, y.vert b • ∑ a : V, x.vert a • ⁅f a, f b⁆ := by
            simp_rw [Finset.smul_sum]

end Functoriality

end DaniMainkar
