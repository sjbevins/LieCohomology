/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.Compute.DiffMatrix
public import LieCohomology.DaniMainkar.Grading
public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.CartanMagic
public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.CupProduct
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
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
* `DaniMainkar.sumGraph`: disjoint union of graphs on `V₁ ⊕ₗ V₂`.
-/

@[expose] public section

universe u

open scoped TensorProduct

namespace DaniMainkar

section Support

variable (R : Type u) [CommRing R] {V : Type u} [LinearOrder V] (G : SimpleGraph V)

/-- Vertex support of a basis generator in `V ⊕ OrderedEdge G`. -/
def genSupport : V ⊕ OrderedEdge G → Finset V
  | Sum.inl a => {a}
  | Sum.inr e => {e.val.1, e.val.2}

/-- The union of vertex supports of a tuple of basis generators. -/
def tupleSupport {p : ℕ} (f : Fin p → V ⊕ OrderedEdge G) : Finset V :=
  Finset.univ.biUnion fun i ↦ genSupport G (f i)

/-- The subcomplex `C^p(G, S)` of scalar `p`-cochains supported on `p`-tuples of basis generators
whose union of vertex supports equals `S` (ABGGLP 2025, Def. 15). -/
def supportCochain (S : Finset V) (p : ℕ) :
    Submodule R (LieModule.Cohomology.cochain R (DaniMainkar R G)
      (TrivialLieModule R (DaniMainkar R G) R) p) where
  carrier := {α | ∀ f : Fin p → V ⊕ OrderedEdge G,
    tupleSupport G f ≠ S → α (genElem R G ∘ f) = 0}
  add_mem' {α β} hα hβ f hf := by
    change α (genElem R G ∘ f) + β (genElem R G ∘ f) = 0
    rw [hα f hf, hβ f hf, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' r α hα f hf := by
    change r • α (genElem R G ∘ f) = 0
    rw [hα f hf, smul_zero]

/-- Splitting a `Finset.biUnion` over `Fin (m + 2)` at a pair `i < j`. -/
private lemma biUnion_eq_union_removeTwo {α β : Type*} [DecidableEq β] {m : ℕ}
    (i j : Fin (m + 2)) (hij : i < j) (f : Fin (m + 2) → α) (φ : α → Finset β) :
    Finset.univ.biUnion (fun k ↦ φ (f k)) =
      φ (f i) ∪ φ (f j) ∪
        Finset.univ.biUnion (fun k ↦ φ (LieModule.Cohomology.removeTwo i j hij f k)) := by
  let i₀ : Fin (m + 1) := ⟨i.val, Nat.lt_of_lt_of_le hij (Nat.lt_succ_iff.mp j.isLt)⟩
  have hi₀ : j.succAbove i₀ = i := by
    ext
    rw [Fin.succAbove_of_castSucc_lt j i₀ (by
      change i.val < j.val; exact Fin.lt_def.mp hij)]
    rfl
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨k, hk⟩
    by_cases hkj : k = j
    · subst hkj; exact Or.inl (Or.inr hk)
    · obtain ⟨k1, hk1⟩ := Fin.exists_succAbove_eq hkj
      by_cases hk1i : k1 = i₀
      · subst hk1i; rw [hi₀] at hk1; subst hk1; exact Or.inl (Or.inl hk)
      · obtain ⟨k2, hk2⟩ := Fin.exists_succAbove_eq hk1i
        refine Or.inr ⟨k2, ?_⟩
        change x ∈ φ (f (j.succAbove (i₀.succAbove k2)))
        rw [hk2, hk1]; exact hk
  · rintro ((hi | hj) | ⟨k, hk⟩)
    · exact ⟨i, hi⟩
    · exact ⟨j, hj⟩
    · exact ⟨j.succAbove (i₀.succAbove k), hk⟩

private lemma tupleSupport_vecCons_edge_ne {m : ℕ} {S : Finset V}
    (i j : Fin (m + 2)) (hij : i < j) (f : Fin (m + 2) → V ⊕ OrderedEdge G)
    (a b : V) (h1 : f i = Sum.inl a) (h2 : f j = Sum.inl b)
    (e : OrderedEdge G) (he : genSupport G (Sum.inr e) = {a, b})
    (hf : tupleSupport G f ≠ S) :
    tupleSupport G (Matrix.vecCons (Sum.inr e) (LieModule.Cohomology.removeTwo i j hij f)) ≠ S := by
  intro hEq
  apply hf
  rw [← hEq]
  unfold tupleSupport
  rw [biUnion_eq_union_removeTwo i j hij f (genSupport G), h1, h2]
  ext x
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    genSupport, Finset.mem_singleton]
  constructor
  · rintro ((rfl | rfl) | ⟨k, hk⟩)
    · refine ⟨0, ?_⟩; change x ∈ genSupport G (Sum.inr e); rw [he]; simp
    · refine ⟨0, ?_⟩; change x ∈ genSupport G (Sum.inr e); rw [he]; simp
    · exact ⟨k.succ, hk⟩
  · rintro ⟨k, hk⟩
    cases k using Fin.cases with
    | zero =>
      change x ∈ genSupport G (Sum.inr e) at hk
      rw [he] at hk; simpa using Or.inl hk
    | succ k => exact Or.inr ⟨k, hk⟩

open scoped Classical in
/-- The Chevalley–Eilenberg differential preserves exact vertex support `S`. -/
theorem ceDifferential_mem_supportCochain (S : Finset V) (p : ℕ)
    {α : LieModule.Cohomology.cochain R (DaniMainkar R G)
      (TrivialLieModule R (DaniMainkar R G) R) p}
    (hα : α ∈ supportCochain R G S p) :
    LieModule.Cohomology.ceDifferential R (DaniMainkar R G)
      (TrivialLieModule R (DaniMainkar R G) R) p α ∈ supportCochain R G S (p + 1) := by
  intro f hf
  cases p with
  | zero =>
    rw [LieModule.Cohomology.ceDifferential_zero_apply]
    exact trivial_lie_zero (DaniMainkar R G) (TrivialLieModule R (DaniMainkar R G) R) _ _
  | succ m =>
    rw [LieModule.Cohomology.ceDifferential_succ_apply_of_isTrivial]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    change (-1 : ℤ) ^ (q.val.1.val + q.val.2.val) •
        α (Matrix.vecCons ⁅genElem R G (f q.val.1), genElem R G (f q.val.2)⁆
          (genElem R G ∘ LieModule.Cohomology.removeTwo q.val.1 q.val.2 q.property f)) = 0
    cases h1 : f q.val.1 with
    | inr e =>
      simp only [genElem_inr, bracket_edgeGen_left]
      rw [α.map_coord_zero 0 (by simp), smul_zero]
    | inl a =>
      cases h2 : f q.val.2 with
      | inr e =>
        simp only [genElem_inr, bracket_edgeGen_right]
        rw [α.map_coord_zero 0 (by simp), smul_zero]
      | inl b =>
        simp only [genElem_inl]
        rw [bracket_vertGen R G a b]
        by_cases hlt : a < b ∧ G.Adj a b
        · rw [dite_eq_left hlt]
          let e : OrderedEdge G := ⟨(a, b), hlt⟩
          let g := Matrix.vecCons (Sum.inr e)
            (LieModule.Cohomology.removeTwo q.val.1 q.val.2 q.property f)
          have harg : Matrix.vecCons (edgeGen R G e)
              (genElem R G ∘ LieModule.Cohomology.removeTwo q.val.1 q.val.2 q.property f) =
              genElem R G ∘ g := by funext i; cases i using Fin.cases <;> rfl
          have hne := tupleSupport_vecCons_edge_ne G q.val.1 q.val.2 q.property f a b h1 h2 e
            rfl hf
          rw [harg, hα g hne, smul_zero]
        · rw [dite_eq_right hlt]
          by_cases hgt : b < a ∧ G.Adj b a
          · rw [dite_eq_left hgt]
            let e : OrderedEdge G := ⟨(b, a), hgt⟩
            let g := Matrix.vecCons (Sum.inr e)
              (LieModule.Cohomology.removeTwo q.val.1 q.val.2 q.property f)
            have harg : Matrix.vecCons (edgeGen R G e)
                (genElem R G ∘ LieModule.Cohomology.removeTwo q.val.1 q.val.2 q.property f) =
                genElem R G ∘ g := by funext i; cases i using Fin.cases <;> rfl
            have hne := tupleSupport_vecCons_edge_ne G q.val.1 q.val.2 q.property f a b h1 h2 e
              (Finset.pair_comm b a) hf
            rw [show -edgeGen R G e = (-1 : R) • edgeGen R G e by simp,
              α.map_vecCons_smul, harg, hα g hne, smul_zero, smul_zero]
          · rw [dite_eq_right hgt, α.map_coord_zero 0 (by simp), smul_zero]

lemma tupleSupport_comp_swap {p : ℕ} (f : Fin p → V ⊕ OrderedEdge G) (a b : Fin p) :
    tupleSupport G (f ∘ Equiv.swap a b) = tupleSupport G f := by
  ext x
  simp only [tupleSupport, Finset.mem_biUnion, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨Equiv.swap a b i, hi⟩,
    fun ⟨i, hi⟩ ↦ ⟨Equiv.swap a b i, by simpa [Equiv.swap_apply_self] using hi⟩⟩

/-- For fixed degree `p`, scalar cochains split across all vertex subsets `S` (ABGGLP 2025). -/
theorem iSup_supportCochain_eq_top [Finite V] (p : ℕ) :
    ⨆ S : Finset V, supportCochain R G S p = ⊤ := by
  let _ := Fintype.ofFinite V
  let _ := Classical.decRel G.Adj
  rw [eq_top_iff]
  intro α _
  have hdecomp := sum_basisFilterProj_eq R G (tupleSupport G) (tupleSupport_comp_swap G) α
  rw [← hdecomp]
  refine Submodule.sum_mem _ fun S _ ↦ Submodule.mem_iSup_of_mem S ?_
  intro g hg
  rw [basisFilterProj_apply_genElem]
  exact ite_eq_right hg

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
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun ⟨α, _⟩ ↦ Subtype.ext ?_
      exact LinearMap.congr_fun
        (LieModule.Cohomology.ceDifferential_comp_ceDifferential R (DaniMainkar R G)
          (TrivialLieModule R (DaniMainkar R G) R) p) α)

@[simp]
lemma supportCochainComplex_d (S : Finset V) (p : ℕ) :
    (supportCochainComplex R G S).d p (p + 1) =
      ModuleCat.ofHom (supportDifferential R G S p) := by
  dsimp only [supportCochainComplex]
  exact CochainComplex.of_d _ _ p

/-- The `p`-th essential cohomology `ℋ^p(G)` of a Dani–Mainkar Lie algebra (ABGGLP 2025,
Def. 15). -/
noncomputable def essentialCohomology [Fintype V] (p : ℕ) : ModuleCat.{u} R :=
  (supportCochainComplex R G Finset.univ).homology p

end Support

section Helpers

variable {k : Type u} [Field k]

/-- Pullback of a trivial scalar cochain along a Lie algebra homomorphism. -/
def pullbackCochain {L₁ L₂ : Type u}
    [LieRing L₁] [LieAlgebra k L₁] [LieRing L₂] [LieAlgebra k L₂]
    (φ : L₁ →ₗ⁅k⁆ L₂) (p : ℕ)
    (α : LieModule.Cohomology.cochain k L₂ (TrivialLieModule k L₂ k) p) :
    LieModule.Cohomology.cochain k L₁ (TrivialLieModule k L₁ k) p :=
  (LinearMap.id : TrivialLieModule k L₂ k →ₗ[k] TrivialLieModule k L₁ k).compAlternatingMap
    (α.compLinearMap φ.toLinearMap)

@[simp]
lemma pullbackCochain_apply {L₁ L₂ : Type u}
    [LieRing L₁] [LieAlgebra k L₁] [LieRing L₂] [LieAlgebra k L₂]
    (φ : L₁ →ₗ⁅k⁆ L₂) (p : ℕ)
    (α : LieModule.Cohomology.cochain k L₂ (TrivialLieModule k L₂ k) p)
    (v : Fin p → L₁) :
    pullbackCochain φ p α v = α (φ.toLinearMap ∘ v) := rfl

@[simp]
lemma pullbackCochain_add {L₁ L₂ : Type u}
    [LieRing L₁] [LieAlgebra k L₁] [LieRing L₂] [LieAlgebra k L₂]
    (φ : L₁ →ₗ⁅k⁆ L₂) (p : ℕ)
    (α β : LieModule.Cohomology.cochain k L₂ (TrivialLieModule k L₂ k) p) :
    pullbackCochain φ p (α + β) = pullbackCochain φ p α + pullbackCochain φ p β := by
  ext v; rfl

@[simp]
lemma pullbackCochain_smul {L₁ L₂ : Type u}
    [LieRing L₁] [LieAlgebra k L₁] [LieRing L₂] [LieAlgebra k L₂]
    (φ : L₁ →ₗ⁅k⁆ L₂) (p : ℕ) (r : k)
    (α : LieModule.Cohomology.cochain k L₂ (TrivialLieModule k L₂ k) p) :
    pullbackCochain φ p (r • α) = r • pullbackCochain φ p α := by
  ext v; rfl

/-- Scalar multiplication pairing on `TrivialLieModule k L k`. -/
def trivialMul (L : Type u) :
    TrivialLieModule k L k →ₗ[k] TrivialLieModule k L k →ₗ[k] TrivialLieModule k L k where
  toFun a :=
    { toFun := fun b ↦
        let a' : k := a
        let b' : k := b
        show k from a' * b'
      map_add' := fun b₁ b₂ ↦ by
        let a' : k := a; let b₁' : k := b₁; let b₂' : k := b₂
        change a' * (b₁' + b₂') = a' * b₁' + a' * b₂'; ring
      map_smul' := fun r b ↦ by
        let a' : k := a; let b' : k := b
        change a' * (r * b') = r * (a' * b'); ring }
  map_add' a₁ a₂ := LinearMap.ext fun b ↦ by
    let a₁' : k := a₁; let a₂' : k := a₂; let b' : k := b
    change (a₁' + a₂') * b' = a₁' * b' + a₂' * b'; ring
  map_smul' r a := LinearMap.ext fun b ↦ by
    let a' : k := a; let b' : k := b
    change (r * a') * b' = r * (a' * b'); ring

/-- Pullback of scalar cochains along a Lie algebra homomorphism commutes with `ceDifferential`. -/
private lemma ceDifferential_comp_lieHom {L₁ L₂ : Type u}
    [LieRing L₁] [LieAlgebra k L₁] [LieRing L₂] [LieAlgebra k L₂]
    (φ : L₁ →ₗ⁅k⁆ L₂) (p : ℕ)
    (α : LieModule.Cohomology.cochain k L₂ (TrivialLieModule k L₂ k) p) :
    LieModule.Cohomology.ceDifferential k L₁ (TrivialLieModule k L₁ k) p
        (pullbackCochain φ p α) =
      pullbackCochain φ (p + 1)
        (LieModule.Cohomology.ceDifferential k L₂ (TrivialLieModule k L₂ k) p α) := by
  ext v
  cases p with
  | zero =>
    rw [LieModule.Cohomology.ceDifferential_zero_apply]
    change (0 : k) = LieModule.Cohomology.ceDifferential k L₂ (TrivialLieModule k L₂ k) 0 α
      (φ ∘ v)
    rw [LieModule.Cohomology.ceDifferential_zero_apply]
    exact (trivial_lie_zero L₂ (TrivialLieModule k L₂ k) _ _).symm
  | succ m =>
    rw [LieModule.Cohomology.ceDifferential_succ_apply_of_isTrivial]
    change _ = LieModule.Cohomology.ceDifferential k L₂ (TrivialLieModule k L₂ k) (m + 1) α
      (φ ∘ v)
    rw [LieModule.Cohomology.ceDifferential_succ_apply_of_isTrivial]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    refine congrArg ((-1 : ℤ) ^ (q.val.1.val + q.val.2.val) • ·) (congrArg α ?_)
    funext i; cases i using Fin.cases with
    | zero => exact φ.map_lie (v q.val.1) (v q.val.2)
    | succ j => rfl

/-- Inclusion of `DaniMainkar k (G.induce S)` into `DaniMainkar k G` extending by zero. -/
def induceIncl {V : Type u} [LinearOrder V] (G : SimpleGraph V) (S : Finset V) :
    DaniMainkar k (G.induce (S : Set V)) →ₗ⁅k⁆ DaniMainkar k G where
  toFun y :=
    { vert := fun v ↦ if h : v ∈ S then y.vert ⟨v, h⟩ else 0
      edge := fun e ↦
        if h : e.val.1 ∈ S ∧ e.val.2 ∈ S then
          y.edge ⟨(⟨e.val.1, h.1⟩, ⟨e.val.2, h.2⟩), e.property⟩
        else 0 }
  map_add' x y := by
    ext i <;> (dsimp only [add_vert, add_edge, Pi.add_apply]; split_ifs <;> simp)
  map_smul' r x := by
    ext i <;>
      (dsimp only [smul_vert, smul_edge, Pi.smul_apply, RingHom.id_apply]
       split_ifs <;> simp)
  map_lie' {x y} := by
    ext i
    · simp
    · dsimp only [bracket_edge]
      by_cases ha : i.val.1 ∈ S <;> by_cases hb : i.val.2 ∈ S <;> simp [ha, hb]

/-- Restriction of `DaniMainkar k G` onto `DaniMainkar k (G.induce S)`. -/
def induceProj {V : Type u} [LinearOrder V] (G : SimpleGraph V) (S : Finset V) :
    DaniMainkar k G →ₗ⁅k⁆ DaniMainkar k (G.induce (S : Set V)) where
  toFun x :=
    { vert := fun a ↦ x.vert a.val
      edge := fun e ↦ x.edge ⟨(e.val.1.val, e.val.2.val), e.property⟩ }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

lemma induceProj_induceIncl {V : Type u} [LinearOrder V] (G : SimpleGraph V) (S : Finset V)
    (y : DaniMainkar k (G.induce (S : Set V))) :
    induceProj G S (induceIncl G S y) = y := by
  ext i
  · dsimp [induceProj, induceIncl]; simp
  · dsimp [induceProj, induceIncl]; simp

private def liftInduceGen {V : Type u} [LinearOrder V] (G : SimpleGraph V) (S : Finset V) :
    (S : Set V) ⊕ OrderedEdge (G.induce (S : Set V)) → V ⊕ OrderedEdge G
  | Sum.inl a => Sum.inl a.val
  | Sum.inr e => Sum.inr ⟨(e.val.1.val, e.val.2.val), e.property⟩

private lemma induceIncl_genElem {V : Type u} [LinearOrder V] (G : SimpleGraph V) (S : Finset V)
    (x : (S : Set V) ⊕ OrderedEdge (G.induce (S : Set V))) :
    induceIncl (k := k) G S (genElem k (G.induce (S : Set V)) x) =
      genElem k G (liftInduceGen G S x) := by
  cases x with
  | inl a =>
    ext j
    · dsimp [induceIncl, liftInduceGen, genElem, vertGen, Pi.single_apply]
      by_cases hj : j = a.val
      · subst hj; simp
      · split_ifs <;> simp_all [Subtype.ext_iff]
    · simp [induceIncl, liftInduceGen, genElem, vertGen]
  | inr e =>
    ext j
    · simp [induceIncl, liftInduceGen, genElem, edgeGen]
    · dsimp [induceIncl, liftInduceGen, genElem, edgeGen, Pi.single_apply]
      by_cases hj : j = ⟨(e.val.1.val, e.val.2.val), e.property⟩
      · subst hj; simp
      · have h2 : ∀ (h : j.val.1 ∈ S ∧ j.val.2 ∈ S),
            (⟨(⟨j.val.1, h.1⟩, ⟨j.val.2, h.2⟩), j.property⟩ :
              OrderedEdge (G.induce (S : Set V))) ≠ e := fun _ heq ↦ hj <|
          Subtype.ext (Prod.ext (congrArg (fun z ↦ z.val.1.val) heq)
            (congrArg (fun z ↦ z.val.2.val) heq))
        by_cases h1 : j.val.1 ∈ S ∧ j.val.2 ∈ S
        · rw [dite_eq_left h1, Pi.single_eq_of_ne (h2 h1), Pi.single_eq_of_ne hj]
        · rw [dite_eq_right h1, Pi.single_eq_of_ne hj]

private lemma induceProj_genElem_mem {V : Type u} [LinearOrder V] (G : SimpleGraph V) (S : Finset V)
    (x : V ⊕ OrderedEdge G) (hx : ∀ v ∈ genSupport G x, v ∈ S) :
    ∃ y : (S : Set V) ⊕ OrderedEdge (G.induce (S : Set V)),
      liftInduceGen G S y = x ∧
      induceProj (k := k) G S (genElem k G x) = genElem k (G.induce (S : Set V)) y := by
  cases x with
  | inl a =>
    have ha : a ∈ S := hx a (by simp [genSupport])
    refine ⟨Sum.inl ⟨a, ha⟩, rfl, ?_⟩
    ext j
    · simp [induceProj, genElem, vertGen, Pi.single_apply, Subtype.ext_iff]
    · simp [induceProj, genElem, vertGen]
  | inr e =>
    have h1 : e.val.1 ∈ S := hx e.val.1 (by simp [genSupport])
    have h2 : e.val.2 ∈ S := hx e.val.2 (by simp [genSupport])
    refine ⟨Sum.inr ⟨(⟨e.val.1, h1⟩, ⟨e.val.2, h2⟩), e.property⟩, rfl, ?_⟩
    ext j
    · simp [induceProj, genElem, edgeGen]
    · simp [induceProj, genElem, edgeGen, Pi.single_apply, Subtype.ext_iff, Prod.ext_iff]

private lemma induceProj_genElem_not_mem {V : Type u} [LinearOrder V] (G : SimpleGraph V)
    (S : Finset V) (x : V ⊕ OrderedEdge G) (hx : ∃ v ∈ genSupport G x, v ∉ S) :
    induceProj (k := k) G S (genElem k G x) = 0 := by
  obtain ⟨v, hv, hvnot⟩ := hx
  cases x with
  | inl a =>
    have hva : v = a := by simpa [genSupport] using hv
    subst hva
    ext j
    · simp only [induceProj, genElem, vertGen, Pi.single_apply, LieHom.coe_mk,
        SetLike.coe_sort_coe, zero_vert, Pi.zero_apply, ite_eq_right_iff]
      intro h; exact (hvnot (h ▸ j.property)).elim
    · rfl
  | inr e =>
    have hve : v = e.val.1 ∨ v = e.val.2 := by simpa [genSupport] using hv
    ext j
    · rfl
    · simp only [induceProj, genElem, edgeGen, Pi.single_apply, LieHom.coe_mk,
        SetLike.coe_sort_coe, zero_edge, Pi.zero_apply, ite_eq_right_iff]
      intro h1
      rcases hve with rfl | rfl
      · exact (hvnot (h1 ▸ j.val.1.property)).elim
      · exact (hvnot (h1 ▸ j.val.2.property)).elim

private lemma isoEquiv_genElem {V₁ V₂ : Type u} [LinearOrder V₁] [LinearOrder V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) (x : V₁ ⊕ OrderedEdge G₁) :
    ∃ (y : V₂ ⊕ OrderedEdge G₂) (s : k),
      s ≠ 0 ∧ isoEquiv φ (genElem k G₁ x) = s • genElem k G₂ y ∧
        genSupport G₂ y = (genSupport G₁ x).image φ := by
  cases x with
  | inl a =>
    refine ⟨Sum.inl (φ a), 1, one_ne_zero, ?_, by simp [genSupport]⟩
    ext j
    · simp [isoEquiv, genElem, vertGen, Pi.single_apply, φ.symm_apply_eq]
    · simp [isoEquiv, genElem, vertGen, mapEdge]
  | inr e =>
    by_cases h : φ e.val.1 < φ e.val.2
    · let e₂ : OrderedEdge G₂ := ⟨(φ e.val.1, φ e.val.2), h, φ.map_adj_iff.mpr e.property.2⟩
      refine ⟨Sum.inr e₂, 1, one_ne_zero, ?_, by simp [genSupport, e₂]⟩
      ext j
      · simp [isoEquiv, genElem, edgeGen]
      · dsimp [isoEquiv, genElem, edgeGen, mapEdge, Pi.single_apply]
        by_cases hj : j = e₂
        · subst hj; simp [e₂, e.property.1]
        · by_cases h1 : φ.symm j.val.1 < φ.symm j.val.2
          · rw [dite_eq_left h1]
            have hne : (⟨(φ.symm j.val.1, φ.symm j.val.2), h1,
                φ.symm.map_adj_iff.mpr j.property.2⟩ : OrderedEdge G₁) ≠ e := fun h2 ↦ hj <|
              Subtype.ext (Prod.ext
                ((φ.apply_symm_apply j.val.1).symm.trans (congrArg (fun z ↦ φ z.val.1) h2))
                ((φ.apply_symm_apply j.val.2).symm.trans (congrArg (fun z ↦ φ z.val.2) h2)))
            rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hj, mul_zero]
          · rw [dite_eq_right h1]
            have hne : (⟨(φ.symm j.val.2, φ.symm j.val.1),
                lt_of_le_of_ne (not_lt.mp h1) (fun heq ↦
                  ne_of_lt j.property.1 (by simpa using congrArg φ heq.symm)),
                φ.symm.map_adj_iff.mpr j.property.2.symm⟩ : OrderedEdge G₁) ≠ e := fun h2 ↦ by
              have hj1 : j.val.1 = φ e.val.2 :=
                (φ.apply_symm_apply j.val.1).symm.trans (congrArg (fun z ↦ φ z.val.2) h2)
              have hj2 : j.val.2 = φ e.val.1 :=
                (φ.apply_symm_apply j.val.2).symm.trans (congrArg (fun z ↦ φ z.val.1) h2)
              exact lt_asymm h (hj1 ▸ hj2 ▸ j.property.1)
            rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hj, neg_zero, mul_zero]
    · let e₂ : OrderedEdge G₂ :=
        ⟨(φ e.val.2, φ e.val.1),
          lt_of_le_of_ne (not_lt.mp h) (fun heq ↦ ne_of_lt e.property.1 (φ.injective heq.symm)),
          φ.map_adj_iff.mpr e.property.2.symm⟩
      refine ⟨Sum.inr e₂, -1, neg_ne_zero.mpr one_ne_zero, ?_, by
        simp [genSupport, e₂, Finset.pair_comm]⟩
      ext j
      · simp [isoEquiv, genElem, edgeGen]
      · dsimp [isoEquiv, genElem, edgeGen, mapEdge, Pi.single_apply]
        by_cases hj : j = e₂
        · subst hj; simp [e₂, not_lt.mpr e.property.1.le]
        · by_cases h1 : φ.symm j.val.1 < φ.symm j.val.2
          · rw [dite_eq_left h1]
            have hne : (⟨(φ.symm j.val.1, φ.symm j.val.2), h1,
                φ.symm.map_adj_iff.mpr j.property.2⟩ : OrderedEdge G₁) ≠ e := fun h2 ↦ by
              have hj1 : j.val.1 = φ e.val.1 :=
                (φ.apply_symm_apply j.val.1).symm.trans (congrArg (fun z ↦ φ z.val.1) h2)
              have hj2 : j.val.2 = φ e.val.2 :=
                (φ.apply_symm_apply j.val.2).symm.trans (congrArg (fun z ↦ φ z.val.2) h2)
              exact h (hj1 ▸ hj2 ▸ j.property.1)
            rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hj, mul_zero]
          · rw [dite_eq_right h1]
            have hne : (⟨(φ.symm j.val.2, φ.symm j.val.1),
                lt_of_le_of_ne (not_lt.mp h1) (fun heq ↦
                  ne_of_lt j.property.1 (by simpa using congrArg φ heq.symm)),
                φ.symm.map_adj_iff.mpr j.property.2.symm⟩ : OrderedEdge G₁) ≠ e := fun h2 ↦ hj <|
              Subtype.ext (Prod.ext
                ((φ.apply_symm_apply j.val.1).symm.trans (congrArg (fun z ↦ φ z.val.2) h2))
                ((φ.apply_symm_apply j.val.2).symm.trans (congrArg (fun z ↦ φ z.val.1) h2)))
            rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hj, neg_zero, mul_zero]

private lemma genElem_congr_decEq {W : Type u} [LinearOrder W] (H : SimpleGraph W)
    (i₁ i₂ : DecidableEq W) :
    @genElem k _ W _ H i₁ = @genElem k _ W _ H i₂ := by
  have : i₁ = i₂ := Subsingleton.elim i₁ i₂; subst this; rfl

private lemma mem_tupleSupport_of_eq_univ {W : Type u} [LinearOrder W] (H : SimpleGraph W)
    [Fintype W] {p : ℕ} {g : Fin p → W ⊕ OrderedEdge H} (heq : tupleSupport H g = Finset.univ)
    (v : W) : ∃ i : Fin p, v ∈ genSupport H (g i) := by
  have hv : v ∈ tupleSupport H g := by rw [heq]; exact Finset.mem_univ v
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
  exact ⟨i, hi⟩

/-- Induced-subgraph support complex isomorphism `C•(G, S) ≅ C•(G[S], S)`. -/
noncomputable def supportCochainComplexIso {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (S : Finset V) :
    supportCochainComplex k G S ≅ supportCochainComplex k (G.induce (S : Set V)) Finset.univ :=
  let fwd (p : ℕ) :
      supportCochain k G S p →ₗ[k] supportCochain k (G.induce (S : Set V)) Finset.univ p :=
    { toFun := fun α ↦
        ⟨pullbackCochain (induceIncl G S) p α.val, fun f hf ↦ by
          let g : Fin p → V ⊕ OrderedEdge G := liftInduceGen G S ∘ f
          have harg : (induceIncl G S).toLinearMap ∘ (genElem k (G.induce (S : Set V)) ∘ f) =
              genElem k G ∘ g := funext fun i ↦ induceIncl_genElem G S (f i)
          have hne : tupleSupport G g ≠ S := by
            intro heq; apply hf; ext a
            simp only [tupleSupport, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
            have ha : a.val ∈ tupleSupport G g := by rw [heq]; exact a.property
            obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha
            refine ⟨i, ?_⟩
            cases hfi : f i with
            | inl v =>
              simp only [g, Function.comp_apply, liftInduceGen, hfi, genSupport,
                Finset.mem_singleton] at hi ⊢
              exact Subtype.ext hi
            | inr e =>
              simp only [g, Function.comp_apply, liftInduceGen, hfi, genSupport,
                Finset.mem_insert, Finset.mem_singleton] at hi ⊢
              exact hi.imp Subtype.ext Subtype.ext
          rw [pullbackCochain_apply]
          have hco : α.val ((induceIncl G S).toLinearMap ∘
              (genElem k (G.induce (S : Set V)) ∘ f)) = 0 :=
            (congrArg (fun x ↦ α.val x) harg).trans (α.property g hne)
          refine Eq.trans ?_ hco
          congr 2
          funext i
          exact congrFun (genElem_congr_decEq (k := k) (G.induce (S : Set V)) _ _) (f i)⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  let bwd (p : ℕ) :
      supportCochain k (G.induce (S : Set V)) Finset.univ p →ₗ[k] supportCochain k G S p :=
    { toFun := fun β ↦
        ⟨pullbackCochain (induceProj G S) p β.val, fun f hf ↦ by
          by_cases hall : ∀ i : Fin p, ∀ v ∈ genSupport G (f i), v ∈ S
          · choose g hlift hproj using fun i ↦ induceProj_genElem_mem (k := k) G S (f i) (hall i)
            have harg : (induceProj G S).toLinearMap ∘ (genElem k G ∘ f) =
                genElem k (G.induce (S : Set V)) ∘ g := funext hproj
            have hne : tupleSupport (G.induce (S : Set V)) g ≠ Finset.univ := by
              intro heq; apply hf; ext v
              simp only [tupleSupport, Finset.mem_biUnion, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨i, hi⟩; exact hall i v hi
              · intro hvS
                obtain ⟨i, hi⟩ := mem_tupleSupport_of_eq_univ (G.induce (S : Set V)) heq ⟨v, hvS⟩
                refine ⟨i, ?_⟩
                have hl := hlift i
                cases hgi : g i with
                | inl a =>
                  rw [hgi] at hi hl; dsimp [liftInduceGen] at hl; rw [← hl]
                  simp only [genSupport, Finset.mem_singleton] at hi ⊢
                  exact congrArg Subtype.val hi
                | inr e =>
                  rw [hgi] at hi hl; dsimp [liftInduceGen] at hl; rw [← hl]
                  simp only [genSupport, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
                  exact hi.imp (congrArg Subtype.val) (congrArg Subtype.val)
            rw [pullbackCochain_apply, harg]
            refine Eq.trans ?_ (β.property g hne)
            exact congrArg (fun fn ↦ β.val (fn ∘ g))
              (genElem_congr_decEq (k := k) (G.induce (S : Set V)) _ _)
          · push Not at hall
            obtain ⟨i, v, hv, hvnot⟩ := hall
            rw [pullbackCochain_apply]
            exact β.val.map_coord_zero i (induceProj_genElem_not_mem G S (f i) ⟨v, hv, hvnot⟩)⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  let iso (p : ℕ) :
      supportCochain k G S p ≃ₗ[k] supportCochain k (G.induce (S : Set V)) Finset.univ p :=
    LinearEquiv.ofLinearMap (fwd p) (bwd p)
      (LinearMap.ext fun ⟨β, _⟩ ↦ Subtype.ext <| by
        ext v
        dsimp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, bwd,
          LinearMap.coe_mk, AddHom.coe_mk]
        rw [pullbackCochain_apply, pullbackCochain_apply]
        congr 1; funext i; exact induceProj_induceIncl G S (v i))
      (LinearMap.ext fun ⟨α, hα⟩ ↦ Subtype.ext <| by
        let _ := Classical.decRel G.Adj
        let b : Module.Basis (V ⊕ₗ OrderedEdge G) k (DaniMainkar k G) :=
          (basis k G).reindex toLex
        refine LieCohomology.Compute.cochain_eq_of_eq_on_orderEmbOfFin b fun T ↦ ?_
        let f : Fin p → V ⊕ OrderedEdge G := fun i ↦ ofLex (T.val.orderEmbOfFin T.property i)
        have hbf : b ∘ T.val.orderEmbOfFin T.property = genElem k G ∘ f :=
          funext fun i ↦ basis_eq_genElem k G (f i)
        rw [hbf]
        by_cases hall : ∀ i : Fin p, ∀ v ∈ genSupport G (f i), v ∈ S
        · dsimp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, bwd,
            LinearMap.coe_mk, AddHom.coe_mk]
          rw [pullbackCochain_apply, pullbackCochain_apply]
          congr 1; funext i
          dsimp only [Function.comp_apply, LieHom.coe_toLinearMap]
          obtain ⟨y, hlift, hproj⟩ := induceProj_genElem_mem (k := k) G S (f i) (hall i)
          rw [hproj, induceIncl_genElem, hlift]
        · push Not at hall
          obtain ⟨i, v, hv, hvnot⟩ := hall
          have hne : tupleSupport G f ≠ S := fun heq ↦
            hvnot (heq ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩)
          dsimp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, bwd,
            LinearMap.coe_mk, AddHom.coe_mk]
          rw [pullbackCochain_apply, pullbackCochain_apply, hα f hne]
          refine α.map_coord_zero i ?_
          dsimp only [Function.comp_apply, LieHom.coe_toLinearMap]
          rw [induceProj_genElem_not_mem G S (f i) ⟨v, hv, hvnot⟩, map_zero])
  HomologicalComplex.Hom.isoOfComponents (fun p ↦ (iso p).toModuleIso)
    (fun i j hij ↦ by
      simp only [ComplexShape.up_Rel] at hij; subst hij
      rw [supportCochainComplex_d, supportCochainComplex_d]
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun ⟨α, _⟩ ↦ Subtype.ext ?_
      exact ceDifferential_comp_lieHom (induceIncl G S) i α)

private def supportIsoMap {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂]
    [LinearOrder V₁] [LinearOrder V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (ψ : G₁ ≃g G₂) (q : ℕ) :
    supportCochain k G₁ Finset.univ q →ₗ[k] supportCochain k G₂ Finset.univ q where
  toFun := fun ⟨α, hα⟩ ↦
    ⟨pullbackCochain (isoEquiv ψ.symm).toLieHom q α, fun f hf ↦ by
      choose g s _ hgs hsupp using fun i ↦ isoEquiv_genElem (k := k) ψ.symm (f i)
      have harg : (isoEquiv ψ.symm).toLinearMap ∘ (genElem k G₂ ∘ f) =
          fun i ↦ s i • genElem k G₁ (g i) := funext hgs
      have hne : tupleSupport G₁ g ≠ Finset.univ := by
        intro heq; apply hf; ext v
        simp only [tupleSupport, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        have hmem : ψ.symm v ∈ tupleSupport G₁ g := heq ▸ Finset.mem_univ _
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hmem
        rw [hsupp i, Finset.mem_image] at hi
        obtain ⟨w, hw, hwv⟩ := hi
        exact ⟨i, ψ.symm.injective hwv ▸ hw⟩
      change α ((isoEquiv ψ.symm).toLinearMap ∘ (genElem k G₂ ∘ f)) = 0
      rw [harg]
      change α.toMultilinearMap (fun i ↦ s i • genElem k G₁ (g i)) = 0
      rw [α.toMultilinearMap.map_smul_univ]
      change (∏ i, s i) • α (genElem k G₁ ∘ g) = 0
      rw [hα g hne, smul_zero]⟩
  map_add' _ _ := Subtype.ext (by ext v; rfl)
  map_smul' _ _ := Subtype.ext (by ext v; rfl)

/-- Graph isomorphisms preserve essential Betti numbers. -/
lemma essentialBetti_congr {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂]
    [LinearOrder V₁] [LinearOrder V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (φ : G₁ ≃g G₂) (p : ℕ) :
    Module.finrank k ((supportCochainComplex k G₁ Finset.univ).homology p) =
      Module.finrank k ((supportCochainComplex k G₂ Finset.univ).homology p) := by
  let cxIso : supportCochainComplex k G₁ Finset.univ ≅
      supportCochainComplex k G₂ Finset.univ :=
    HomologicalComplex.Hom.isoOfComponents
      (fun q ↦ (LinearEquiv.ofLinearMap (supportIsoMap φ q) (supportIsoMap φ.symm q)
        (LinearMap.ext fun ⟨β, _⟩ ↦ Subtype.ext <| by
          ext v
          dsimp only [LinearMap.comp_apply, LinearMap.id_apply, supportIsoMap,
            LinearMap.coe_mk, AddHom.coe_mk]
          rw [pullbackCochain_apply, pullbackCochain_apply]
          congr 1; funext i; exact (isoEquiv (R := k) φ).right_inv (v i))
        (LinearMap.ext fun ⟨α, _⟩ ↦ Subtype.ext <| by
          ext v
          dsimp only [LinearMap.comp_apply, LinearMap.id_apply, supportIsoMap,
            LinearMap.coe_mk, AddHom.coe_mk]
          rw [pullbackCochain_apply, pullbackCochain_apply]
          congr 1; funext i; exact (isoEquiv (R := k) φ).left_inv (v i))).toModuleIso)
      (fun i j hij ↦ by
        simp only [ComplexShape.up_Rel] at hij; subst hij
        rw [supportCochainComplex_d, supportCochainComplex_d]
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun ⟨α, _⟩ ↦ Subtype.ext ?_
        exact ceDifferential_comp_lieHom (isoEquiv φ.symm).toLieHom i α)
  exact (HomologicalComplex.homologyMapIso cxIso p).toLinearEquiv.finrank_eq

/-- Coboundary submodule `im d_{p-1} ≤ C p` (with `im d_{-1} = ⊥`). -/
private def coboundaries {C : ℕ → Type u}
    [∀ p, AddCommGroup (C p)] [∀ p, Module k (C p)]
    (d : ∀ p, C p →ₗ[k] C (p + 1)) : ∀ p, Submodule k (C p)
  | 0 => ⊥
  | q + 1 => LinearMap.range (d q)

/-- Identifies `K.homology p` of an `ℕ`-indexed cochain complex of `k`-vector spaces with
`ker d_p ⧸ im d_{p-1}` (with `im d_{-1} = ⊥`). -/
private noncomputable def homologyEquivQuotient
    (K : CochainComplex (ModuleCat.{u} k) ℕ) (p : ℕ) :
    K.homology p ≃ₗ[k]
      (LinearMap.ker (K.d p (p + 1)).hom ⧸
        (coboundaries (fun q ↦ (K.d q (q + 1)).hom) p).comap
          (LinearMap.ker (K.d p (p + 1)).hom).subtype) := by
  cases p with
  | zero =>
    let Sc := K.sc' ((ComplexShape.up ℕ).prev 0) 0 1
    let e1 : K.homology 0 ≃ₗ[k]
        (LinearMap.ker Sc.g.hom ⧸ LinearMap.range Sc.moduleCatToCycles) :=
      (CategoryTheory.ShortComplex.homologyMapIso
        (K.isoSc' ((ComplexShape.up ℕ).prev 0) 0 1 rfl ((ComplexShape.up ℕ).next_eq' rfl)) ≪≫
        Sc.moduleCatHomologyIso).toLinearEquiv
    have hsub : LinearMap.range Sc.moduleCatToCycles =
        (⊥ : Submodule k (K.X 0)).comap (LinearMap.ker (K.d 0 1).hom).subtype := by
      have hprev : ¬(ComplexShape.up ℕ).Rel ((ComplexShape.up ℕ).prev 0) 0 := by
        intro h; have : (ComplexShape.up ℕ).prev 0 + 1 = 0 := h; omega
      have hcomp : (LinearMap.ker Sc.g.hom).subtype.comp Sc.moduleCatToCycles = Sc.f.hom := rfl
      ext ⟨z, hz⟩
      constructor
      · rintro ⟨x, hx⟩
        have hx' : Sc.f.hom x = z := by
          rw [← hcomp]; exact congrArg Subtype.val hx
        change (K.d ((ComplexShape.up ℕ).prev 0) 0).hom x = z at hx'
        rw [K.shape _ _ hprev] at hx'; exact hx'.symm
      · intro hz0
        have hz_eq : z = 0 := hz0
        exact ⟨0, Subtype.ext (by rw [map_zero]; exact hz_eq.symm)⟩
    exact e1.trans (Submodule.quotEquivOfEq _ _ hsub)
  | succ q =>
    let Sc := K.sc' q (q + 1) (q + 2)
    let e1 : K.homology (q + 1) ≃ₗ[k]
        (LinearMap.ker Sc.g.hom ⧸ LinearMap.range Sc.moduleCatToCycles) :=
      (CategoryTheory.ShortComplex.homologyMapIso
        (K.isoSc' q (q + 1) (q + 2) ((ComplexShape.up ℕ).prev_eq' rfl)
          ((ComplexShape.up ℕ).next_eq' rfl)) ≪≫ Sc.moduleCatHomologyIso).toLinearEquiv
    have hsub : LinearMap.range Sc.moduleCatToCycles =
        (LinearMap.range (K.d q (q + 1)).hom).comap
          (LinearMap.ker (K.d (q + 1) (q + 2)).hom).subtype := by
      have hcomp : (LinearMap.ker Sc.g.hom).subtype.comp Sc.moduleCatToCycles = Sc.f.hom := rfl
      ext ⟨z, hz⟩
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨x, ?_⟩
        rw [← hcomp] at *; exact congrArg Subtype.val hx
      · rintro ⟨x, hx⟩
        exact ⟨x, Subtype.ext (by
          change ((LinearMap.ker Sc.g.hom).subtype.comp Sc.moduleCatToCycles) x = z
          rw [hcomp]; exact hx)⟩
    exact e1.trans (Submodule.quotEquivOfEq _ _ hsub)

/-- A chain isomorphism of `ℕ`-indexed cochain complexes induces a `LinearEquiv` on
`ker d_p ⧸ im d_{p-1}`. -/
private noncomputable def homologyQuotEquivOfChainEquiv
    {C₁ C₂ : ℕ → Type u}
    [∀ p, AddCommGroup (C₁ p)] [∀ p, Module k (C₁ p)]
    [∀ p, AddCommGroup (C₂ p)] [∀ p, Module k (C₂ p)]
    (d₁ : ∀ p, C₁ p →ₗ[k] C₁ (p + 1)) (d₂ : ∀ p, C₂ p →ₗ[k] C₂ (p + 1))
    (e : ∀ p, C₁ p ≃ₗ[k] C₂ p)
    (hcomm : ∀ p x, d₂ p (e p x) = e (p + 1) (d₁ p x)) (p : ℕ) :
    (LinearMap.ker (d₁ p) ⧸
      (coboundaries d₁ p).comap (LinearMap.ker (d₁ p)).subtype) ≃ₗ[k]
    (LinearMap.ker (d₂ p) ⧸
      (coboundaries d₂ p).comap (LinearMap.ker (d₂ p)).subtype) := by
  let kerEquiv : LinearMap.ker (d₁ p) ≃ₗ[k] LinearMap.ker (d₂ p) :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨e p x, by rw [LinearMap.mem_ker, hcomm, hx, map_zero]⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨(e p).symm y, by
        apply (e (p + 1)).injective
        rw [← hcomm, (e p).apply_symm_apply, hy, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext ((e p).symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext ((e p).apply_symm_apply y) }
  let B₁ := (coboundaries d₁ p).comap (LinearMap.ker (d₁ p)).subtype
  let B₂ := (coboundaries d₂ p).comap (LinearMap.ker (d₂ p)).subtype
  refine LinearEquiv.ofBijective
    (Submodule.liftQ B₁ (B₂.mkQ.comp kerEquiv.toLinearMap) fun ⟨x, hx⟩ hmem ↦ ?_) ⟨?_, ?_⟩
  · change B₂.mkQ (kerEquiv ⟨x, hx⟩) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    cases p with
    | zero =>
      have hx0 : x = 0 := hmem
      change e 0 x = 0; rw [hx0, map_zero]
    | succ q =>
      obtain ⟨w, hw⟩ := hmem
      exact ⟨e q w, by rw [hcomm, hw]; rfl⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hmem : kerEquiv ⟨x, hx⟩ ∈ B₂ := (Submodule.Quotient.mk_eq_zero _).mp hq
    rw [Submodule.Quotient.mk_eq_zero]
    cases p with
    | zero =>
      have hx0 : e 0 x = 0 := hmem
      exact (e 0).injective (by
        change e 0 x = e 0 0; rw [hx0, map_zero])
    | succ q =>
      obtain ⟨w, hw⟩ := hmem
      exact ⟨(e q).symm w, (e (q + 1)).injective (by
        rw [← hcomm, (e q).apply_symm_apply]; exact hw)⟩
  · intro q
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨Submodule.Quotient.mk (kerEquiv.symm ⟨y, hy⟩), ?_⟩
    change Submodule.Quotient.mk (kerEquiv (kerEquiv.symm ⟨y, hy⟩)) = _
    rw [kerEquiv.apply_symm_apply]

end Helpers

section Kunneth

variable {k : Type u} [Field k]

/-- Transport a tensor product across equalities of degree indices. -/
private def tcast {C₁ C₂ : ℕ → Type u} [∀ p, AddCommGroup (C₁ p)] [∀ p, Module k (C₁ p)]
    [∀ p, AddCommGroup (C₂ p)] [∀ p, Module k (C₂ p)]
    {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) :
    C₁ p₁ ⊗[k] C₂ q₁ ≃ₗ[k] C₁ p₂ ⊗[k] C₂ q₂ := by
  subst hp; subst hq; exact LinearEquiv.refl k _

private lemma tcast_trans {C₁ C₂ : ℕ → Type u} [∀ p, AddCommGroup (C₁ p)] [∀ p, Module k (C₁ p)]
    [∀ p, AddCommGroup (C₂ p)] [∀ p, Module k (C₂ p)]
    {p₁ p₂ p₃ q₁ q₂ q₃ : ℕ} (hp₁ : p₁ = p₂) (hp₂ : p₂ = p₃) (hq₁ : q₁ = q₂) (hq₂ : q₂ = q₃)
    (x : C₁ p₁ ⊗[k] C₂ q₁) :
    tcast (k := k) hp₂ hq₂ (tcast (k := k) hp₁ hq₁ x) =
      tcast (k := k) (hp₁.trans hp₂) (hq₁.trans hq₂) x := by
  subst hp₁; subst hp₂; subst hq₁; subst hq₂; rfl

private lemma tcast_map_left {C₁ C₂ : ℕ → Type u} [∀ p, AddCommGroup (C₁ p)] [∀ p, Module k (C₁ p)]
    [∀ p, AddCommGroup (C₂ p)] [∀ p, Module k (C₂ p)]
    (f : ∀ p, C₁ p →ₗ[k] C₁ (p + 1)) {p₁ p₂ q₁ q₂ : ℕ}
    (hp : p₁ = p₂) (hq : q₁ = q₂) (x : C₁ p₁ ⊗[k] C₂ q₁) :
    tcast (k := k) (congrArg (· + 1) hp) hq (TensorProduct.map (f p₁) LinearMap.id x) =
      TensorProduct.map (f p₂) LinearMap.id (tcast (k := k) hp hq x) := by
  subst hp; subst hq; rfl

private lemma tcast_map_right {C₁ C₂ : ℕ → Type u} [∀ p, AddCommGroup (C₁ p)] [∀ p, Module k (C₁ p)]
    [∀ p, AddCommGroup (C₂ p)] [∀ p, Module k (C₂ p)]
    (d₂ : ∀ q, C₂ q →ₗ[k] C₂ (q + 1)) {p q₁ q₂ : ℕ} (hq : q₁ = q₂) (x : C₁ p ⊗[k] C₂ q₁) :
    tcast (k := k) rfl (congrArg (· + 1) hq) (TensorProduct.map LinearMap.id (d₂ q₁) x) =
      TensorProduct.map LinearMap.id (d₂ q₂) (tcast (k := k) rfl hq x) := by
  subst hq; rfl

private lemma tcast_map_s2 {C₁ C₂ : ℕ → Type u} [∀ p, AddCommGroup (C₁ p)] [∀ p, Module k (C₁ p)]
    [∀ p, AddCommGroup (C₂ p)] [∀ p, Module k (C₂ p)]
    {p : ℕ} (f : C₁ p →ₗ[k] C₁ p) (s₂ : ∀ q, C₂ (q + 1) →ₗ[k] C₂ q) {q₁ q₂ : ℕ}
    (hq : q₁ = q₂) (x : C₁ p ⊗[k] C₂ (q₁ + 1)) :
    tcast (k := k) rfl hq (TensorProduct.map f (s₂ q₁) x) =
      TensorProduct.map f (s₂ q₂) (tcast (k := k) rfl (congrArg (· + 1) hq) x) := by
  subst hq; rfl

private lemma tcast_map_s1 {C₁ C₂ : ℕ → Type u} [∀ p, AddCommGroup (C₁ p)] [∀ p, Module k (C₁ p)]
    [∀ p, AddCommGroup (C₂ p)] [∀ p, Module k (C₂ p)]
    {p : ℕ} (s₁ : C₁ (p + 1) →ₗ[k] C₁ p) {q₁ q₂ : ℕ} (hq : q₁ = q₂) (x : C₁ (p + 1) ⊗[k] C₂ q₁) :
    tcast (k := k) rfl hq (TensorProduct.map s₁ LinearMap.id x) =
      TensorProduct.map s₁ LinearMap.id (tcast (k := k) rfl hq x) := by
  subst hq; rfl

/-- Existence of a linear deformation retraction `(ι, π, s)` realizing each homology of a
cochain complex over a field `k` as a direct summand. -/
private lemma exists_deformation_retract
    (C : ℕ → Type u) [∀ p, AddCommGroup (C p)] [∀ p, Module k (C p)]
    (d : ∀ p, C p →ₗ[k] C (p + 1)) (hd : ∀ p, (d (p + 1)).comp (d p) = 0) :
    let B : ∀ p, Submodule k (C p) := fun | 0 => ⊥ | q + 1 => LinearMap.range (d q)
    let H (p : ℕ) := LinearMap.ker (d p) ⧸ (B p).comap (LinearMap.ker (d p)).subtype
    ∃ (ι : ∀ p, H p →ₗ[k] C p) (π : ∀ p, C p →ₗ[k] H p) (s : ∀ p, C (p + 1) →ₗ[k] C p),
      (∀ p, (d p).comp (ι p) = 0) ∧
      (∀ p, (π (p + 1)).comp (d p) = 0) ∧
      (∀ p, (π p).comp (ι p) = LinearMap.id) ∧
      (∀ x : C 0, s 0 (d 0 x) = x - ι 0 (π 0 x)) ∧
      (∀ p (x : C (p + 1)), d p (s p x) + s (p + 1) (d (p + 1) x) =
        x - ι (p + 1) (π (p + 1) x)) := by
  intro B H
  have hBZ : ∀ p, B p ≤ LinearMap.ker (d p) := fun p ↦ by
    cases p with
    | zero => exact bot_le
    | succ q => rintro _ ⟨x, rfl⟩; exact LinearMap.congr_fun (hd q) x
  choose W hW using fun p ↦ Submodule.exists_isCompl ((B p).comap (LinearMap.ker (d p)).subtype)
  choose L hL using fun p ↦ Submodule.exists_isCompl (LinearMap.ker (d p))
  let qEquiv (p : ℕ) : W p ≃ₗ[k] H p :=
    (((B p).comap (LinearMap.ker (d p)).subtype).quotientEquivOfIsCompl (W p) (hW p)).symm
  let ι (p : ℕ) : H p →ₗ[k] C p :=
    (LinearMap.ker (d p)).subtype.comp ((W p).subtype.comp (qEquiv p).symm.toLinearMap)
  let π (p : ℕ) : C p →ₗ[k] H p :=
    ((B p).comap (LinearMap.ker (d p)).subtype).mkQ.comp
      ((LinearMap.ker (d p)).projectionOnto (L p) (hL p))
  let dEquiv (p : ℕ) : L p ≃ₗ[k] B (p + 1) :=
    LinearEquiv.ofBijective
      (LinearMap.codRestrict (B (p + 1)) ((d p).comp (L p).subtype) fun l ↦ ⟨l.val, rfl⟩)
      ⟨by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        rintro ⟨l, hl⟩ h0
        have hker : l ∈ LinearMap.ker (d p) := congrArg Subtype.val h0
        have hmem : l ∈ LinearMap.ker (d p) ⊓ L p := ⟨hker, hl⟩
        rw [(hL p).inf_eq_bot] at hmem
        exact Subtype.ext hmem,
       by
        rintro ⟨_, x, rfl⟩
        obtain ⟨z, hz, l, hl, hzl⟩ := Submodule.mem_sup.mp
          ((hL p).sup_eq_top ▸ trivial : x ∈ LinearMap.ker (d p) ⊔ L p)
        refine ⟨⟨l, hl⟩, Subtype.ext ?_⟩
        change d p l = d p x; rw [← hzl, map_add, hz, zero_add]⟩
  have hBWL : ∀ p, IsCompl (B (p + 1))
      ((W (p + 1)).map (LinearMap.ker (d (p + 1))).subtype ⊔ L (p + 1)) := fun p ↦ by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxB hxWL
      obtain ⟨w', hw', l, hl, hwl⟩ := Submodule.mem_sup.mp hxWL
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hw'
      have hlZ : l ∈ LinearMap.ker (d (p + 1)) := by
        have := sub_mem (hBZ (p + 1) hxB) w.property
        simpa [← hwl] using this
      have hlm : l ∈ LinearMap.ker (d (p + 1)) ⊓ L (p + 1) := ⟨hlZ, hl⟩
      rw [(hL (p + 1)).inf_eq_bot] at hlm
      have hl0 : l = 0 := hlm
      subst hl0; simp only [add_zero] at hwl
      have hwB : w ∈ (B (p + 1)).comap (LinearMap.ker (d (p + 1))).subtype := by
        change w.val ∈ B (p + 1)
        have hwx : w.val = x := by simpa using hwl
        rwa [hwx]
      have hwm : w ∈ (B (p + 1)).comap (LinearMap.ker (d (p + 1))).subtype ⊓ W (p + 1) :=
        ⟨hwB, hw⟩
      rw [(hW (p + 1)).inf_eq_bot] at hwm
      have hw0 : w = 0 := hwm
      rw [← hwl, hw0]; rfl
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      obtain ⟨z, hz, l, hl, rfl⟩ := Submodule.mem_sup.mp
        ((hL (p + 1)).sup_eq_top ▸ trivial : x ∈ LinearMap.ker (d (p + 1)) ⊔ L (p + 1))
      obtain ⟨b, hb, w, hw, hbw⟩ := Submodule.mem_sup.mp
        ((hW (p + 1)).sup_eq_top ▸ trivial :
          (⟨z, hz⟩ : LinearMap.ker (d (p + 1))) ∈
            (B (p + 1)).comap (LinearMap.ker (d (p + 1))).subtype ⊔ W (p + 1))
      have hval : z = b.val + w.val := congrArg Subtype.val hbw.symm
      rw [show z + l = b.val + (w.val + l) by rw [hval, add_assoc]]
      exact Submodule.add_mem_sup hb (Submodule.add_mem_sup (Submodule.mem_map_of_mem hw) hl)
  let s (p : ℕ) : C (p + 1) →ₗ[k] C p :=
    (L p).subtype.comp ((dEquiv p).symm.toLinearMap.comp
      ((B (p + 1)).projectionOnto _ (hBWL p)))
  refine ⟨ι, π, s, ?_, ?_, ?_, ?_, ?_⟩
  · intro p; apply LinearMap.ext; intro h; exact ((qEquiv p).symm h).val.property
  · intro p; apply LinearMap.ext; intro x
    have hdx : d p x ∈ LinearMap.ker (d (p + 1)) := LinearMap.congr_fun (hd p) x
    change Submodule.Quotient.mk ((LinearMap.ker (d (p + 1))).projectionOnto (L (p + 1))
      (hL (p + 1)) (d p x)) = 0
    rw [Submodule.projectionOnto_apply_of_mem_left (hL (p + 1)) hdx]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
  · intro p; apply LinearMap.ext; intro h
    change Submodule.Quotient.mk ((LinearMap.ker (d p)).projectionOnto (L p) (hL p)
      ((qEquiv p).symm h).val.val) = h
    rw [Submodule.projectionOnto_apply_left (hL p) ((qEquiv p).symm h).val]
    exact (qEquiv p).apply_symm_apply h
  · intro x
    obtain ⟨z, hz, l, hl, rfl⟩ := Submodule.mem_sup.mp
      ((hL 0).sup_eq_top ▸ trivial : x ∈ LinearMap.ker (d 0) ⊔ L 0)
    have hdl : d 0 (z + l) = d 0 l := by
      have hz0 : d 0 z = 0 := hz
      exact (map_add (d 0) z l).trans ((congrArg (· + d 0 l) hz0).trans (zero_add _))
    have hs : s 0 (d 0 l) = l := by
      change ((dEquiv 0).symm ((B 1).projectionOnto _ (hBWL 0) (d 0 l))).val = l
      rw [Submodule.projectionOnto_apply_of_mem_left (hBWL 0) ⟨l, rfl⟩]
      exact congrArg Subtype.val ((dEquiv 0).symm_apply_apply ⟨l, hl⟩)
    have hιπ : ι 0 (π 0 (z + l)) = z := by
      have hπz : π 0 (z + l) = Submodule.Quotient.mk ⟨z, hz⟩ := by
        change Submodule.Quotient.mk ((LinearMap.ker (d 0)).projectionOnto (L 0) (hL 0)
          (z + l)) = _
        rw [map_add, Submodule.projectionOnto_apply_of_mem_left (hL 0) hz,
          Submodule.projectionOnto_apply_of_mem_right (hL 0) hl, add_zero]
      rw [hπz]
      obtain ⟨b, hb, w, hw, hbw⟩ := Submodule.mem_sup.mp
        ((hW 0).sup_eq_top ▸ trivial :
          (⟨z, hz⟩ : LinearMap.ker (d 0)) ∈
            (B 0).comap (LinearMap.ker (d 0)).subtype ⊔ W 0)
      have hb0 : b = 0 := Subtype.ext (by simpa [B] using hb)
      subst hb0; simp only [zero_add] at hbw
      have hq : (qEquiv 0).symm (Submodule.Quotient.mk ⟨z, hz⟩) = ⟨w, hw⟩ :=
        (qEquiv 0).symm_apply_eq.mpr (by
          change Submodule.Quotient.mk ⟨z, hz⟩ = Submodule.Quotient.mk w; rw [hbw])
      change ((qEquiv 0).symm (Submodule.Quotient.mk ⟨z, hz⟩)).val.val = z
      rw [hq]; exact congrArg Subtype.val hbw
    rw [hdl, hs, hιπ]; abel
  · intro p x
    obtain ⟨z, hz, l, hl, rfl⟩ := Submodule.mem_sup.mp
      ((hL (p + 1)).sup_eq_top ▸ trivial : x ∈ LinearMap.ker (d (p + 1)) ⊔ L (p + 1))
    obtain ⟨b, hb, w, hw, hbw⟩ := Submodule.mem_sup.mp
      ((hW (p + 1)).sup_eq_top ▸ trivial :
        (⟨z, hz⟩ : LinearMap.ker (d (p + 1))) ∈
          (B (p + 1)).comap (LinearMap.ker (d (p + 1))).subtype ⊔ W (p + 1))
    have hx_eq : z + l = b.val + (w.val + l) := by
      rw [show z = b.val + w.val from congrArg Subtype.val hbw.symm, add_assoc]
    rw [hx_eq]
    have hds_b : d p (s p b.val) = b.val := by
      change d p ((dEquiv p).symm ((B (p + 1)).projectionOnto _ (hBWL p) b.val)).val = b.val
      have hb' : b.val ∈ B (p + 1) := hb
      rw [Submodule.projectionOnto_apply_of_mem_left (hBWL p) hb']
      exact congrArg Subtype.val ((dEquiv p).apply_symm_apply ⟨b.val, hb'⟩)
    have hs_wl : s p (w.val + l) = 0 := by
      have hmem : w.val + l ∈ (W (p + 1)).map (LinearMap.ker (d (p + 1))).subtype ⊔ L (p + 1) :=
        Submodule.add_mem_sup (Submodule.mem_map_of_mem hw) hl
      change ((dEquiv p).symm ((B (p + 1)).projectionOnto _ (hBWL p) (w.val + l))).val = 0
      rw [Submodule.projectionOnto_apply_of_mem_right (hBWL p) hmem, map_zero]; rfl
    have hsd_l : s (p + 1) (d (p + 1) l) = l := by
      change ((dEquiv (p + 1)).symm ((B (p + 2)).projectionOnto _ (hBWL (p + 1))
        (d (p + 1) l))).val = l
      rw [Submodule.projectionOnto_apply_of_mem_left (hBWL (p + 1)) ⟨l, rfl⟩]
      exact congrArg Subtype.val ((dEquiv (p + 1)).symm_apply_apply ⟨l, hl⟩)
    have hιπ : ι (p + 1) (π (p + 1) (b.val + (w.val + l))) = w.val := by
      have hπv : π (p + 1) (b.val + (w.val + l)) = Submodule.Quotient.mk w := by
        change Submodule.Quotient.mk ((LinearMap.ker (d (p + 1))).projectionOnto (L (p + 1))
          (hL (p + 1)) (b.val + (w.val + l))) = _
        rw [map_add, map_add, Submodule.projectionOnto_apply_left (hL (p + 1)) b,
          Submodule.projectionOnto_apply_left (hL (p + 1)) w,
          Submodule.projectionOnto_apply_of_mem_right (hL (p + 1)) hl, add_zero,
          Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero _).mpr hb, zero_add]
      rw [hπv]
      change ((qEquiv (p + 1)).symm (qEquiv (p + 1) ⟨w, hw⟩)).val.val = w.val
      rw [(qEquiv (p + 1)).symm_apply_apply]
    have hdb : d (p + 1) b.val = 0 := b.property
    have hdw : d (p + 1) w.val = 0 := w.property
    have hds_wl : d p (s p (w.val + l)) = 0 := by rw [hs_wl, map_zero]
    rw [map_add (s p), map_add (d p) (s p b.val) (s p (w.val + l)), hds_b, hds_wl, add_zero,
      map_add (d (p + 1)) b.val (w.val + l), map_add (d (p + 1)) w.val l,
      hdb, hdw, zero_add, zero_add, hsd_l, hιπ]; abel

/-- Differential of the tensor product of two `ℕ`-indexed cochain complexes. -/
private def tensorDiff {C₁ C₂ : ℕ → Type u}
    [∀ p, AddCommGroup (C₁ p)] [∀ p, Module k (C₁ p)]
    [∀ p, AddCommGroup (C₂ p)] [∀ p, Module k (C₂ p)]
    (d₁ : ∀ p, C₁ p →ₗ[k] C₁ (p + 1)) (d₂ : ∀ p, C₂ p →ₗ[k] C₂ (p + 1)) (m : ℕ) :
    (∀ p : Fin (m + 1), C₁ p.val ⊗[k] C₂ (m - p.val)) →ₗ[k]
    (∀ p : Fin (m + 2), C₁ p.val ⊗[k] C₂ (m + 1 - p.val)) where
  toFun t r :=
    (if h : 0 < r.val then
      tcast (k := k) (by omega : r.val - 1 + 1 = r.val)
        (by omega : m - (r.val - 1) = m + 1 - r.val)
        (TensorProduct.map (d₁ (r.val - 1)) LinearMap.id (t ⟨r.val - 1, by omega⟩))
     else 0) +
    (if h : r.val ≤ m then
      (-1 : k) ^ r.val •
        tcast (k := k) rfl (by omega : m - r.val + 1 = m + 1 - r.val)
          (TensorProduct.map LinearMap.id (d₂ (m - r.val)) (t ⟨r.val, by omega⟩))
     else 0)
  map_add' x y := by
    funext r
    simp only [Pi.add_apply]
    by_cases h1 : 0 < r.val <;> by_cases h2 : r.val ≤ m <;>
      simp only [h1, h2, ↓reduceDIte, map_add, smul_add, add_zero, zero_add]
    exact add_add_add_comm _ _ _ _
  map_smul' c x := by
    funext r
    simp only [Pi.smul_apply, RingHom.id_apply]
    by_cases h1 : 0 < r.val <;> by_cases h2 : r.val ≤ m <;>
      simp only [h1, h2, ↓reduceDIte, map_smul, smul_add, smul_zero, add_zero, zero_add,
        smul_comm ((-1 : k) ^ r.val) c]

/-- Component accessor for the tensor-product complex indexed by `(p, q)` with `p + q = m`. -/
private def tget {C₁ C₂ : ℕ → Type u}
    [∀ p, AddCommGroup (C₁ p)] [∀ p, Module k (C₁ p)]
    [∀ p, AddCommGroup (C₂ p)] [∀ p, Module k (C₂ p)]
    {m : ℕ} (t : ∀ p : Fin (m + 1), C₁ p.val ⊗[k] C₂ (m - p.val))
    (p q : ℕ) (h : p + q = m) : C₁ p ⊗[k] C₂ q :=
  tcast (k := k) rfl (by omega : m - p = q) (t ⟨p, by omega⟩)

/-- Contracting homotopy on the tensor-product complex induced by `(ι₁, π₁, s₁)` and `s₂`. -/
private def tensorHomotopy {C₁ C₂ : ℕ → Type u}
    [∀ p, AddCommGroup (C₁ p)] [∀ p, Module k (C₁ p)]
    [∀ p, AddCommGroup (C₂ p)] [∀ p, Module k (C₂ p)]
    (P₁ : ∀ p, C₁ p →ₗ[k] C₁ p)
    (s₁ : ∀ p, C₁ (p + 1) →ₗ[k] C₁ p) (s₂ : ∀ q, C₂ (q + 1) →ₗ[k] C₂ q) (m : ℕ) :
    (∀ p : Fin (m + 2), C₁ p.val ⊗[k] C₂ (m + 1 - p.val)) →ₗ[k]
    (∀ p : Fin (m + 1), C₁ p.val ⊗[k] C₂ (m - p.val)) where
  toFun t r :=
    tcast (k := k) rfl (by omega : m + 1 - (r.val + 1) = m - r.val)
      (TensorProduct.map (s₁ r.val) LinearMap.id (t ⟨r.val + 1, by omega⟩)) +
    (-1 : k) ^ r.val •
      TensorProduct.map (P₁ r.val) (s₂ (m - r.val))
        (tcast (k := k) rfl (by omega : m + 1 - r.val = m - r.val + 1)
          (t ⟨r.val, by omega⟩))
  map_add' x y := by
    funext r
    simp only [Pi.add_apply, map_add, smul_add]
    exact add_add_add_comm _ _ _ _
  map_smul' c x := by
    funext r
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul, smul_add,
      smul_comm ((-1 : k) ^ r.val) c]

private lemma tget_dT_zero_succ {C₁ C₂ : ℕ → Type u}
    [∀ p, AddCommGroup (C₁ p)] [∀ p, Module k (C₁ p)]
    [∀ p, AddCommGroup (C₂ p)] [∀ p, Module k (C₂ p)]
    (d₁ : ∀ p, C₁ p →ₗ[k] C₁ (p + 1)) (d₂ : ∀ q, C₂ q →ₗ[k] C₂ (q + 1))
    {m q : ℕ} (t : ∀ p : Fin (m + 1), C₁ p.val ⊗[k] C₂ (m - p.val)) (h : 0 + (q + 1) = m + 1) :
    tget (tensorDiff d₁ d₂ m t) 0 (q + 1) h =
      TensorProduct.map LinearMap.id (d₂ q) (tget t 0 q (by omega)) := by
  dsimp only [tget, tensorDiff, LinearMap.coe_mk, AddHom.coe_mk]
  have hm : 0 ≤ m := Nat.zero_le m
  simp only [Nat.lt_irrefl, ↓reduceDIte, zero_add, hm, pow_zero, one_smul, tcast_trans]
  exact tcast_map_right d₂ (by omega : m - 0 = q) (t ⟨0, by omega⟩)

private lemma tget_dT_succ_zero {C₁ C₂ : ℕ → Type u}
    [∀ p, AddCommGroup (C₁ p)] [∀ p, Module k (C₁ p)]
    [∀ p, AddCommGroup (C₂ p)] [∀ p, Module k (C₂ p)]
    (d₁ : ∀ p, C₁ p →ₗ[k] C₁ (p + 1)) (d₂ : ∀ q, C₂ q →ₗ[k] C₂ (q + 1))
    {m p : ℕ} (t : ∀ r : Fin (m + 1), C₁ r.val ⊗[k] C₂ (m - r.val)) (h : (p + 1) + 0 = m + 1) :
    tget (tensorDiff d₁ d₂ m t) (p + 1) 0 h =
      TensorProduct.map (d₁ p) LinearMap.id (tget t p 0 (by omega)) := by
  dsimp only [tget, tensorDiff, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : 0 < p + 1 := Nat.succ_pos p
  have h2 : ¬(p + 1 ≤ m) := by omega
  simp only [h1, h2, ↓reduceDIte, add_zero, tcast_trans]
  exact tcast_map_left d₁ (rfl : p = p) (by omega : m - p = 0) (t ⟨p, by omega⟩)

private lemma tget_dT_succ_succ {C₁ C₂ : ℕ → Type u}
    [∀ p, AddCommGroup (C₁ p)] [∀ p, Module k (C₁ p)]
    [∀ p, AddCommGroup (C₂ p)] [∀ p, Module k (C₂ p)]
    (d₁ : ∀ p, C₁ p →ₗ[k] C₁ (p + 1)) (d₂ : ∀ q, C₂ q →ₗ[k] C₂ (q + 1))
    {m p q : ℕ} (t : ∀ r : Fin (m + 1), C₁ r.val ⊗[k] C₂ (m - r.val))
    (h : (p + 1) + (q + 1) = m + 1) :
    tget (tensorDiff d₁ d₂ m t) (p + 1) (q + 1) h =
      TensorProduct.map (d₁ p) LinearMap.id (tget t p (q + 1) (by omega)) +
      (-1 : k) ^ (p + 1) •
        TensorProduct.map LinearMap.id (d₂ q) (tget t (p + 1) q (by omega)) := by
  dsimp only [tget, tensorDiff, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : 0 < p + 1 := Nat.succ_pos p
  have h2 : p + 1 ≤ m := by omega
  simp only [h1, h2, ↓reduceDIte, map_add, map_smul, tcast_trans]
  congr 1
  · exact tcast_map_left d₁ (rfl : p = p) (by omega : m - p = q + 1) (t ⟨p, by omega⟩)
  · congr 1
    exact tcast_map_right d₂ (by omega : m - (p + 1) = q) (t ⟨p + 1, by omega⟩)

private lemma tget_sT {C₁ C₂ : ℕ → Type u}
    [∀ p, AddCommGroup (C₁ p)] [∀ p, Module k (C₁ p)]
    [∀ p, AddCommGroup (C₂ p)] [∀ p, Module k (C₂ p)]
    (P₁ : ∀ p, C₁ p →ₗ[k] C₁ p)
    (s₁ : ∀ p, C₁ (p + 1) →ₗ[k] C₁ p) (s₂ : ∀ q, C₂ (q + 1) →ₗ[k] C₂ q)
    {m p q : ℕ} (t : ∀ r : Fin (m + 2), C₁ r.val ⊗[k] C₂ (m + 1 - r.val)) (h : p + q = m) :
    tget (tensorHomotopy P₁ s₁ s₂ m t) p q h =
      TensorProduct.map (s₁ p) LinearMap.id (tget t (p + 1) q (by omega)) +
      (-1 : k) ^ p • TensorProduct.map (P₁ p) (s₂ q) (tget t p (q + 1) (by omega)) := by
  dsimp only [tget, tensorHomotopy, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [map_add, map_smul, tcast_trans]
  congr 1
  · exact tcast_map_s1 (s₁ p) (by omega : m + 1 - (p + 1) = q) (t ⟨p + 1, by omega⟩)
  · congr 1
    rw [tcast_map_s2 (P₁ p) s₂ (by omega : m - p = q), tcast_trans]

private lemma tmap_tmap {M₁ M₂ M₃ N₁ N₂ N₃ : Type u}
    [AddCommGroup M₁] [Module k M₁] [AddCommGroup M₂] [Module k M₂]
    [AddCommGroup M₃] [Module k M₃] [AddCommGroup N₁] [Module k N₁]
    [AddCommGroup N₂] [Module k N₂] [AddCommGroup N₃] [Module k N₃]
    (f₁ : M₂ →ₗ[k] M₃) (g₁ : N₂ →ₗ[k] N₃) (f₂ : M₁ →ₗ[k] M₂) (g₂ : N₁ →ₗ[k] N₂)
    (x : M₁ ⊗[k] N₁) :
    TensorProduct.map f₁ g₁ (TensorProduct.map f₂ g₂ x) =
      TensorProduct.map (f₁.comp f₂) (g₁.comp g₂) x :=
  LinearMap.congr_fun (TensorProduct.map_comp f₁ g₁ f₂ g₂).symm x

/-- Homotopy identity `dT sT + sT dT = id - ιT πT` in positive total degree `m + 1`. -/
private lemma tensorComplex_homotopy {C₁ C₂ : ℕ → Type u}
    [∀ p, AddCommGroup (C₁ p)] [∀ p, Module k (C₁ p)]
    [∀ p, AddCommGroup (C₂ p)] [∀ p, Module k (C₂ p)]
    (d₁ : ∀ p, C₁ p →ₗ[k] C₁ (p + 1)) (d₂ : ∀ q, C₂ q →ₗ[k] C₂ (q + 1))
    (P₁ : ∀ p, C₁ p →ₗ[k] C₁ p) (P₂ : ∀ q, C₂ q →ₗ[k] C₂ q)
    (s₁ : ∀ p, C₁ (p + 1) →ₗ[k] C₁ p) (s₂ : ∀ q, C₂ (q + 1) →ₗ[k] C₂ q)
    (hkillL : ∀ p, (d₁ p).comp (P₁ p) = 0)
    (hkillR : ∀ p, (P₁ (p + 1)).comp (d₁ p) = 0)
    (hs₁0 : ∀ x : C₁ 0, s₁ 0 (d₁ 0 x) = x - P₁ 0 x)
    (hs₁ : ∀ p (x : C₁ (p + 1)), d₁ p (s₁ p x) + s₁ (p + 1) (d₁ (p + 1) x) = x - P₁ (p + 1) x)
    (hs₂0 : ∀ y : C₂ 0, s₂ 0 (d₂ 0 y) = y - P₂ 0 y)
    (hs₂ : ∀ q (y : C₂ (q + 1)), d₂ q (s₂ q y) + s₂ (q + 1) (d₂ (q + 1) y) = y - P₂ (q + 1) y)
    {m p q : ℕ} (t : ∀ r : Fin (m + 2), C₁ r.val ⊗[k] C₂ (m + 1 - r.val)) (h : p + q = m + 1) :
    tget (tensorDiff d₁ d₂ m (tensorHomotopy P₁ s₁ s₂ m t)) p q h +
      tget (tensorHomotopy P₁ s₁ s₂ (m + 1) (tensorDiff d₁ d₂ (m + 1) t)) p q h =
      tget t p q h - TensorProduct.map (P₁ p) (P₂ q) (tget t p q h) := by
  have hsq : ∀ n : ℕ, (-1 : k) ^ n * (-1 : k) ^ n = 1 := fun n ↦ by
    rw [← mul_pow]; norm_num
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q =>
      rw [tget_dT_zero_succ d₁ d₂ _ h, tget_sT P₁ s₁ s₂ t (by omega : 0 + q = m),
        tget_sT P₁ s₁ s₂ _ h, tget_dT_succ_succ d₁ d₂ t (by omega : 1 + (q + 1) = m + 2),
        tget_dT_zero_succ d₁ d₂ t (by omega : 0 + (q + 2) = m + 2)]
      simp only [map_add, map_neg, pow_zero, one_smul, zero_add, pow_one, neg_one_smul, tmap_tmap]
      simp only [LinearMap.comp_id, LinearMap.id_comp]
      have hregroup : ∀ {M : Type u} [AddCommGroup M] (a b c d : M),
          a + b + (c + -a + d) = c + (b + d) := fun _ _ _ _ ↦ by abel
      rw [hregroup]
      refine TensorProduct.inductionOn (tget t 0 (q + 1) h)
        (fun x y ↦ ?_) (fun _ _ hx hy ↦ by
          have hadd : ∀ {M : Type u} [AddCommGroup M] {a₁ a₂ b₁ b₂ c₁ c₂ : M},
              a₁ = b₁ - c₁ → a₂ = b₂ - c₂ → a₁ + a₂ = b₁ + b₂ - (c₁ + c₂) :=
            fun h₁ h₂ ↦ by rw [h₁, h₂]; abel
          simp only [map_add]
          rw [show ∀ {M : Type u} [AddCommGroup M] (u₁ u₂ v₁ v₂ w₁ w₂ : M),
              u₁ + u₂ + (v₁ + v₂ + (w₁ + w₂)) =
                (u₁ + (v₁ + w₁)) + (u₂ + (v₂ + w₂)) from fun _ _ _ _ _ _ ↦ by abel]
          exact hadd hx hy)
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply, hs₁0 x,
        TensorProduct.sub_tmul, ← TensorProduct.tmul_add, hs₂ q y, TensorProduct.tmul_sub]
      abel
  | succ p =>
    cases q with
    | zero =>
      rw [tget_dT_succ_zero d₁ d₂ _ h, tget_sT P₁ s₁ s₂ t (by omega : p + 0 = m),
        tget_sT P₁ s₁ s₂ _ h, tget_dT_succ_zero d₁ d₂ t (by omega : (p + 2) + 0 = m + 2),
        tget_dT_succ_succ d₁ d₂ t (by omega : (p + 1) + 1 = m + 2)]
      simp only [map_add, map_smul, smul_smul, hsq, one_smul,
        tmap_tmap, hkillL, hkillR, TensorProduct.map_zero_left, LinearMap.zero_apply,
        smul_zero, add_zero, zero_add]
      simp only [LinearMap.comp_id]
      refine TensorProduct.inductionOn (tget t (p + 1) 0 h)
        (fun x y ↦ ?_) (fun _ _ hx hy ↦ by
          simp only [map_add]
          have hadd := congrArg₂ (· + ·) hx hy
          rw [sub_add_sub_comm] at hadd
          rw [← hadd]; abel)
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply, hs₂0 y,
        TensorProduct.tmul_sub, ← add_assoc, ← TensorProduct.add_tmul, hs₁ p x,
        TensorProduct.sub_tmul]
      abel
    | succ q =>
      rw [tget_dT_succ_succ d₁ d₂ _ h, tget_sT P₁ s₁ s₂ t (by omega : p + (q + 1) = m),
        tget_sT P₁ s₁ s₂ t (by omega : (p + 1) + q = m), tget_sT P₁ s₁ s₂ _ h,
        tget_dT_succ_succ d₁ d₂ t (by omega : (p + 2) + (q + 1) = m + 2),
        tget_dT_succ_succ d₁ d₂ t (by omega : (p + 1) + (q + 2) = m + 2)]
      simp only [map_add, map_smul, smul_add, smul_smul, hsq, one_smul,
        tmap_tmap, hkillL, hkillR, TensorProduct.map_zero_left, LinearMap.zero_apply,
        smul_zero, add_zero, zero_add]
      simp only [LinearMap.comp_id, LinearMap.id_comp]
      have hsign : (-1 : k) ^ (p + 2) = -(-1 : k) ^ (p + 1) := by rw [pow_succ]; ring
      rw [hsign, neg_smul]
      have hregroup : ∀ {M : Type u} [AddCommGroup M] (a b c d e : M),
          a + (b + c) + (d + -b + e) = (a + d) + (c + e) := fun _ _ _ _ _ ↦ by abel
      rw [hregroup]
      refine TensorProduct.inductionOn (tget t (p + 1) (q + 1) h)
        (fun x y ↦ ?_) (fun _ _ hx hy ↦ by
          simp only [map_add]
          have hadd := congrArg₂ (· + ·) hx hy
          rw [sub_add_sub_comm] at hadd
          rw [← hadd]; abel)
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply,
        ← TensorProduct.add_tmul, ← TensorProduct.tmul_add, hs₁ p x, hs₂ q y,
        TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel

/-- Finite-dimensional Künneth formula over a field `k`. -/
private theorem kunneth_finrank
    (C₁ C₂ : ℕ → Type u)
    [∀ p, AddCommGroup (C₁ p)] [∀ p, Module k (C₁ p)] [∀ p, Module.Finite k (C₁ p)]
    [∀ p, AddCommGroup (C₂ p)] [∀ p, Module k (C₂ p)] [∀ p, Module.Finite k (C₂ p)]
    (d₁ : ∀ p, C₁ p →ₗ[k] C₁ (p + 1)) (hd₁ : ∀ p, (d₁ (p + 1)).comp (d₁ p) = 0)
    (d₂ : ∀ p, C₂ p →ₗ[k] C₂ (p + 1)) (hd₂ : ∀ p, (d₂ (p + 1)).comp (d₂ p) = 0) (n : ℕ) :
    let B₁ : ∀ p, Submodule k (C₁ p) := fun | 0 => ⊥ | q + 1 => LinearMap.range (d₁ q)
    let B₂ : ∀ p, Submodule k (C₂ p) := fun | 0 => ⊥ | q + 1 => LinearMap.range (d₂ q)
    let H₁ (p : ℕ) := LinearMap.ker (d₁ p) ⧸ (B₁ p).comap (LinearMap.ker (d₁ p)).subtype
    let H₂ (p : ℕ) := LinearMap.ker (d₂ p) ⧸ (B₂ p).comap (LinearMap.ker (d₂ p)).subtype
    let dT := tensorDiff d₁ d₂
    let BT : ∀ m, Submodule k (∀ p : Fin (m + 1), C₁ p.val ⊗[k] C₂ (m - p.val)) :=
      fun | 0 => ⊥ | m + 1 => LinearMap.range (dT m)
    Module.finrank k (LinearMap.ker (dT n) ⧸ (BT n).comap (LinearMap.ker (dT n)).subtype) =
      ∑ p : Fin (n + 1), Module.finrank k (H₁ p.val) * Module.finrank k (H₂ (n - p.val)) := by
  intro B₁ B₂ H₁ H₂ dT BT
  obtain ⟨ι₁, π₁, s₁, hι₁, hπ₁, hπι₁, hs₁0, hs₁⟩ := exists_deformation_retract C₁ d₁ hd₁
  obtain ⟨ι₂, π₂, s₂, hι₂, hπ₂, hπι₂, hs₂0, hs₂⟩ := exists_deformation_retract C₂ d₂ hd₂
  let HT (m : ℕ) := ∀ p : Fin (m + 1), H₁ p.val ⊗[k] H₂ (m - p.val)
  let T (m : ℕ) := ∀ p : Fin (m + 1), C₁ p.val ⊗[k] C₂ (m - p.val)
  let ιT (m : ℕ) : HT m →ₗ[k] T m :=
    { toFun := fun h p ↦ TensorProduct.map (ι₁ p.val) (ι₂ (m - p.val)) (h p)
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun r h ↦ funext fun p ↦
        (TensorProduct.map (ι₁ p.val) (ι₂ (m - p.val))).map_smul r (h p) }
  let πT (m : ℕ) : T m →ₗ[k] HT m :=
    { toFun := fun t p ↦ TensorProduct.map (π₁ p.val) (π₂ (m - p.val)) (t p)
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun r t ↦ funext fun p ↦
        (TensorProduct.map (π₁ p.val) (π₂ (m - p.val))).map_smul r (t p) }
  let sT := tensorHomotopy (fun p ↦ (ι₁ p).comp (π₁ p)) s₁ s₂
  have hπT_ιT : ∀ m, (πT m).comp (ιT m) = LinearMap.id := fun m ↦ by
    apply LinearMap.ext; intro h; funext p
    change TensorProduct.map (π₁ p.val) (π₂ (m - p.val))
      (TensorProduct.map (ι₁ p.val) (ι₂ (m - p.val)) (h p)) = h p
    rw [tmap_tmap, hπι₁, hπι₂, TensorProduct.map_id]; rfl
  have hdT_ιT : ∀ m, (dT m).comp (ιT m) = 0 := fun m ↦ by
    apply LinearMap.ext; intro h; funext r
    dsimp only [dT, ιT, tensorDiff, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.zero_apply, Pi.zero_apply]
    have h1 : (if h1 : 0 < r.val then
        tcast (k := k) (by omega : r.val - 1 + 1 = r.val)
          (by omega : m - (r.val - 1) = m + 1 - r.val)
          (TensorProduct.map (d₁ (r.val - 1)) LinearMap.id
            (TensorProduct.map (ι₁ (r.val - 1)) (ι₂ (m - (r.val - 1)))
              (h ⟨r.val - 1, by omega⟩))) else 0) = 0 := by
      split_ifs with h1
      · rw [tmap_tmap, hι₁, LinearMap.id_comp,
          TensorProduct.map_zero_left, LinearMap.zero_apply, map_zero]
      · rfl
    have h2 : (if h2 : r.val ≤ m then
        (-1 : k) ^ r.val • tcast (k := k) rfl (by omega : m - r.val + 1 = m + 1 - r.val)
          (TensorProduct.map LinearMap.id (d₂ (m - r.val))
            (TensorProduct.map (ι₁ r.val) (ι₂ (m - r.val)) (h ⟨r.val, by omega⟩))) else 0) = 0 := by
      split_ifs with h2
      · rw [tmap_tmap, LinearMap.id_comp, hι₂]
        simp only [TensorProduct.map_zero_right, LinearMap.zero_apply, map_zero, smul_zero]
      · rfl
    rw [h1, h2, add_zero]
  have hπT_dT : ∀ m, (πT (m + 1)).comp (dT m) = 0 := fun m ↦ by
    apply LinearMap.ext; intro t; funext r
    rcases r with ⟨rv, hrv⟩
    change TensorProduct.map (π₁ rv) (π₂ (m + 1 - rv)) (dT m t ⟨rv, hrv⟩) = 0
    cases rv with
    | zero =>
      have hg := tget_dT_zero_succ d₁ d₂ t (by omega : 0 + (m + 1) = m + 1)
      change TensorProduct.map (π₁ 0) (π₂ (m + 1)) (tget (dT m t) 0 (m + 1) (by omega)) = 0
      rw [hg, tmap_tmap, LinearMap.comp_id, hπ₂, TensorProduct.map_zero_right, LinearMap.zero_apply]
    | succ p =>
      by_cases hle : p + 1 ≤ m
      · obtain ⟨q', hq'⟩ : ∃ q', m - p = q' + 1 := ⟨m - p - 1, by omega⟩
        have hgoal : ∀ (r : ℕ) (hr : r = m - p) (hr' : (p + 1) + r = m + 1),
            TensorProduct.map (π₁ (p + 1)) (π₂ r) (tget (dT m t) (p + 1) r hr') = 0 := by
          intro r hr hr'
          have hrq : r = q' + 1 := hr.trans hq'
          subst hrq
          rw [tget_dT_succ_succ d₁ d₂ t hr', map_add, map_smul,
            tmap_tmap, hπ₁, TensorProduct.map_zero_left, LinearMap.zero_apply,
            tmap_tmap, LinearMap.comp_id, hπ₂, TensorProduct.map_zero_right,
            LinearMap.zero_apply, smul_zero, add_zero]
        exact hgoal (m + 1 - (p + 1)) (Nat.succ_sub_succ m p) (by omega)
      · have hp_eq : p = m := by omega
        subst p
        have hgoal : ∀ (r : ℕ) (hr : r = 0) (hr' : (m + 1) + r = m + 1),
            TensorProduct.map (π₁ (m + 1)) (π₂ r) (tget (dT m t) (m + 1) r hr') = 0 := by
          intro r hr hr'; subst hr
          rw [tget_dT_succ_zero d₁ d₂ t hr', tmap_tmap, hπ₁,
            TensorProduct.map_zero_left, LinearMap.zero_apply]
        exact hgoal (m + 1 - (m + 1)) (Nat.sub_self _) (by omega)
  have hhom : ∀ (t : T n), dT n t = 0 →
      (match n with | 0 => 0 | m + 1 => dT m (sT m t)) = t - ιT n (πT n t) := by
    intro t ht
    cases n with
    | zero =>
      funext r
      have hr : r = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp r.isLt)
      subst hr
      have ht0 : TensorProduct.map (d₁ 0) LinearMap.id (t ⟨0, Nat.zero_lt_succ 0⟩) = 0 := by
        simpa [dT, tensorDiff] using congrFun ht ⟨1, by omega⟩
      have ht1 : TensorProduct.map LinearMap.id (d₂ 0) (t ⟨0, Nat.zero_lt_succ 0⟩) = 0 := by
        simpa [dT, tensorDiff] using congrFun ht ⟨0, by omega⟩
      have hcalc : t ⟨0, Nat.zero_lt_succ 0⟩ -
          TensorProduct.map ((ι₁ 0).comp (π₁ 0)) ((ι₂ 0).comp (π₂ 0))
            (t ⟨0, Nat.zero_lt_succ 0⟩) =
          TensorProduct.map (s₁ 0) LinearMap.id
            (TensorProduct.map (d₁ 0) LinearMap.id (t ⟨0, Nat.zero_lt_succ 0⟩)) +
          TensorProduct.map ((ι₁ 0).comp (π₁ 0)) (s₂ 0)
            (TensorProduct.map LinearMap.id (d₂ 0) (t ⟨0, Nat.zero_lt_succ 0⟩)) := by
        rw [tmap_tmap, tmap_tmap, LinearMap.comp_id, LinearMap.comp_id]
        refine TensorProduct.inductionOn (t ⟨0, Nat.zero_lt_succ 0⟩)
          (fun x y ↦ ?_) (fun _ _ hx hy ↦ by
            simp only [map_add]
            apply sub_eq_zero.mp
            rw [← sub_eq_zero.mpr (congrArg₂ (· + ·) hx hy)]
            abel)
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply,
          hs₁0 x, hs₂0 y, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
        abel
      rw [ht0, ht1, map_zero, map_zero, add_zero] at hcalc
      change 0 = t ⟨0, Nat.zero_lt_succ 0⟩ -
        TensorProduct.map (ι₁ 0) (ι₂ 0) (TensorProduct.map (π₁ 0) (π₂ 0)
          (t ⟨0, Nat.zero_lt_succ 0⟩))
      rw [tmap_tmap]; exact hcalc.symm
    | succ m =>
      funext r
      have hkillL : ∀ p, (d₁ p).comp ((ι₁ p).comp (π₁ p)) = 0 := fun p ↦ by
        rw [← LinearMap.comp_assoc, hι₁, LinearMap.zero_comp]
      have hkillR : ∀ p, ((ι₁ (p + 1)).comp (π₁ (p + 1))).comp (d₁ p) = 0 := fun p ↦ by
        rw [LinearMap.comp_assoc, hπ₁, LinearMap.comp_zero]
      have hstep := tensorComplex_homotopy d₁ d₂
        (fun p ↦ (ι₁ p).comp (π₁ p)) (fun q ↦ (ι₂ q).comp (π₂ q)) s₁ s₂
        hkillL hkillR hs₁0 hs₁ hs₂0 hs₂ t (by omega : r.val + (m + 1 - r.val) = m + 1)
      have ht0 : tensorDiff d₁ d₂ (m + 1) t = 0 := ht
      rw [ht0, map_zero] at hstep
      change dT m (sT m t) r = t r - TensorProduct.map (ι₁ r.val) (ι₂ (m + 1 - r.val))
        (TensorProduct.map (π₁ r.val) (π₂ (m + 1 - r.val)) (t r))
      rw [tmap_tmap]
      have hstep' : dT m (sT m t) r + 0 =
          t r - TensorProduct.map ((ι₁ r.val).comp (π₁ r.val))
            ((ι₂ (m + 1 - r.val)).comp (π₂ (m + 1 - r.val))) (t r) := hstep
      rwa [add_zero] at hstep'
  have hfin : Module.finrank k
      (LinearMap.ker (dT n) ⧸ (BT n).comap (LinearMap.ker (dT n)).subtype) =
      Module.finrank k (HT n) := by
    let f : HT n →ₗ[k] LinearMap.ker (dT n) ⧸ (BT n).comap (LinearMap.ker (dT n)).subtype :=
      ((BT n).comap (LinearMap.ker (dT n)).subtype).mkQ.comp
        (LinearMap.codRestrict (LinearMap.ker (dT n)) (ιT n) fun h ↦
          LinearMap.congr_fun (hdT_ιT n) h)
    refine (LinearEquiv.ofBijective f ⟨?_, ?_⟩).symm.finrank_eq
    · rw [injective_iff_map_eq_zero]
      intro h hh
      change Submodule.Quotient.mk
          (⟨ιT n h, LinearMap.congr_fun (hdT_ιT n) h⟩ : LinearMap.ker (dT n)) = 0 at hh
      have hmem : ιT n h ∈ BT n :=
        (Submodule.Quotient.mk_eq_zero ((BT n).comap (LinearMap.ker (dT n)).subtype)).mp hh
      have hzero : πT n (ιT n h) = 0 := by
        cases n with
        | zero =>
          have h0 : ιT 0 h = 0 := hmem
          rw [h0, map_zero]
        | succ m =>
          obtain ⟨w, hw⟩ := hmem; rw [← hw]; exact LinearMap.congr_fun (hπT_dT m) w
      have hpi := LinearMap.congr_fun (hπT_ιT n) h
      change πT n (ιT n h) = h at hpi
      rwa [hpi] at hzero
    · intro q
      obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      refine ⟨πT n z, ?_⟩
      change Submodule.Quotient.mk
          (⟨ιT n (πT n z), LinearMap.congr_fun (hdT_ιT n) (πT n z)⟩ : LinearMap.ker (dT n)) =
        Submodule.Quotient.mk (⟨z, hz⟩ : LinearMap.ker (dT n))
      rw [eq_comm, Submodule.Quotient.eq]
      change z - ιT n (πT n z) ∈ BT n
      rw [← hhom z hz]
      cases n with
      | zero => exact Submodule.zero_mem ⊥
      | succ m => exact ⟨sT m z, rfl⟩
  rw [hfin]
  calc Module.finrank k (HT n)
      = ∑ p : Fin (n + 1), Module.finrank k (H₁ p.val ⊗[k] H₂ (n - p.val)) :=
        Module.finrank_pi_fintype k
    _ = ∑ p : Fin (n + 1), Module.finrank k (H₁ p.val) * Module.finrank k (H₂ (n - p.val)) :=
        Finset.sum_congr rfl fun p _ ↦ Module.finrank_tensorProduct

end Kunneth

section Invariants

variable (k : Type u) [Field k] {V : Type u} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V)

/-- The `p`-th Betti number `b_p(G) = dim_k H^p(L(G), k)`. -/
noncomputable def bettiNumber (p : ℕ) : ℕ :=
  Module.finrank k
    (LieModule.Cohomology.ceCohomology k (DaniMainkar k G)
      (TrivialLieModule k (DaniMainkar k G) k) p)

/-- The `p`-th essential Betti number `β_p(G) = dim_k ℋ^p(G)` (ABGGLP 2025, Def. 15). -/
noncomputable def essentialBetti (p : ℕ) : ℕ :=
  Module.finrank k (essentialCohomology k G p)

/-- The Poincaré polynomial `b(G, x) = ∑_p b_p(G) x^p`. -/
noncomputable def poincarePoly [DecidableRel G.Adj] : Polynomial ℕ :=
  ∑ p ∈ Finset.range (Fintype.card V + Fintype.card (OrderedEdge G) + 1),
    Polynomial.monomial p (bettiNumber k G p)

/-- The essential Poincaré polynomial `β(G, x) = ∑_p β_p(G) x^p`. -/
noncomputable def essentialPoincarePoly [DecidableRel G.Adj] : Polynomial ℕ :=
  ∑ p ∈ Finset.range (Fintype.card V + Fintype.card (OrderedEdge G) + 1),
    Polynomial.monomial p (essentialBetti k G p)

/-- Support cohomology at `S` is isomorphic to the essential cohomology of the induced subgraph
`G[S]` (ABGGLP 2025, Thm. 20). -/
noncomputable def supportCohomologyIsoEssential (S : Finset V) (p : ℕ) :
    (supportCochainComplex k G S).homology p ≅ essentialCohomology k (G.induce (S : Set V)) p :=
  HomologicalComplex.homologyMapIso (supportCochainComplexIso G S) p

/-- Cochains split as a finite product of vertex-support submodules. -/
noncomputable def ceCochainEquivPi (p : ℕ) :
    LieModule.Cohomology.cochain k (DaniMainkar k G)
        (TrivialLieModule k (DaniMainkar k G) k) p ≃ₗ[k]
      (∀ S : Finset V, supportCochain k G S p) :=
  let _ := Classical.decRel G.Adj
  { toFun := fun α S ↦
      ⟨basisFilterProj k G (fun f ↦ tupleSupport G f = S)
          (fun f a b ↦ by rw [tupleSupport_comp_swap G f a b]) α, fun g hg ↦ by
        rw [basisFilterProj_apply_genElem]; exact ite_eq_right hg⟩
    invFun := fun g ↦ ∑ S : Finset V, (g S).val
    map_add' := fun α β ↦ by funext S; exact Subtype.ext (map_add _ α β)
    map_smul' := fun r α ↦ by funext S; exact Subtype.ext (map_smul _ r α)
    left_inv := fun α ↦ sum_basisFilterProj_eq k G (tupleSupport G) (tupleSupport_comp_swap G) α
    right_inv := fun g ↦ by
      funext S; apply Subtype.ext
      let b : Module.Basis (V ⊕ₗ OrderedEdge G) k (DaniMainkar k G) :=
        (basis k G).reindex toLex
      refine LieCohomology.Compute.cochain_eq_of_eq_on_orderEmbOfFin b fun T ↦ ?_
      let f : Fin p → V ⊕ OrderedEdge G := fun i ↦ ofLex (T.val.orderEmbOfFin T.property i)
      rw [show b ∘ T.val.orderEmbOfFin T.property = genElem k G ∘ f from
        funext fun i ↦ basis_eq_genElem k G (f i), basisFilterProj_apply_genElem]
      by_cases hf : tupleSupport G f = S
      · rw [ite_eq_left hf, sum_apply, Finset.sum_eq_single_of_mem S (Finset.mem_univ S)]
        intro T' _ hT'; exact (g T').property f (by rw [hf]; exact hT'.symm)
      · rw [ite_eq_right hf, (g S).property f hf] }

/-- `ceCochainEquivPi` intertwines `ceDifferential` with the product of `supportDifferential`. -/
lemma ceCochainEquivPi_ceDifferential (p : ℕ)
    (α : LieModule.Cohomology.cochain k (DaniMainkar k G)
      (TrivialLieModule k (DaniMainkar k G) k) p) (S : Finset V) :
    ceCochainEquivPi k G (p + 1)
        (LieModule.Cohomology.ceDifferential k (DaniMainkar k G)
          (TrivialLieModule k (DaniMainkar k G) k) p α) S =
      supportDifferential k G S p (ceCochainEquivPi k G p α S) := by
  have h1 : LieModule.Cohomology.ceDifferential k (DaniMainkar k G)
        (TrivialLieModule k (DaniMainkar k G) k) p α =
      (ceCochainEquivPi k G (p + 1)).symm
        (fun T ↦ supportDifferential k G T p (ceCochainEquivPi k G p α T)) := by
    have hα : α = ∑ T : Finset V, (ceCochainEquivPi k G p α T).val :=
      ((ceCochainEquivPi k G p).left_inv α).symm
    conv_lhs => rw [hα]
    rw [map_sum]
    rfl
  have := congrArg (fun γ ↦ ceCochainEquivPi k G (p + 1) γ S) h1
  simpa [(ceCochainEquivPi k G (p + 1)).apply_symm_apply] using this

/-- Induced-subgraph decomposition of Betti numbers (ABGGLP 2025, Thm. 20; `2611.17014v2`,
Eq. (1)): `b_p(G) = ∑ S : Finset V, β_p(G[S])`. -/
theorem bettiNumber_eq_sum_essential (p : ℕ) :
    bettiNumber k G p = ∑ S : Finset V, essentialBetti k (G.induce (S : Set V)) p := by
  let K := LieModule.Cohomology.ceCochainComplex k (DaniMainkar k G)
    (TrivialLieModule k (DaniMainkar k G) k)
  let K' (S : Finset V) := supportCochainComplex k G S
  let dK (q : ℕ) : K.X q →ₗ[k] K.X (q + 1) := (K.d q (q + 1)).hom
  let dK' (S : Finset V) (q : ℕ) : (K' S).X q →ₗ[k] (K' S).X (q + 1) := ((K' S).d q (q + 1)).hom
  have hdK : ∀ (q : ℕ) (α : K.X q),
      dK q α = LieModule.Cohomology.ceDifferential k (DaniMainkar k G)
        (TrivialLieModule k (DaniMainkar k G) k) q α := fun q α ↦ by
    dsimp only [dK, K]; rw [LieModule.Cohomology.ceCochainComplex_d]; rfl
  have hdK' : ∀ (S : Finset V) (q : ℕ) (α : (K' S).X q),
      dK' S q α = supportDifferential k G S q α := fun S q α ↦ by
    dsimp only [dK', K']; rw [supportCochainComplex_d]; rfl
  let eX (q : ℕ) : K.X q ≃ₗ[k] (∀ S : Finset V, (K' S).X q) := ceCochainEquivPi k G q
  have hcommX : ∀ (q : ℕ) (α : K.X q) (S : Finset V),
      eX (q + 1) (dK q α) S = dK' S q (eX q α S) := fun q α S ↦ by
    rw [hdK q α, hdK' S q]
    exact ceCochainEquivPi_ceDifferential k G q α S
  let fQ : LinearMap.ker (dK p) →ₗ[k]
      (∀ S : Finset V, LinearMap.ker (dK' S p) ⧸
        (coboundaries (dK' S) p).comap (LinearMap.ker (dK' S p)).subtype) :=
    { toFun := fun ⟨α, hα⟩ S ↦
        Submodule.Quotient.mk ⟨eX p α S, by
          rw [LinearMap.mem_ker, ← hcommX p α S, LinearMap.mem_ker.mp hα, map_zero]; rfl⟩
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ funext fun S ↦ by
        dsimp only [Pi.add_apply]
        rw [← Submodule.Quotient.mk_add]
        exact congrArg Submodule.Quotient.mk
          (Subtype.ext (congrFun (map_add (eX p) _ _) S))
      map_smul' := fun r ⟨_, _⟩ ↦ funext fun S ↦ by
        dsimp only [Pi.smul_apply, RingHom.id_apply]
        rw [← Submodule.Quotient.mk_smul]
        exact congrArg Submodule.Quotient.mk
          (Subtype.ext (congrFun (map_smul (eX p) r _) S)) }
  let eQ : (LinearMap.ker (dK p) ⧸ (coboundaries dK p).comap (LinearMap.ker (dK p)).subtype) ≃ₗ[k]
      (∀ S : Finset V, LinearMap.ker (dK' S p) ⧸
        (coboundaries (dK' S) p).comap (LinearMap.ker (dK' S p)).subtype) :=
    LinearEquiv.ofBijective
      (Submodule.liftQ _ fQ
        (by
          rintro ⟨α, hα⟩ hmem; funext S
          dsimp only [fQ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
          rw [Submodule.Quotient.mk_eq_zero]
          cases p with
          | zero =>
            have h0 : α = 0 := hmem
            change eX 0 α S = 0; rw [h0]; exact congrFun (map_zero (eX 0)) S
          | succ q =>
            obtain ⟨β, hβ⟩ := hmem
            exact ⟨eX q β S, by rw [← hcommX q β S, hβ]; rfl⟩))
      ⟨by
        rw [injective_iff_map_eq_zero]
        intro q hq
        obtain ⟨⟨α, hα⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        rw [Submodule.Quotient.mk_eq_zero]
        have hS : ∀ S, eX p α S ∈ coboundaries (dK' S) p := fun S ↦ by
          have hqS := congrFun hq S
          dsimp only [Submodule.liftQ_apply, fQ, LinearMap.coe_mk, AddHom.coe_mk,
            Pi.zero_apply] at hqS
          exact (Submodule.Quotient.mk_eq_zero
            ((coboundaries (dK' S) p).comap (LinearMap.ker (dK' S p)).subtype)).mp hqS
        cases p with
        | zero =>
          exact (eX 0).injective <| funext fun S ↦ by
            have h0 : eX 0 α S = 0 := hS S
            change eX 0 α S = eX 0 0 S
            rw [h0, map_zero]; rfl
        | succ q =>
          dsimp only [coboundaries, LinearMap.mem_range] at hS
          choose β hβ using hS
          refine ⟨(eX q).symm β, (eX (q + 1)).injective ?_⟩
          funext S
          rw [hcommX q ((eX q).symm β) S]
          have hβS : eX q ((eX q).symm β) S = β S :=
            congrFun ((eX q).apply_symm_apply β) S
          exact (congrArg (dK' S q) hβS).trans (hβ S),
       by
        intro q
        choose z hz using fun S ↦ Submodule.Quotient.mk_surjective _ (q S)
        let α := (eX p).symm (fun S ↦ (z S).val)
        have hα : dK p α = 0 := (eX (p + 1)).injective <| funext fun S ↦ by
          rw [hcommX p α S]
          have hαS : eX p α S = (z S).val :=
            congrFun ((eX p).apply_symm_apply (fun S ↦ (z S).val)) S
          exact (congrArg (dK' S p) hαS).trans
            ((LinearMap.mem_ker.mp (z S).property).trans (congrFun (map_zero (eX (p + 1))).symm S))
        refine ⟨Submodule.Quotient.mk ⟨α, hα⟩, funext fun S ↦ ?_⟩
        dsimp only [Submodule.liftQ_apply, fQ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← hz S]; congr 1
        refine Subtype.ext ?_
        exact congrFun ((eX p).apply_symm_apply (fun S ↦ (z S).val)) S⟩
  let _ := Classical.decRel G.Adj
  have _ : Module.Finite k (LieModule.Cohomology.cochain k (DaniMainkar k G)
      (TrivialLieModule k (DaniMainkar k G) k) p) :=
    Module.Finite.of_basis (LieCohomology.Compute.cochainBasis ((basis k G).reindex toLex) p)
  have _ : ∀ S : Finset V, Module.Finite k ((K' S).X p) := fun S ↦
    inferInstanceAs (Module.Finite k (supportCochain k G S p))
  change Module.finrank k (K.homology p) = _
  rw [(homologyEquivQuotient K p).finrank_eq, eQ.finrank_eq, Module.finrank_pi_fintype k]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← (homologyEquivQuotient (K' S) p).finrank_eq]
  exact (supportCohomologyIsoEssential k G S p).toLinearEquiv.finrank_eq

/-- `bettiNumber k G p = 0` when `p > |V| + |E|`. -/
lemma bettiNumber_eq_zero_of_lt [DecidableRel G.Adj] {p : ℕ}
    (hp : Fintype.card V + Fintype.card (OrderedEdge G) < p) :
    bettiNumber k G p = 0 := by
  let b : Module.Basis (V ⊕ₗ OrderedEdge G) k (DaniMainkar k G) := (basis k G).reindex toLex
  have hrank := LieCohomology.Compute.finrank_cohomology_eq
    b (fun i j l ↦ b.repr ⁅b i, b j⁆ l) (fun _ _ _ ↦ rfl) p
  have hcard : Fintype.card (V ⊕ₗ OrderedEdge G) =
      Fintype.card V + Fintype.card (OrderedEdge G) :=
    (Fintype.card_congr toLex.symm).trans Fintype.card_sum
  have hchoose : Nat.choose (Fintype.card (V ⊕ₗ OrderedEdge G)) p = 0 :=
    Nat.choose_eq_zero_of_lt (by omega)
  change Module.finrank k _ = 0
  rw [hrank, hchoose]; simp

/-- `essentialBetti k G p = 0` when `p > |V| + |E|`. -/
lemma essentialBetti_eq_zero_of_lt [DecidableRel G.Adj] {p : ℕ}
    (hp : Fintype.card V + Fintype.card (OrderedEdge G) < p) :
    essentialBetti k G p = 0 := by
  have h := bettiNumber_eq_sum_essential k G p
  rw [bettiNumber_eq_zero_of_lt k G hp] at h
  have hle := Finset.single_le_sum
    (f := fun S : Finset V ↦ essentialBetti k (G.induce (S : Set V)) p)
    (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ (Finset.univ : Finset V))
  have huniv : essentialBetti k G p =
      essentialBetti k (G.induce ((Finset.univ : Finset V) : Set V)) p :=
    essentialBetti_congr G (G.induce ((Finset.univ : Finset V) : Set V))
      { toFun := fun v ↦ ⟨v, Finset.mem_univ v⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl } p
  rw [huniv]; omega

private lemma coeff_essentialPoincarePoly [DecidableRel G.Adj] (p : ℕ) :
    (essentialPoincarePoly k G).coeff p = essentialBetti k G p := by
  rw [essentialPoincarePoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hp : p < Fintype.card V + Fintype.card (OrderedEdge G) + 1
  · rw [Finset.sum_eq_single p (fun q _ hq ↦ by simp [hq])
      (fun h ↦ absurd (Finset.mem_range.mpr hp) h)]
    simp
  · rw [essentialBetti_eq_zero_of_lt k G (by omega)]
    exact Finset.sum_eq_zero fun q hq ↦ by
      have hne : q ≠ p := ne_of_lt (by rw [Finset.mem_range] at hq; omega)
      simp [hne]

/-- Induced-subgraph decomposition of the Poincaré polynomial (ABGGLP 2025, Thm. 20;
`2611.17014v2`, Eq. (3)): `b(G, x) = ∑ S : Finset V, β(G[S], x)`. -/
theorem poincarePoly_eq_sum_essential [DecidableRel G.Adj] :
    poincarePoly k G = ∑ S : Finset V, essentialPoincarePoly k (G.induce (S : Set V)) := by
  ext p
  rw [poincarePoly, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial, coeff_essentialPoincarePoly]
  rw [← bettiNumber_eq_sum_essential k G p]
  by_cases hp : p < Fintype.card V + Fintype.card (OrderedEdge G) + 1
  · rw [Finset.sum_eq_single p (fun q _ hq ↦ by simp [hq])
      (fun h ↦ absurd (Finset.mem_range.mpr hp) h)]
    simp
  · rw [bettiNumber_eq_zero_of_lt k G (by omega)]
    exact Finset.sum_eq_zero fun q hq ↦ by
      have hne : q ≠ p := ne_of_lt (by rw [Finset.mem_range] at hq; omega)
      simp [hne]

end Invariants

/-- Disjoint-union graph lifted to the lexicographically ordered sum `V₁ ⊕ₗ V₂`. -/
def sumGraph {V₁ V₂ : Type u}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) : SimpleGraph (V₁ ⊕ₗ V₂) :=
  (G₁ ⊕g G₂).comap ofLex

instance sumGraphDecidableRel {V₁ V₂ : Type u}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    DecidableRel (sumGraph G₁ G₂).Adj := fun a b ↦ by
  cases ha : ofLex a <;> cases hb : ofLex b <;>
    simp only [sumGraph, SimpleGraph.comap_adj, ha, hb, SimpleGraph.sum] <;>
    infer_instance

section SumGraphProof

variable {k : Type u} [Field k]
variable {V₁ V₂ : Type u} [LinearOrder V₁] [LinearOrder V₂]
variable (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)

private def sumProj₁ : DaniMainkar k (sumGraph G₁ G₂) →ₗ⁅k⁆ DaniMainkar k G₁ where
  toFun x :=
    { vert := fun v ↦ x.vert (toLex (Sum.inl v))
      edge := fun e ↦ x.edge ⟨(toLex (Sum.inl e.val.1), toLex (Sum.inl e.val.2)),
        by simp [sumGraph, SimpleGraph.comap_adj, SimpleGraph.sum, e.property.1, e.property.2]⟩ }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

private def sumProj₂ : DaniMainkar k (sumGraph G₁ G₂) →ₗ⁅k⁆ DaniMainkar k G₂ where
  toFun x :=
    { vert := fun v ↦ x.vert (toLex (Sum.inr v))
      edge := fun e ↦ x.edge ⟨(toLex (Sum.inr e.val.1), toLex (Sum.inr e.val.2)),
        by simp [sumGraph, SimpleGraph.comap_adj, SimpleGraph.sum, e.property.1, e.property.2]⟩ }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

private def sumGenEmb₁ : V₁ ⊕ OrderedEdge G₁ → (V₁ ⊕ₗ V₂) ⊕ OrderedEdge (sumGraph G₁ G₂)
  | Sum.inl a => Sum.inl (toLex (Sum.inl a))
  | Sum.inr e => Sum.inr ⟨(toLex (Sum.inl e.val.1), toLex (Sum.inl e.val.2)),
      by simp [sumGraph, SimpleGraph.comap_adj, SimpleGraph.sum, e.property.1, e.property.2]⟩

private def sumGenEmb₂ : V₂ ⊕ OrderedEdge G₂ → (V₁ ⊕ₗ V₂) ⊕ OrderedEdge (sumGraph G₁ G₂)
  | Sum.inl a => Sum.inl (toLex (Sum.inr a))
  | Sum.inr e => Sum.inr ⟨(toLex (Sum.inr e.val.1), toLex (Sum.inr e.val.2)),
      by simp [sumGraph, SimpleGraph.comap_adj, SimpleGraph.sum, e.property.1, e.property.2]⟩

private def sumGenEquiv :
    (V₁ ⊕ OrderedEdge G₁) ⊕ (V₂ ⊕ OrderedEdge G₂) ≃
      (V₁ ⊕ₗ V₂) ⊕ OrderedEdge (sumGraph G₁ G₂) where
  toFun := Sum.elim (sumGenEmb₁ G₁ G₂) (sumGenEmb₂ G₁ G₂)
  invFun
    | Sum.inl v => match ofLex v with
      | Sum.inl a => Sum.inl (Sum.inl a)
      | Sum.inr b => Sum.inr (Sum.inl b)
    | Sum.inr e =>
      match h1 : ofLex e.val.1, h2 : ofLex e.val.2 with
      | Sum.inl a, Sum.inl b =>
        Sum.inl (Sum.inr ⟨(a, b), by
          have hlt := e.property.1; have hadj := e.property.2
          rw [← toLex_ofLex e.val.1, ← toLex_ofLex e.val.2, h1, h2] at hlt hadj
          exact ⟨Sum.Lex.inl_lt_inl_iff.mp hlt,
            by simpa [sumGraph, SimpleGraph.comap_adj, SimpleGraph.sum] using hadj⟩⟩)
      | Sum.inr a, Sum.inr b =>
        Sum.inr (Sum.inr ⟨(a, b), by
          have hlt := e.property.1; have hadj := e.property.2
          rw [← toLex_ofLex e.val.1, ← toLex_ofLex e.val.2, h1, h2] at hlt hadj
          exact ⟨Sum.Lex.inr_lt_inr_iff.mp hlt,
            by simpa [sumGraph, SimpleGraph.comap_adj, SimpleGraph.sum] using hadj⟩⟩)
      | Sum.inl _, Sum.inr _ => False.elim (by
          have hadj := e.property.2
          simp [sumGraph, SimpleGraph.comap_adj, h1, h2, SimpleGraph.sum] at hadj)
      | Sum.inr _, Sum.inl _ => False.elim (by
          have hadj := e.property.2
          simp [sumGraph, SimpleGraph.comap_adj, h1, h2, SimpleGraph.sum] at hadj)
  left_inv x := by rcases x with (a | e) | (a | e) <;> rfl
  right_inv y := by
    cases y with
    | inl v =>
      rw [← toLex_ofLex v]
      cases ofLex v <;> rfl
    | inr e =>
      dsimp only
      split
      · rename_i a b h1 h2
        exact congrArg Sum.inr (Subtype.ext (Prod.ext
          ((congrArg toLex h1.symm).trans (toLex_ofLex e.val.1))
          ((congrArg toLex h2.symm).trans (toLex_ofLex e.val.2))))
      · rename_i a b h1 h2
        exact congrArg Sum.inr (Subtype.ext (Prod.ext
          ((congrArg toLex h1.symm).trans (toLex_ofLex e.val.1))
          ((congrArg toLex h2.symm).trans (toLex_ofLex e.val.2))))
      · rename_i h1 h2
        have hadj := e.property.2
        simp [sumGraph, SimpleGraph.comap_adj, h1, h2, SimpleGraph.sum] at hadj
      · rename_i h1 h2
        have hadj := e.property.2
        simp [sumGraph, SimpleGraph.comap_adj, h1, h2, SimpleGraph.sum] at hadj

private lemma sumProj₁_genElem_emb₁ (x : V₁ ⊕ OrderedEdge G₁) :
    sumProj₁ (k := k) G₁ G₂ (genElem k (sumGraph G₁ G₂) (sumGenEmb₁ G₁ G₂ x)) = genElem k G₁ x := by
  cases x with
  | inl a => ext j <;> simp [sumProj₁, sumGenEmb₁, genElem, vertGen, Pi.single_apply]
  | inr e =>
    ext j
    · simp [sumProj₁, sumGenEmb₁, genElem, edgeGen]
    · simp [sumProj₁, sumGenEmb₁, genElem, edgeGen, Pi.single_apply, Subtype.ext_iff, Prod.ext_iff]

private lemma sumProj₁_genElem_emb₂ (y : V₂ ⊕ OrderedEdge G₂) :
    sumProj₁ (k := k) G₁ G₂ (genElem k (sumGraph G₁ G₂) (sumGenEmb₂ G₁ G₂ y)) = 0 := by
  cases y with
  | inl b => ext j <;> simp [sumProj₁, sumGenEmb₂, genElem, vertGen]
  | inr e => ext j <;> simp [sumProj₁, sumGenEmb₂, genElem, edgeGen]

private lemma sumProj₂_genElem_emb₁ (x : V₁ ⊕ OrderedEdge G₁) :
    sumProj₂ (k := k) G₁ G₂ (genElem k (sumGraph G₁ G₂) (sumGenEmb₁ G₁ G₂ x)) = 0 := by
  cases x with
  | inl a => ext j <;> simp [sumProj₂, sumGenEmb₁, genElem, vertGen]
  | inr e => ext j <;> simp [sumProj₂, sumGenEmb₁, genElem, edgeGen]

private lemma sumProj₂_genElem_emb₂ (y : V₂ ⊕ OrderedEdge G₂) :
    sumProj₂ (k := k) G₁ G₂ (genElem k (sumGraph G₁ G₂) (sumGenEmb₂ G₁ G₂ y)) = genElem k G₂ y := by
  cases y with
  | inl b => ext j <;> simp [sumProj₂, sumGenEmb₂, genElem, vertGen, Pi.single_apply]
  | inr e =>
    ext j
    · simp [sumProj₂, sumGenEmb₂, genElem, edgeGen]
    · simp [sumProj₂, sumGenEmb₂, genElem, edgeGen, Pi.single_apply, Subtype.ext_iff, Prod.ext_iff]

private lemma genSupport_sumGenEmb₁ (x : V₁ ⊕ OrderedEdge G₁) :
    genSupport (sumGraph G₁ G₂) (sumGenEmb₁ G₁ G₂ x) =
      (genSupport G₁ x).image (fun a ↦ toLex (Sum.inl a)) := by
  cases x with
  | inl a => simp [genSupport, sumGenEmb₁, Finset.image_singleton]
  | inr e => simp [genSupport, sumGenEmb₁, Finset.image_insert, Finset.image_singleton]; rfl

private lemma genSupport_sumGenEmb₂ (y : V₂ ⊕ OrderedEdge G₂) :
    genSupport (sumGraph G₁ G₂) (sumGenEmb₂ G₁ G₂ y) =
      (genSupport G₂ y).image (fun b ↦ toLex (Sum.inr b)) := by
  cases y with
  | inl b => simp [genSupport, sumGenEmb₂, Finset.image_singleton]
  | inr e => simp [genSupport, sumGenEmb₂, Finset.image_insert, Finset.image_singleton]; rfl

private def embLex₁ : V₁ ⊕ₗ OrderedEdge G₁ ↪ (V₁ ⊕ₗ V₂) ⊕ₗ OrderedEdge (sumGraph G₁ G₂) :=
  ⟨fun x ↦ toLex (sumGenEmb₁ G₁ G₂ (ofLex x)), fun _ _ h ↦
    ofLex.injective (Sum.inl.inj ((sumGenEquiv G₁ G₂).injective (toLex.injective h)))⟩

private def embLex₂ : V₂ ⊕ₗ OrderedEdge G₂ ↪ (V₁ ⊕ₗ V₂) ⊕ₗ OrderedEdge (sumGraph G₁ G₂) :=
  ⟨fun y ↦ toLex (sumGenEmb₂ G₁ G₂ (ofLex y)), fun _ _ h ↦
    ofLex.injective (Sum.inr.inj ((sumGenEquiv G₁ G₂).injective (toLex.injective h)))⟩

private lemma disjoint_embLex :
    Disjoint (Set.range (embLex₁ G₁ G₂)) (Set.range (embLex₂ G₁ G₂)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have h : Sum.inl (ofLex x) = Sum.inr (ofLex y) :=
    (sumGenEquiv G₁ G₂).injective (toLex.injective hy.symm)
  cases h

private lemma embLex₁_toLex_of_symm {z : (V₁ ⊕ₗ V₂) ⊕ₗ OrderedEdge (sumGraph G₁ G₂)}
    {x : V₁ ⊕ OrderedEdge G₁} (h : (sumGenEquiv G₁ G₂).symm (ofLex z) = Sum.inl x) :
    embLex₁ G₁ G₂ (toLex x) = z := by
  change toLex (sumGenEmb₁ G₁ G₂ (ofLex (toLex x))) = z
  rw [ofLex_toLex]
  have happ := (sumGenEquiv G₁ G₂).apply_symm_apply (ofLex z)
  rw [h] at happ; exact (congrArg toLex happ).trans (toLex_ofLex z)

private lemma embLex₂_toLex_of_symm {z : (V₁ ⊕ₗ V₂) ⊕ₗ OrderedEdge (sumGraph G₁ G₂)}
    {y : V₂ ⊕ OrderedEdge G₂} (h : (sumGenEquiv G₁ G₂).symm (ofLex z) = Sum.inr y) :
    embLex₂ G₁ G₂ (toLex y) = z := by
  change toLex (sumGenEmb₂ G₁ G₂ (ofLex (toLex y))) = z
  rw [ofLex_toLex]
  have happ := (sumGenEquiv G₁ G₂).apply_symm_apply (ofLex z)
  rw [h] at happ; exact (congrArg toLex happ).trans (toLex_ofLex z)

/-- Public expansion of scalar `cupProduct` over `Equiv.Perm.ModSumCongr`. -/
private lemma scalarCup_apply_sum {L : Type u} [LieRing L] [LieAlgebra k L] {p q : ℕ}
    (α : LieModule.Cohomology.cochain k L (TrivialLieModule k L k) p)
    (β : LieModule.Cohomology.cochain k L (TrivialLieModule k L k) q) (v : Fin (p + q) → L) :
    LieModule.Cohomology.cupProduct k L (trivialMul (k := k) L) p q α β v =
      ∑ σ : Equiv.Perm.ModSumCongr (Fin p) (Fin q),
        TensorProduct.lift (trivialMul (k := k) L)
          (AlternatingMap.domCoprod.summand α β σ (v ∘ finSumFinEquiv)) := by
  simp only [LieModule.Cohomology.cupProduct, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply]
  change TensorProduct.lift (trivialMul (k := k) L)
      ((↑(α.domCoprod β) : (_ → _) →ₘₗ[k] _) (v ∘ finSumFinEquiv)) = _
  rw [AlternatingMap.domCoprod_coe, sum_apply, map_sum]

private lemma cupSummand_scalar_mk {L : Type u} [LieRing L] [LieAlgebra k L] {p q : ℕ}
    (α : LieModule.Cohomology.cochain k L (TrivialLieModule k L k) p)
    (β : LieModule.Cohomology.cochain k L (TrivialLieModule k L k) q)
    (v : Fin (p + q) → L) (τ : Equiv.Perm (Fin p ⊕ Fin q)) :
    (TensorProduct.lift (trivialMul (k := k) L)
        (AlternatingMap.domCoprod.summand α β (Quotient.mk'' τ) (v ∘ finSumFinEquiv)) : k) =
      (Equiv.Perm.sign τ : ℤ) •
        let a : k := α fun i ↦ v (finSumFinEquiv (τ (Sum.inl i)))
        let b : k := β fun j ↦ v (finSumFinEquiv (τ (Sum.inr j)))
        a * b := by
  simp only [AlternatingMap.domCoprod.summand_mk'', smul_apply,
    MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
    AlternatingMap.coe_multilinearMap, Function.comp_apply]
  change (TensorProduct.lift (trivialMul (k := k) L)
    (((Equiv.Perm.sign τ : ℤˣ) : ℤ) • _) : k) = _
  rw [map_zsmul, TensorProduct.lift.tmul]; rfl

variable [Fintype V₁] [Fintype V₂]

private lemma cupPair_mem_support {p q : ℕ}
    (α : supportCochain k G₁ Finset.univ p) (β : supportCochain k G₂ Finset.univ q) :
    LieModule.Cohomology.cupProduct k (DaniMainkar k (sumGraph G₁ G₂))
        (trivialMul (k := k) (DaniMainkar k (sumGraph G₁ G₂))) p q
        (pullbackCochain (sumProj₁ G₁ G₂) p α.val)
        (pullbackCochain (sumProj₂ G₁ G₂) q β.val) ∈
      supportCochain k (sumGraph G₁ G₂) Finset.univ (p + q) := by
  intro f hf
  change (LieModule.Cohomology.cupProduct k (DaniMainkar k (sumGraph G₁ G₂))
      (trivialMul (k := k) (DaniMainkar k (sumGraph G₁ G₂))) p q
      (pullbackCochain (sumProj₁ G₁ G₂) p α.val)
      (pullbackCochain (sumProj₂ G₁ G₂) q β.val)
      (genElem k (sumGraph G₁ G₂) ∘ f) : k) = 0
  rw [scalarCup_apply_sum (k := k)]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  induction σ using Quotient.inductionOn with | _ τ =>
  rw [cupSummand_scalar_mk (k := k)]
  let α' := pullbackCochain (sumProj₁ G₁ G₂) p α.val
  let β' := pullbackCochain (sumProj₂ G₁ G₂) q β.val
  let lhs : k := α' fun a ↦ genElem k (sumGraph G₁ G₂) (f (finSumFinEquiv (τ (Sum.inl a))))
  let rhs : k := β' fun b ↦ genElem k (sumGraph G₁ G₂) (f (finSumFinEquiv (τ (Sum.inr b))))
  suffices h0 : lhs * rhs = 0 by
    change (Equiv.Perm.sign τ : ℤ) • (lhs * rhs) = 0
    rw [h0, smul_zero]
  by_cases hL : ∀ a : Fin p, ((sumGenEquiv G₁ G₂).symm (f (finSumFinEquiv (τ (Sum.inl a))))).isLeft
  · by_cases hR : ∀ b : Fin q,
        ((sumGenEquiv G₁ G₂).symm (f (finSumFinEquiv (τ (Sum.inr b))))).isRight
    · let g₁ : Fin p → V₁ ⊕ OrderedEdge G₁ := fun a ↦
        match hq : (sumGenEquiv G₁ G₂).symm (f (finSumFinEquiv (τ (Sum.inl a)))) with
        | Sum.inl x => x
        | Sum.inr _ => False.elim (by have := hL a; simp [hq] at this)
      let g₂ : Fin q → V₂ ⊕ OrderedEdge G₂ := fun b ↦
        match hq : (sumGenEquiv G₁ G₂).symm (f (finSumFinEquiv (τ (Sum.inr b)))) with
        | Sum.inl _ => False.elim (by have := hR b; simp [hq] at this)
        | Sum.inr y => y
      have hf₁ : ∀ a, f (finSumFinEquiv (τ (Sum.inl a))) = sumGenEmb₁ G₁ G₂ (g₁ a) := fun a ↦ by
        have h := (sumGenEquiv G₁ G₂).apply_symm_apply (f (finSumFinEquiv (τ (Sum.inl a))))
        dsimp only [g₁]
        split
        · rename_i x hq; rw [hq] at h; exact h.symm
        · rename_i y hq; exact False.elim (by have := hL a; simp [hq] at this)
      have hf₂ : ∀ b, f (finSumFinEquiv (τ (Sum.inr b))) = sumGenEmb₂ G₁ G₂ (g₂ b) := fun b ↦ by
        have h := (sumGenEquiv G₁ G₂).apply_symm_apply (f (finSumFinEquiv (τ (Sum.inr b))))
        dsimp only [g₂]
        split
        · rename_i x hq; exact False.elim (by have := hR b; simp [hq] at this)
        · rename_i y hq; rw [hq] at h; exact h.symm
      have hα_eq : lhs = α.val (genElem k G₁ ∘ g₁) := by
        dsimp only [lhs, α']
        rw [pullbackCochain_apply]
        congr 1; funext a; dsimp only [Function.comp_apply, LieHom.coe_toLinearMap]
        rw [hf₁ a, sumProj₁_genElem_emb₁]
      have hβ_eq : rhs = β.val (genElem k G₂ ∘ g₂) := by
        dsimp only [rhs, β']
        rw [pullbackCochain_apply]
        congr 1; funext b; dsimp only [Function.comp_apply, LieHom.coe_toLinearMap]
        rw [hf₂ b, sumProj₂_genElem_emb₂]
      rw [hα_eq, hβ_eq]
      by_cases h1 : tupleSupport G₁ g₁ = Finset.univ
      · have h2 : tupleSupport G₂ g₂ ≠ Finset.univ := by
          intro h2; apply hf; ext v
          simp only [tupleSupport, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
          cases hv : ofLex v with
          | inl a =>
            obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (h1 ▸ Finset.mem_univ a)
            refine ⟨finSumFinEquiv (τ (Sum.inl i)), ?_⟩
            rw [hf₁ i, genSupport_sumGenEmb₁, Finset.mem_image]
            exact ⟨a, hi, by rw [← hv, toLex_ofLex]⟩
          | inr b =>
            obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (h2 ▸ Finset.mem_univ b)
            refine ⟨finSumFinEquiv (τ (Sum.inr j)), ?_⟩
            rw [hf₂ j, genSupport_sumGenEmb₂, Finset.mem_image]
            exact ⟨b, hj, by rw [← hv, toLex_ofLex]⟩
        rw [β.property g₂ h2]; exact mul_zero _
      · rw [α.property g₁ h1]; exact zero_mul _
    · push Not at hR
      rcases hR with ⟨b, hb⟩
      have h0 : rhs = 0 := by
        dsimp only [rhs, β']; rw [pullbackCochain_apply]
        refine β.val.map_coord_zero b ?_
        dsimp only [Function.comp_apply, LieHom.coe_toLinearMap]
        have h := (sumGenEquiv G₁ G₂).apply_symm_apply (f (finSumFinEquiv (τ (Sum.inr b))))
        rcases hq : (sumGenEquiv G₁ G₂).symm (f (finSumFinEquiv (τ (Sum.inr b)))) with x | y
        · rw [hq] at h; rw [← h]; exact sumProj₂_genElem_emb₁ G₁ G₂ x
        · simp [hq] at hb
      rw [h0, mul_zero]
  · push Not at hL
    rcases hL with ⟨a, ha⟩
    have h0 : lhs = 0 := by
      dsimp only [lhs, α']; rw [pullbackCochain_apply]
      refine α.val.map_coord_zero a ?_
      dsimp only [Function.comp_apply, LieHom.coe_toLinearMap]
      have h := (sumGenEquiv G₁ G₂).apply_symm_apply (f (finSumFinEquiv (τ (Sum.inl a))))
      rcases hq : (sumGenEquiv G₁ G₂).symm (f (finSumFinEquiv (τ (Sum.inl a)))) with x | y
      · simp [hq] at ha
      · rw [hq] at h; rw [← h]; exact sumProj₁_genElem_emb₂ G₁ G₂ y
    rw [h0, zero_mul]

private def cupPair (p q : ℕ) :
    supportCochain k G₁ Finset.univ p →ₗ[k]
    supportCochain k G₂ Finset.univ q →ₗ[k]
    supportCochain k (sumGraph G₁ G₂) Finset.univ (p + q) where
  toFun α :=
    { toFun := fun β ↦
        ⟨LieModule.Cohomology.cupProduct k (DaniMainkar k (sumGraph G₁ G₂))
            (trivialMul (k := k) (DaniMainkar k (sumGraph G₁ G₂))) p q
            (pullbackCochain (sumProj₁ G₁ G₂) p α.val)
            (pullbackCochain (sumProj₂ G₁ G₂) q β.val),
         cupPair_mem_support G₁ G₂ α β⟩
      map_add' := fun β₁ β₂ ↦ Subtype.ext <| by
        change LieModule.Cohomology.cupProduct k (DaniMainkar k (sumGraph G₁ G₂))
          (trivialMul (k := k) (DaniMainkar k (sumGraph G₁ G₂))) p q
          (pullbackCochain (sumProj₁ G₁ G₂) p α.val)
          (pullbackCochain (sumProj₂ G₁ G₂) q (β₁.val + β₂.val)) = _
        rw [pullbackCochain_add, map_add]; rfl
      map_smul' := fun r β ↦ Subtype.ext <| by
        change LieModule.Cohomology.cupProduct k (DaniMainkar k (sumGraph G₁ G₂))
          (trivialMul (k := k) (DaniMainkar k (sumGraph G₁ G₂))) p q
          (pullbackCochain (sumProj₁ G₁ G₂) p α.val)
          (pullbackCochain (sumProj₂ G₁ G₂) q (r • β.val)) = _
        rw [pullbackCochain_smul, map_smul]; rfl }
  map_add' α₁ α₂ := LinearMap.ext fun β ↦ Subtype.ext <| by
    change LieModule.Cohomology.cupProduct k (DaniMainkar k (sumGraph G₁ G₂))
      (trivialMul (k := k) (DaniMainkar k (sumGraph G₁ G₂))) p q
      (pullbackCochain (sumProj₁ G₁ G₂) p (α₁.val + α₂.val))
      (pullbackCochain (sumProj₂ G₁ G₂) q β.val) = _
    rw [pullbackCochain_add, map_add, LinearMap.add_apply]; rfl
  map_smul' r α := LinearMap.ext fun β ↦ Subtype.ext <| by
    change LieModule.Cohomology.cupProduct k (DaniMainkar k (sumGraph G₁ G₂))
      (trivialMul (k := k) (DaniMainkar k (sumGraph G₁ G₂))) p q
      (pullbackCochain (sumProj₁ G₁ G₂) p (r • α.val))
      (pullbackCochain (sumProj₂ G₁ G₂) q β.val) = _
    rw [pullbackCochain_smul, map_smul, LinearMap.smul_apply]; rfl

private def supportDomCongr {W : Type u} [Fintype W] [LinearOrder W] (H : SimpleGraph W)
    {a b : ℕ} (h : a = b) :
    supportCochain k H Finset.univ a →ₗ[k] supportCochain k H Finset.univ b where
  toFun α :=
    ⟨α.val.domDomCongr (finCongr h), fun f hf ↦ by
      have hne : tupleSupport H (f ∘ finCongr h) ≠ Finset.univ := by
        intro heq; apply hf; ext v
        simp only [tupleSupport, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (heq ▸ Finset.mem_univ v)
        exact ⟨finCongr h i, hi⟩
      exact α.property (f ∘ finCongr h) hne⟩
  map_add' _ _ := Subtype.ext (by ext v; rfl)
  map_smul' _ _ := Subtype.ext (by ext v; rfl)

private def sumTensorMap (m : ℕ) :
    (∀ p : Fin (m + 1),
      supportCochain k G₁ Finset.univ p.val ⊗[k] supportCochain k G₂ Finset.univ (m - p.val)) →ₗ[k]
    supportCochain k (sumGraph G₁ G₂) Finset.univ m :=
  ∑ p : Fin (m + 1),
    ((supportDomCongr (sumGraph G₁ G₂) (by omega : p.val + (m - p.val) = m)).comp
      (TensorProduct.lift (cupPair G₁ G₂ p.val (m - p.val)))).comp
      (LinearMap.proj p)

private lemma trivial_pairing_equivariant (L : Type u) [LieRing L] :
    LieModule.Cohomology.IsEquivariantPairing (R := k) L (trivialMul (k := k) L) := by
  intro x m₁ m₂
  change (0 : k) = (0 : k) * (show k from m₂) + (show k from m₁) * (0 : k)
  ring

private lemma sumTensorMap_comm_d_single (m : ℕ) (p : Fin (m + 1))
    (α : supportCochain k G₁ Finset.univ p.val)
    (β : supportCochain k G₂ Finset.univ (m - p.val)) :
    supportDifferential k (sumGraph G₁ G₂) Finset.univ m
        (sumTensorMap G₁ G₂ m (Pi.single p (α ⊗ₜ[k] β))) =
      sumTensorMap G₁ G₂ (m + 1)
        (tensorDiff (supportDifferential k G₁ Finset.univ)
          (supportDifferential k G₂ Finset.univ) m (Pi.single p (α ⊗ₜ[k] β))) := by
  let d₁ := supportDifferential k G₁ Finset.univ
  let d₂ := supportDifferential k G₂ Finset.univ
  let r₁ : Fin (m + 2) := ⟨p.val + 1, by omega⟩
  let r₂ : Fin (m + 2) := ⟨p.val, by omega⟩
  have hrne : r₁ ≠ r₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [r₁, r₂] at this; omega
  have hL_val : (supportDifferential k (sumGraph G₁ G₂) Finset.univ m
        (sumTensorMap G₁ G₂ m (Pi.single p (α ⊗ₜ[k] β)))).val =
      LieModule.Cohomology.ceDifferential k (DaniMainkar k (sumGraph G₁ G₂))
        (TrivialLieModule k (DaniMainkar k (sumGraph G₁ G₂)) k) m
        ((cupPair G₁ G₂ p.val (m - p.val) α β).val.domDomCongr
          (finCongr (by omega : p.val + (m - p.val) = m))) := by
    unfold sumTensorMap
    rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
    · simp only [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same,
        TensorProduct.lift.tmul, supportDomCongr, LinearMap.coe_mk, AddHom.coe_mk]
      rfl
    · intro p' _ hp'; simp [Pi.single_eq_of_ne hp']
  have hce_dom : ∀ {a b : ℕ} (h : a = b)
      (γ : LieModule.Cohomology.cochain k (DaniMainkar k (sumGraph G₁ G₂))
        (TrivialLieModule k (DaniMainkar k (sumGraph G₁ G₂)) k) a),
      LieModule.Cohomology.ceDifferential k (DaniMainkar k (sumGraph G₁ G₂))
        (TrivialLieModule k (DaniMainkar k (sumGraph G₁ G₂)) k) b (γ.domDomCongr (finCongr h)) =
      (LieModule.Cohomology.ceDifferential k (DaniMainkar k (sumGraph G₁ G₂))
        (TrivialLieModule k (DaniMainkar k (sumGraph G₁ G₂)) k) a γ).domDomCongr
          (finCongr (by omega : a + 1 = b + 1)) := by
    intro a b h γ; subst h; rfl
  apply Subtype.ext
  rw [hL_val, hce_dom (by omega : p.val + (m - p.val) = m),
    show (cupPair G₁ G₂ p.val (m - p.val) α β).val =
      LieModule.Cohomology.cupProduct k (DaniMainkar k (sumGraph G₁ G₂))
        (trivialMul (DaniMainkar k (sumGraph G₁ G₂))) p.val (m - p.val)
        (pullbackCochain (sumProj₁ G₁ G₂) p.val α.val)
        (pullbackCochain (sumProj₂ G₁ G₂) (m - p.val) β.val) from rfl,
    LieModule.Cohomology.ceDifferential_cupProduct
      (trivialMul (k := k) (DaniMainkar k (sumGraph G₁ G₂)))
      (trivial_pairing_equivariant (DaniMainkar k (sumGraph G₁ G₂))),
    ceDifferential_comp_lieHom (k := k) (sumProj₁ G₁ G₂),
    ceDifferential_comp_lieHom (k := k) (sumProj₂ G₁ G₂)]
  have hRHS : (sumTensorMap G₁ G₂ (m + 1)
        (tensorDiff d₁ d₂ m (Pi.single p (α ⊗ₜ[k] β)))).val =
      ((cupPair G₁ G₂ (p.val + 1) (m - p.val) (d₁ p.val α) β).val.domDomCongr
        (finCongr (by omega : p.val + 1 + (m - p.val) = m + 1))) +
      (-1 : k) ^ p.val •
        ((cupPair G₁ G₂ p.val (m - p.val + 1) α (d₂ (m - p.val) β)).val.domDomCongr
          (finCongr (by omega : p.val + (m - p.val + 1) = m + 1))) := by
    have htd : ∀ r : Fin (m + 2), r ≠ r₁ → r ≠ r₂ →
        tensorDiff d₁ d₂ m (Pi.single p (α ⊗ₜ[k] β)) r = 0 := fun r h1 h2 ↦ by
      dsimp only [tensorDiff, LinearMap.coe_mk, AddHom.coe_mk]
      have hterm1 : (if h : 0 < r.val then
          tcast (k := k)
            (C₁ := fun a ↦ supportCochain k G₁ Finset.univ a)
            (C₂ := fun b ↦ supportCochain k G₂ Finset.univ b)
            (Nat.sub_add_cancel h)
            (by omega : m - (r.val - 1) = m + 1 - r.val)
            (TensorProduct.map (d₁ (r.val - 1)) LinearMap.id
              (Pi.single
                (M := fun q : Fin (m + 1) ↦
                  supportCochain k G₁ Finset.univ q.val ⊗[k]
                  supportCochain k G₂ Finset.univ (m - q.val))
                p (α ⊗ₜ[k] β) ⟨r.val - 1, by have := r.isLt; omega⟩))
          else 0) = 0 := by
        split_ifs with hp0
        · have hne : (⟨r.val - 1, by have := r.isLt; omega⟩ : Fin (m + 1)) ≠ p := fun heq ↦ by
            apply h1; apply Fin.ext
            have hv : r.val - 1 = p.val := congrArg Fin.val heq
            change r.val = p.val + 1; omega
          rw [Pi.single_eq_of_ne hne, map_zero, map_zero]
        · rfl
      rw [hterm1, zero_add]
      split_ifs with hpm
      · have hne : (⟨r.val, Nat.lt_succ_of_le hpm⟩ : Fin (m + 1)) ≠ p := fun heq ↦
          h2 (Fin.ext (show r.val = p.val from congrArg Fin.val heq))
        rw [Pi.single_eq_of_ne hne, map_zero, map_zero, smul_zero]
      · rfl
    have ht1 : tensorDiff d₁ d₂ m (Pi.single p (α ⊗ₜ[k] β)) r₁ =
        tcast (k := k)
          (C₁ := fun a ↦ supportCochain k G₁ Finset.univ a)
          (C₂ := fun b ↦ supportCochain k G₂ Finset.univ b)
          rfl (by dsimp [r₁]; omega : m - p.val = m + 1 - r₁.val)
          (d₁ p.val α ⊗ₜ[k] β) := by
      dsimp only [tensorDiff, LinearMap.coe_mk, AddHom.coe_mk]
      have hpos : 0 < r₁.val := Nat.succ_pos p.val
      rw [dite_eq_left hpos]
      suffices hsec : (if h : r₁.val ≤ m then
          (-1 : k) ^ r₁.val • tcast (k := k)
            (C₁ := fun a ↦ supportCochain k G₁ Finset.univ a)
            (C₂ := fun b ↦ supportCochain k G₂ Finset.univ b)
            rfl (by omega : m - r₁.val + 1 = m + 1 - r₁.val)
            (TensorProduct.map LinearMap.id (d₂ (m - r₁.val))
              (Pi.single
                (M := fun q : Fin (m + 1) ↦
                  supportCochain k G₁ Finset.univ q.val ⊗[k]
                  supportCochain k G₂ Finset.univ (m - q.val))
                p (α ⊗ₜ[k] β) ⟨r₁.val, Nat.lt_succ_of_le h⟩))
          else (0 : supportCochain k G₁ Finset.univ r₁.val ⊗[k]
            supportCochain k G₂ Finset.univ (m + 1 - r₁.val))) = 0 by
        rw [hsec, add_zero]
        change tcast (k := k)
            (C₁ := fun a ↦ supportCochain k G₁ Finset.univ a)
            (C₂ := fun b ↦ supportCochain k G₂ Finset.univ b)
            (Nat.sub_add_cancel hpos) ((Nat.succ_sub_succ m p.val).symm)
            (TensorProduct.map (d₁ p.val) LinearMap.id
              (Pi.single
                (M := fun q : Fin (m + 1) ↦
                  supportCochain k G₁ Finset.univ q.val ⊗[k]
                  supportCochain k G₂ Finset.univ (m - q.val))
                p (α ⊗ₜ[k] β) p)) = _
        rw [Pi.single_eq_same, TensorProduct.map_tmul, LinearMap.id_apply]
      by_cases hle : r₁.val ≤ m
      · rw [dite_eq_left hle]
        have hne : (⟨r₁.val, Nat.lt_succ_of_le hle⟩ : Fin (m + 1)) ≠ p := fun h ↦
          Nat.succ_ne_self p.val (congrArg Fin.val h)
        rw [Pi.single_eq_of_ne hne, map_zero, map_zero, smul_zero]
      · rw [dite_eq_right hle]
    have ht2 : tensorDiff d₁ d₂ m (Pi.single p (α ⊗ₜ[k] β)) r₂ =
        (-1 : k) ^ p.val • tcast (k := k)
          (C₁ := fun a ↦ supportCochain k G₁ Finset.univ a)
          (C₂ := fun b ↦ supportCochain k G₂ Finset.univ b)
          rfl (by dsimp [r₂]; omega : m - p.val + 1 = m + 1 - r₂.val)
          (α ⊗ₜ[k] d₂ (m - p.val) β) := by
      dsimp only [tensorDiff, LinearMap.coe_mk, AddHom.coe_mk]
      have hle : r₂.val ≤ m := by dsimp [r₂]; omega
      rw [dite_eq_left hle]
      have hfirst : (if h : 0 < r₂.val then
          tcast (k := k)
            (C₁ := fun a ↦ supportCochain k G₁ Finset.univ a)
            (C₂ := fun b ↦ supportCochain k G₂ Finset.univ b)
            (Nat.sub_add_cancel h)
            (by omega : m - (r₂.val - 1) = m + 1 - r₂.val)
            (TensorProduct.map (d₁ (r₂.val - 1)) LinearMap.id
              (Pi.single
                (M := fun q : Fin (m + 1) ↦
                  supportCochain k G₁ Finset.univ q.val ⊗[k]
                  supportCochain k G₂ Finset.univ (m - q.val))
                p (α ⊗ₜ[k] β) ⟨r₂.val - 1, by have := p.isLt; dsimp [r₂]; omega⟩))
          else 0) = 0 := by
        split_ifs with hpos
        · have hne : (⟨r₂.val - 1, by have := p.isLt; dsimp [r₂]; omega⟩ : Fin (m + 1)) ≠ p :=
            fun h ↦ by
            have hv : p.val - 1 = p.val := congrArg Fin.val h
            have hpos' : 0 < p.val := hpos
            omega
          rw [Pi.single_eq_of_ne hne, map_zero, map_zero]
        · rfl
      rw [hfirst, zero_add]
      change (-1 : k) ^ p.val • tcast (k := k)
          (C₁ := fun a ↦ supportCochain k G₁ Finset.univ a)
          (C₂ := fun b ↦ supportCochain k G₂ Finset.univ b)
          rfl (by dsimp [r₂]; omega : m - p.val + 1 = m + 1 - r₂.val)
          (TensorProduct.map LinearMap.id (d₂ (m - p.val))
            (Pi.single
              (M := fun q : Fin (m + 1) ↦
                supportCochain k G₁ Finset.univ q.val ⊗[k]
                supportCochain k G₂ Finset.univ (m - q.val))
              p (α ⊗ₜ[k] β) p)) = _
      rw [Pi.single_eq_same, TensorProduct.map_tmul, LinearMap.id_apply]
    have hdom_tcast : ∀ (r : Fin (m + 2)) {q : ℕ} (hq : q = m + 1 - r.val)
        (x : supportCochain k G₁ Finset.univ r.val) (y : supportCochain k G₂ Finset.univ q),
        ((supportDomCongr (sumGraph G₁ G₂) (by omega : r.val + (m + 1 - r.val) = m + 1))
          (TensorProduct.lift (cupPair G₁ G₂ r.val (m + 1 - r.val))
            (tcast (k := k)
              (C₁ := fun a ↦ supportCochain k G₁ Finset.univ a)
              (C₂ := fun b ↦ supportCochain k G₂ Finset.univ b)
              rfl hq (x ⊗ₜ[k] y)))).val =
        (cupPair G₁ G₂ r.val q x y).val.domDomCongr (finCongr (by omega : r.val + q = m + 1)) := by
      intro r q hq x y; subst hq; rfl
    unfold sumTensorMap
    rw [LinearMap.sum_apply, Submodule.coe_sum]
    have hsum := Finset.sum_eq_add r₁ r₂ hrne
      (f := fun r : Fin (m + 2) ↦
        ((supportDomCongr (sumGraph G₁ G₂) (by omega : r.val + (m + 1 - r.val) = m + 1))
          (TensorProduct.lift (cupPair G₁ G₂ r.val (m + 1 - r.val))
            (tensorDiff d₁ d₂ m (Pi.single p (α ⊗ₜ[k] β)) r))).val)
      (fun r _ h1 ↦ by simp [htd r h1.1 h1.2]) (fun h ↦ absurd (Finset.mem_univ r₁) h)
      (fun h ↦ absurd (Finset.mem_univ r₂) h)
    dsimp only [LinearMap.comp_apply, LinearMap.proj_apply]
    rw [hsum, ht1, ht2, map_smul, map_smul, Submodule.coe_smul,
      hdom_tcast r₁ (by dsimp [r₁]; omega) (d₁ p.val α) β,
      hdom_tcast r₂ (by dsimp [r₂]; omega) α (d₂ (m - p.val) β)]
  rw [hRHS]
  ext v
  simp only [AlternatingMap.domDomCongr_apply, add_apply, smul_apply]
  have h1 : (v ∘ ⇑(finCongr (by omega : p.val + (m - p.val) + 1 = m + 1))) ∘
      ⇑(finCongr (by omega : p.val + 1 + (m - p.val) = p.val + (m - p.val) + 1)) =
      v ∘ ⇑(finCongr (by omega : p.val + 1 + (m - p.val) = m + 1)) := funext fun _ ↦ rfl
  have h2 : (v ∘ ⇑(finCongr (by omega : p.val + (m - p.val) + 1 = m + 1))) ∘
      ⇑(finCongr (by omega : p.val + (m - p.val + 1) = p.val + (m - p.val) + 1)) =
      v ∘ ⇑(finCongr (by omega : p.val + (m - p.val + 1) = m + 1)) := funext fun _ ↦ rfl
  rw [h1, h2]
  congr 1
  rw [← Int.cast_smul_eq_zsmul k, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl

private lemma sumTensorMap_comm_d (m : ℕ)
    (t : ∀ p : Fin (m + 1),
      supportCochain k G₁ Finset.univ p.val ⊗[k] supportCochain k G₂ Finset.univ (m - p.val)) :
    supportDifferential k (sumGraph G₁ G₂) Finset.univ m (sumTensorMap G₁ G₂ m t) =
      sumTensorMap G₁ G₂ (m + 1)
        (tensorDiff (supportDifferential k G₁ Finset.univ)
          (supportDifferential k G₂ Finset.univ) m t) := by
  have ht : t = ∑ p : Fin (m + 1), Pi.single p (t p) := by
    funext p; rw [Finset.sum_apply, Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
    · simp
    · intro p' _ hp'; simp [Ne.symm hp']
  conv_lhs => rw [ht]
  conv_rhs => rw [ht]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  refine TensorProduct.inductionOn (t p)
    (fun α β ↦ sumTensorMap_comm_d_single G₁ G₂ m p α β)
    (fun x y hx hy ↦ by simp [Pi.single_add, map_add, hx, hy])

private abbrev EssIdx {W : Type u} [Fintype W] [LinearOrder W]
    (H : SimpleGraph W) (p : ℕ) :=
  { S : LieCohomology.Compute.CochainIdx (W ⊕ₗ OrderedEdge H) p //
    S.val.biUnion (fun x ↦ genSupport H (ofLex x)) = Finset.univ }

private noncomputable def essBasis {W : Type u} [Fintype W] [LinearOrder W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (p : ℕ) :
    Module.Basis (EssIdx H p) k (supportCochain k H Finset.univ p) := by
  let b : Module.Basis (W ⊕ₗ OrderedEdge H) k (DaniMainkar k H) := (basis k H).reindex toLex
  have hmem : ∀ S : EssIdx H p, LieCohomology.Compute.basisCochain b S.val ∈
      supportCochain k H Finset.univ p := fun S f hf ↦ by
    have hbf : b ∘ toLex ∘ f = genElem k H ∘ f := funext fun i ↦ basis_eq_genElem k H (f i)
    rw [← hbf]
    have hne : Finset.univ.image (toLex ∘ f) ≠ S.val.val := by
      intro heq; apply hf; rw [← S.property, ← heq]
      ext v; simp [tupleSupport, Finset.mem_biUnion, Finset.mem_image]
    by_cases hinj : Function.Injective f
    · let T : LieCohomology.Compute.CochainIdx (W ⊕ₗ OrderedEdge H) p :=
        ⟨Finset.univ.image (toLex ∘ f), by
          rw [Finset.card_image_of_injective _ (toLex.injective.comp hinj), Finset.card_fin]⟩
      have hTS : S.val ≠ T := fun h ↦ hne (congrArg Subtype.val h).symm
      have hrange : ∀ i, toLex (f i) ∈ Set.range (T.val.orderEmbOfFin T.property) := fun i ↦ by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      let g : Fin p → Fin p := fun i ↦ Classical.choose (hrange i)
      have hg : ∀ i, T.val.orderEmbOfFin T.property (g i) = toLex (f i) :=
        fun i ↦ Classical.choose_spec (hrange i)
      let σ : Equiv.Perm (Fin p) := Equiv.ofBijective g
        (Finite.injective_iff_bijective.mp fun i j hij ↦
          toLex.injective.comp hinj (by
            dsimp only [Function.comp_apply]; rw [← hg i, ← hg j, hij]))
      have hcomp : b ∘ toLex ∘ f = (b ∘ T.val.orderEmbOfFin T.property) ∘ σ := by
        funext i; simp [σ, hg]
      rw [hcomp, (LieCohomology.Compute.basisCochain b S.val).map_perm]
      have h0 : LieCohomology.Compute.basisCochain b S.val
          (b ∘ T.val.orderEmbOfFin T.property) = 0 := by
        rw [LieCohomology.Compute.basisCochain_apply_orderEmbOfFin]
        exact ite_eq_right hTS
      rw [h0, smul_zero]
    · unfold Function.Injective at hinj; push Not at hinj
      obtain ⟨i, j, hij, hne'⟩ := hinj
      exact (LieCohomology.Compute.basisCochain b S.val).map_eq_zero_of_eq _
        (i := i) (j := j) (by simp [hij]) hne'
  let toK : TrivialLieModule k (DaniMainkar k H) k →ₗ[k] k :=
    { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine Module.Basis.ofEquivFun
    { toFun := fun α S ↦ toK (α.val (b ∘ S.val.val.orderEmbOfFin S.val.property))
      invFun := fun g ↦ ∑ S : EssIdx H p, g S • ⟨LieCohomology.Compute.basisCochain b S.val, hmem S⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun α ↦ Subtype.ext <|
        LieCohomology.Compute.cochain_eq_of_eq_on_orderEmbOfFin b fun T ↦ by
          dsimp only
          rw [Submodule.coe_sum, sum_apply]
          by_cases hT : T.val.biUnion (fun x ↦ genSupport H (ofLex x)) = Finset.univ
          · rw [Finset.sum_eq_single_of_mem ⟨T, hT⟩ (Finset.mem_univ _)]
            · change (toK (α.val (b ∘ T.val.orderEmbOfFin T.property))) •
                (LieCohomology.Compute.basisCochain b T (b ∘ T.val.orderEmbOfFin T.property)) = _
              rw [LieCohomology.Compute.basisCochain_apply_orderEmbOfFin, ite_eq_left rfl]
              exact mul_one (toK (α.val (b ∘ T.val.orderEmbOfFin T.property)))
            · intro S _ hS
              have hne : S.val ≠ T := fun h ↦ hS (Subtype.ext h)
              change (toK (α.val (b ∘ S.val.val.orderEmbOfFin S.val.property))) •
                (LieCohomology.Compute.basisCochain b S.val
                  (b ∘ T.val.orderEmbOfFin T.property)) = 0
              rw [LieCohomology.Compute.basisCochain_apply_orderEmbOfFin, ite_eq_right hne]
              exact mul_zero (toK (α.val (b ∘ S.val.val.orderEmbOfFin S.val.property)))
          · have hLHS : ∑ S : EssIdx H p,
                ((toK (α.val (b ∘ S.val.val.orderEmbOfFin S.val.property)) •
                  (⟨LieCohomology.Compute.basisCochain b S.val, hmem S⟩ :
                    supportCochain k H Finset.univ p)).val
                  (b ∘ T.val.orderEmbOfFin T.property)) = 0 :=
              Finset.sum_eq_zero fun S _ ↦ by
                have hne : S.val ≠ T := fun h ↦ hT (h ▸ S.property)
                change (toK (α.val (b ∘ S.val.val.orderEmbOfFin S.val.property))) •
                  (LieCohomology.Compute.basisCochain b S.val
                    (b ∘ T.val.orderEmbOfFin T.property)) = 0
                rw [LieCohomology.Compute.basisCochain_apply_orderEmbOfFin, ite_eq_right hne]
                exact mul_zero (toK (α.val (b ∘ S.val.val.orderEmbOfFin S.val.property)))
            have hRHS : α.val (b ∘ T.val.orderEmbOfFin T.property) = 0 := by
              let f : Fin p → W ⊕ OrderedEdge H := fun i ↦ ofLex (T.val.orderEmbOfFin T.property i)
              have hsupp : tupleSupport H f ≠ Finset.univ := by
                intro heq; apply hT; rw [← heq]
                ext v; simp only [tupleSupport, Finset.mem_biUnion, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨x, hx, hv⟩
                  have hx' : x ∈ Set.range (T.val.orderEmbOfFin T.property) := by
                    rw [Finset.range_orderEmbOfFin]; exact hx
                  obtain ⟨i, rfl⟩ := hx'; exact ⟨i, hv⟩
                · rintro ⟨i, hv⟩
                  exact ⟨T.val.orderEmbOfFin T.property i,
                    Finset.orderEmbOfFin_mem T.val T.property i, hv⟩
              rw [show b ∘ T.val.orderEmbOfFin T.property = genElem k H ∘ f from
                funext fun i ↦ basis_eq_genElem k H (f i)]
              exact α.property f hsupp
            rw [hLHS, hRHS]
      right_inv := fun g ↦ funext fun T ↦ by
        dsimp only
        rw [Submodule.coe_sum, sum_apply, Finset.sum_eq_single_of_mem T (Finset.mem_univ T)]
        · change (g T) •
            (LieCohomology.Compute.basisCochain b T.val
              (b ∘ T.val.val.orderEmbOfFin T.val.property)) = g T
          rw [LieCohomology.Compute.basisCochain_apply_orderEmbOfFin, ite_eq_left rfl]
          exact mul_one (g T)
        · intro S _ hS
          have hne : S.val ≠ T.val := fun h ↦ hS (Subtype.ext h)
          change (g S) •
            (LieCohomology.Compute.basisCochain b S.val
              (b ∘ T.val.val.orderEmbOfFin T.val.property)) = 0
          rw [LieCohomology.Compute.basisCochain_apply_orderEmbOfFin, ite_eq_right hne]
          exact mul_zero (g S) }

private lemma essBasis_apply {W : Type u} [Fintype W] [LinearOrder W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (p : ℕ) (S : EssIdx H p) :
    (essBasis (k := k) H p S).val =
      LieCohomology.Compute.basisCochain ((basis k H).reindex toLex) S.val := by
  let b : Module.Basis (W ⊕ₗ OrderedEdge H) k (DaniMainkar k H) := (basis k H).reindex toLex
  refine LieCohomology.Compute.cochain_eq_of_eq_on_orderEmbOfFin b fun T ↦ ?_
  by_cases hT : T.val.biUnion (fun x ↦ genSupport H (ofLex x)) = Finset.univ
  · classical
    have h := congrArg (fun f ↦ f ⟨T, hT⟩) ((essBasis (k := k) H p).repr_self S)
    rw [essBasis, Module.Basis.ofEquivFun_repr_apply, Finsupp.single_apply] at h
    rw [LieCohomology.Compute.basisCochain_apply_orderEmbOfFin]
    by_cases hST : S.val = T
    · have hEq : (⟨T, hT⟩ : EssIdx H p) = S := Subtype.ext hST.symm
      rw [ite_eq_left hEq] at h; rw [ite_eq_left hST]; exact h
    · have hne : (⟨T, hT⟩ : EssIdx H p) ≠ S := fun heq ↦ hST (congrArg Subtype.val heq).symm
      rw [ite_eq_right hne] at h; rw [ite_eq_right hST]; exact h
  · have hne : S.val ≠ T := fun h ↦ hT (h ▸ S.property)
    rw [LieCohomology.Compute.basisCochain_apply_orderEmbOfFin, ite_eq_right hne]
    let f : Fin p → W ⊕ OrderedEdge H := fun i ↦ ofLex (T.val.orderEmbOfFin T.property i)
    rw [show b ∘ T.val.orderEmbOfFin T.property = genElem k H ∘ f from
      funext fun i ↦ basis_eq_genElem k H (f i)]
    refine (essBasis (k := k) H p S).property f fun heq ↦ hT ?_
    rw [← heq]; ext v; simp only [tupleSupport, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, hv⟩
      have hx' : x ∈ Set.range (T.val.orderEmbOfFin T.property) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨i, rfl⟩ := hx'; exact ⟨i, hv⟩
    · rintro ⟨i, hv⟩
      exact ⟨T.val.orderEmbOfFin T.property i, Finset.orderEmbOfFin_mem T.val T.property i, hv⟩

private lemma essIdx_sigma_ext {m : ℕ}
    {a b : Σ p : Fin (m + 1), EssIdx G₁ p.val × EssIdx G₂ (m - p.val)}
    (hp : a.1 = b.1) (h1 : a.2.1.val.val = b.2.1.val.val) (h2 : a.2.2.val.val = b.2.2.val.val) :
    a = b := by
  rcases a with ⟨pa, ⟨⟨sa1, hsa1⟩, hba1⟩, ⟨⟨sa2, hsa2⟩, hba2⟩⟩
  rcases b with ⟨pb, ⟨⟨sb1, hsb1⟩, hbb1⟩, ⟨⟨sb2, hsb2⟩, hbb2⟩⟩
  dsimp only at hp h1 h2
  subst hp; subst h1; subst h2; rfl

private def essIdxEquiv [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (m : ℕ) :
    (Σ p : Fin (m + 1), EssIdx G₁ p.val × EssIdx G₂ (m - p.val)) ≃
      EssIdx (sumGraph G₁ G₂) m where
  toFun := fun ⟨p, S₁, S₂⟩ ↦
    let s1 := S₁.val.val.map (embLex₁ G₁ G₂)
    let s2 := S₂.val.val.map (embLex₂ G₁ G₂)
    have hdisj : Disjoint s1 s2 := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp (by dsimp only [s1] at hz1; exact hz1)
      obtain ⟨y, _, hy⟩ := Finset.mem_map.mp (by dsimp only [s2] at hz2; exact hz2)
      exact Set.disjoint_left.mp (disjoint_embLex G₁ G₂) ⟨x, rfl⟩ ⟨y, hy⟩
    ⟨⟨s1 ∪ s2, by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
        S₁.val.property, S₂.val.property]; omega⟩, by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_union, s1, s2, Finset.mem_map,
        Finset.mem_univ, iff_true]
      cases hv : ofLex v with
      | inl a =>
        obtain ⟨x, hx, ha⟩ := Finset.mem_biUnion.mp (S₁.property ▸ Finset.mem_univ a)
        refine ⟨embLex₁ G₁ G₂ x, Or.inl ⟨x, hx, rfl⟩, ?_⟩
        change v ∈ genSupport (sumGraph G₁ G₂) (sumGenEmb₁ G₁ G₂ (ofLex x))
        rw [genSupport_sumGenEmb₁, Finset.mem_image]
        exact ⟨a, ha, (congrArg toLex hv.symm).trans (toLex_ofLex v)⟩
      | inr b =>
        obtain ⟨y, hy, hb⟩ := Finset.mem_biUnion.mp (S₂.property ▸ Finset.mem_univ b)
        refine ⟨embLex₂ G₁ G₂ y, Or.inr ⟨y, hy, rfl⟩, ?_⟩
        change v ∈ genSupport (sumGraph G₁ G₂) (sumGenEmb₂ G₁ G₂ (ofLex y))
        rw [genSupport_sumGenEmb₂, Finset.mem_image]
        exact ⟨b, hb, (congrArg toLex hv.symm).trans (toLex_ofLex v)⟩⟩
  invFun T :=
    let s1 : Finset (V₁ ⊕ₗ OrderedEdge G₁) := Finset.univ.filter fun x ↦ embLex₁ G₁ G₂ x ∈ T.val.val
    let s2 : Finset (V₂ ⊕ₗ OrderedEdge G₂) := Finset.univ.filter fun y ↦ embLex₂ G₁ G₂ y ∈ T.val.val
    have hcard : s1.card + s2.card = m := by
      have hdisj : Disjoint (s1.map (embLex₁ G₁ G₂)) (s2.map (embLex₂ G₁ G₂)) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hz1
        obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hz2
        exact Set.disjoint_left.mp (disjoint_embLex G₁ G₂) ⟨x, rfl⟩ ⟨y, hy⟩
      have hunion : s1.map (embLex₁ G₁ G₂) ∪ s2.map (embLex₂ G₁ G₂) = T.val.val := by
        ext z
        simp only [Finset.mem_union, Finset.mem_map, s1, s2, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro (⟨_, hz, rfl⟩ | ⟨_, hz, rfl⟩) <;> exact hz
        · intro hz
          rcases h : (sumGenEquiv G₁ G₂).symm (ofLex z) with x | y
          · have hzx := embLex₁_toLex_of_symm G₁ G₂ h
            exact Or.inl ⟨toLex x, by rw [hzx]; exact hz, hzx⟩
          · have hzy := embLex₂_toLex_of_symm G₁ G₂ h
            exact Or.inr ⟨toLex y, by rw [hzy]; exact hz, hzy⟩
      have := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
        T.val.property] at this
      exact this
    ⟨⟨s1.card, by omega⟩,
     ⟨⟨s1, rfl⟩, by
      ext a; simp only [Finset.mem_biUnion, s1, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      obtain ⟨z, hz, ha⟩ := Finset.mem_biUnion.mp (T.property ▸ Finset.mem_univ (toLex (Sum.inl a)))
      rcases h : (sumGenEquiv G₁ G₂).symm (ofLex z) with x | y
      · have hzx := embLex₁_toLex_of_symm G₁ G₂ h
        refine ⟨toLex x, hzx.symm ▸ hz, ?_⟩
        rw [← hzx] at ha
        change toLex (Sum.inl a) ∈ genSupport (sumGraph G₁ G₂) (sumGenEmb₁ G₁ G₂ x) at ha
        rw [genSupport_sumGenEmb₁, Finset.mem_image] at ha
        obtain ⟨a', ha', heq⟩ := ha
        have : a' = a := Sum.inl.inj (toLex.injective heq)
        subst this; exact ha'
      · have hzy := embLex₂_toLex_of_symm G₁ G₂ h
        rw [← hzy] at ha
        change toLex (Sum.inl a) ∈ genSupport (sumGraph G₁ G₂) (sumGenEmb₂ G₁ G₂ y) at ha
        rw [genSupport_sumGenEmb₂, Finset.mem_image] at ha
        obtain ⟨_, _, heq⟩ := ha; cases toLex.injective heq⟩,
     ⟨⟨s2, Nat.eq_sub_of_add_eq' hcard⟩, by
      ext b; simp only [Finset.mem_biUnion, s2, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      obtain ⟨z, hz, hb⟩ := Finset.mem_biUnion.mp (T.property ▸ Finset.mem_univ (toLex (Sum.inr b)))
      rcases h : (sumGenEquiv G₁ G₂).symm (ofLex z) with x | y
      · have hzx := embLex₁_toLex_of_symm G₁ G₂ h
        rw [← hzx] at hb
        change toLex (Sum.inr b) ∈ genSupport (sumGraph G₁ G₂) (sumGenEmb₁ G₁ G₂ x) at hb
        rw [genSupport_sumGenEmb₁, Finset.mem_image] at hb
        obtain ⟨_, _, heq⟩ := hb; cases toLex.injective heq
      · have hzy := embLex₂_toLex_of_symm G₁ G₂ h
        refine ⟨toLex y, by rw [hzy]; exact hz, ?_⟩
        rw [← hzy] at hb
        change toLex (Sum.inr b) ∈ genSupport (sumGraph G₁ G₂) (sumGenEmb₂ G₁ G₂ y) at hb
        rw [genSupport_sumGenEmb₂, Finset.mem_image] at hb
        obtain ⟨b', hb', heq⟩ := hb
        have : b' = b := Sum.inr.inj (toLex.injective heq)
        subst this; exact hb'⟩⟩
  left_inv := fun ⟨p, S₁, S₂⟩ ↦ by
    have hs1 : Finset.univ.filter (fun x ↦ embLex₁ G₁ G₂ x ∈
        S₁.val.val.map (embLex₁ G₁ G₂) ∪ S₂.val.val.map (embLex₂ G₁ G₂)) = S₁.val.val := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map]
      constructor
      · rintro (⟨x', hx', h⟩ | ⟨y, _, h⟩)
        · exact (embLex₁ G₁ G₂).injective h ▸ hx'
        · exact absurd ⟨y, h⟩ (fun hy ↦ Set.disjoint_left.mp (disjoint_embLex G₁ G₂) ⟨x, rfl⟩ hy)
      · intro hx; exact Or.inl ⟨x, hx, rfl⟩
    have hs2 : Finset.univ.filter (fun y ↦ embLex₂ G₁ G₂ y ∈
        S₁.val.val.map (embLex₁ G₁ G₂) ∪ S₂.val.val.map (embLex₂ G₁ G₂)) = S₂.val.val := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map]
      constructor
      · rintro (⟨x, _, h⟩ | ⟨y', hy', h⟩)
        · exact absurd ⟨y, rfl⟩ (fun hy ↦ Set.disjoint_left.mp (disjoint_embLex G₁ G₂) ⟨x, h⟩ hy)
        · exact (embLex₂ G₁ G₂).injective h ▸ hy'
      · intro hy; exact Or.inr ⟨y, hy, rfl⟩
    exact essIdx_sigma_ext G₁ G₂ (Fin.ext (by dsimp only; rw [hs1, S₁.val.property])) hs1 hs2
  right_inv T := by
    apply Subtype.ext; apply Subtype.ext; ext z
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, hz, rfl⟩ | ⟨_, hz, rfl⟩) <;> exact hz
    · intro hz
      rcases h : (sumGenEquiv G₁ G₂).symm (ofLex z) with x | y
      · have hzx := embLex₁_toLex_of_symm G₁ G₂ h
        exact Or.inl ⟨toLex x, hzx.symm ▸ hz, hzx⟩
      · have hzy := embLex₂_toLex_of_symm G₁ G₂ h
        exact Or.inr ⟨toLex y, hzy.symm ▸ hz, hzy⟩

private lemma essIdxEquiv_mem_left [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (m : ℕ)
    (p : Fin (m + 1)) (S₁ : EssIdx G₁ p.val) (S₂ : EssIdx G₂ (m - p.val))
    {x : V₁ ⊕ₗ OrderedEdge G₁} (hx : x ∈ S₁.val.val) :
    embLex₁ G₁ G₂ x ∈ (essIdxEquiv G₁ G₂ m ⟨p, S₁, S₂⟩).val.val :=
  Finset.mem_union_left _ (Finset.mem_map.mpr ⟨x, hx, rfl⟩)

private lemma essIdxEquiv_mem_right [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (m : ℕ)
    (p : Fin (m + 1)) (S₁ : EssIdx G₁ p.val) (S₂ : EssIdx G₂ (m - p.val))
    {y : V₂ ⊕ₗ OrderedEdge G₂} (hy : y ∈ S₂.val.val) :
    embLex₂ G₁ G₂ y ∈ (essIdxEquiv G₁ G₂ m ⟨p, S₁, S₂⟩).val.val :=
  Finset.mem_union_right _ (Finset.mem_map.mpr ⟨y, hy, rfl⟩)

/-- Diagonal evaluation of `cupPair` on essential basis elements equals `sign τ₀`. -/
private lemma sumTensorMap_essBasis_diag [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (m : ℕ) (p : Fin (m + 1)) (S₁ : EssIdx G₁ p.val) (S₂ : EssIdx G₂ (m - p.val))
    (g₀ : Fin p.val ⊕ Fin (m - p.val) → Fin (p.val + (m - p.val)))
    (τ₀ : Equiv.Perm (Fin p.val ⊕ Fin (m - p.val)))
    (hτ₀_val : ∀ x, finSumFinEquiv (τ₀ x) = g₀ x)
    (hg₀_spec_l : ∀ a,
      (essIdxEquiv G₁ G₂ m ⟨p, S₁, S₂⟩).val.val.orderEmbOfFin
        (essIdxEquiv G₁ G₂ m ⟨p, S₁, S₂⟩).val.property
        (finCongr (by omega : p.val + (m - p.val) = m) (g₀ (Sum.inl a))) =
      embLex₁ G₁ G₂ (S₁.val.val.orderEmbOfFin S₁.val.property a))
    (hg₀_spec_r : ∀ b,
      (essIdxEquiv G₁ G₂ m ⟨p, S₁, S₂⟩).val.val.orderEmbOfFin
        (essIdxEquiv G₁ G₂ m ⟨p, S₁, S₂⟩).val.property
        (finCongr (by omega : p.val + (m - p.val) = m) (g₀ (Sum.inr b))) =
      embLex₂ G₁ G₂ (S₂.val.val.orderEmbOfFin S₂.val.property b)) :
    (cupPair (k := k) G₁ G₂ p.val (m - p.val)
        (essBasis (k := k) G₁ p.val S₁) (essBasis (k := k) G₂ (m - p.val) S₂)).val
      (((basis k (sumGraph G₁ G₂)).reindex toLex) ∘
        (essIdxEquiv G₁ G₂ m ⟨p, S₁, S₂⟩).val.val.orderEmbOfFin
          (essIdxEquiv G₁ G₂ m ⟨p, S₁, S₂⟩).val.property ∘
        finCongr (by omega : p.val + (m - p.val) = m)) =
    ((Equiv.Perm.sign τ₀ : ℤ) : k) := by
  let T₀ := essIdxEquiv G₁ G₂ m ⟨p, S₁, S₂⟩
  let bGLex := (basis k (sumGraph G₁ G₂)).reindex toLex
  let b₁Lex := (basis k G₁).reindex toLex
  let b₂Lex := (basis k G₂).reindex toLex
  let b₁ := essBasis (k := k) G₁ p.val
  let b₂ := essBasis (k := k) G₂ (m - p.val)
  let v : Fin (p.val + (m - p.val)) → DaniMainkar k (sumGraph G₁ G₂) :=
    bGLex ∘ T₀.val.val.orderEmbOfFin T₀.val.property ∘
      finCongr (by omega : p.val + (m - p.val) = m)
  change (LieModule.Cohomology.cupProduct k (DaniMainkar k (sumGraph G₁ G₂))
      (trivialMul (k := k) (DaniMainkar k (sumGraph G₁ G₂))) p.val (m - p.val)
      (pullbackCochain (sumProj₁ G₁ G₂) p.val (b₁ S₁).val)
      (pullbackCochain (sumProj₂ G₁ G₂) (m - p.val) (b₂ S₂).val) v : k) = _
  rw [scalarCup_apply_sum (k := k)]
  refine (Finset.sum_eq_single_of_mem (Quotient.mk'' τ₀) (Finset.mem_univ _) ?_).trans ?_
  · intro σ _ hσ
    induction σ using Quotient.inductionOn with | _ τ =>
    rw [cupSummand_scalar_mk (k := k)]
    have hnot : ∃ x : Fin p.val ⊕ Fin (m - p.val), ((τ₀⁻¹ * τ) x).isLeft ≠ x.isLeft := by
      by_contra hall; push Not at hall
      apply hσ; apply Quotient.sound
      let π := τ₀⁻¹ * τ
      have hπL : ∀ a : Fin p.val, ∃ a' : Fin p.val, π (Sum.inl a) = Sum.inl a' := fun a ↦ by
        cases h : π (Sum.inl a) with
        | inl a' => exact ⟨a', rfl⟩
        | inr _ => exact absurd (hall (Sum.inl a)) (by simp [π, h])
      have hπR : ∀ b : Fin (m - p.val),
          ∃ b' : Fin (m - p.val), π (Sum.inr b) = Sum.inr b' := fun b ↦ by
        cases h : π (Sum.inr b) with
        | inr b' => exact ⟨b', rfl⟩
        | inl _ => exact absurd (hall (Sum.inr b)) (by simp [π, h])
      choose fl hfl using hπL
      choose fr hfr using hπR
      let sl : Equiv.Perm (Fin p.val) := Equiv.ofBijective fl
        (Finite.injective_iff_bijective.mp fun a₁ a₂ h ↦
          Sum.inl.inj (π.injective (by rw [hfl a₁, hfl a₂, h])))
      let sr : Equiv.Perm (Fin (m - p.val)) := Equiv.ofBijective fr
        (Finite.injective_iff_bijective.mp fun b₁ b₂ h ↦
          Sum.inr.inj (π.injective (by rw [hfr b₁, hfr b₂, h])))
      have heq_perm : Equiv.Perm.sumCongr sl sr = π := by
        ext x; cases x with
        | inl a => exact (hfl a).symm
        | inr b => exact (hfr b).symm
      refine QuotientGroup.leftRel_apply.mpr ⟨(sl⁻¹, sr⁻¹), ?_⟩
      change (Equiv.Perm.sumCongr sl sr)⁻¹ = τ⁻¹ * τ₀
      rw [heq_perm, mul_inv_rev, inv_inv]
    obtain ⟨x, hx⟩ := hnot
    let lhs (τ : Equiv.Perm (Fin p.val ⊕ Fin (m - p.val))) : k :=
      (b₁ S₁).val (fun a ↦ sumProj₁ G₁ G₂ (v (finSumFinEquiv (τ (Sum.inl a)))))
    let rhs (τ : Equiv.Perm (Fin p.val ⊕ Fin (m - p.val))) : k :=
      (b₂ S₂).val (fun b ↦ sumProj₂ G₁ G₂ (v (finSumFinEquiv (τ (Sum.inr b)))))
    suffices hzero : lhs τ * rhs τ = 0 by
      change (Equiv.Perm.sign τ : ℤ) • (lhs τ * rhs τ) = 0
      rw [hzero, smul_zero]
    cases x with
    | inl a =>
      cases h : (τ₀⁻¹ * τ) (Sum.inl a) with
      | inl _ => simp [h] at hx
      | inr b =>
        have hτ : τ (Sum.inl a) = τ₀ (Sum.inr b) := by
          have := congrArg τ₀ h; simpa [Equiv.Perm.mul_apply] using this
        have h0 : lhs τ = 0 := by
          refine (b₁ S₁).val.map_coord_zero a ?_
          dsimp only [v, Function.comp_apply]
          rw [hτ, hτ₀_val, hg₀_spec_r]
          change sumProj₁ G₁ G₂ (basis k (sumGraph G₁ G₂) (sumGenEmb₂ G₁ G₂ _)) = 0
          rw [basis_eq_genElem]
          exact sumProj₁_genElem_emb₂ G₁ G₂ _
        rw [h0, zero_mul]
    | inr b =>
      cases h : (τ₀⁻¹ * τ) (Sum.inr b) with
      | inr _ => simp [h] at hx
      | inl a =>
        have hτ : τ (Sum.inr b) = τ₀ (Sum.inl a) := by
          have := congrArg τ₀ h; simpa [Equiv.Perm.mul_apply] using this
        have h0 : rhs τ = 0 := by
          refine (b₂ S₂).val.map_coord_zero b ?_
          dsimp only [v, Function.comp_apply]
          rw [hτ, hτ₀_val, hg₀_spec_l]
          change sumProj₂ G₁ G₂ (basis k (sumGraph G₁ G₂) (sumGenEmb₁ G₁ G₂ _)) = 0
          rw [basis_eq_genElem]
          exact sumProj₂_genElem_emb₁ G₁ G₂ _
        rw [h0, mul_zero]
  · rw [cupSummand_scalar_mk (k := k)]
    have hL_arg : (fun a ↦ sumProj₁ G₁ G₂ (v (finSumFinEquiv (τ₀ (Sum.inl a))))) =
        b₁Lex ∘ S₁.val.val.orderEmbOfFin S₁.val.property := funext fun a ↦ by
      dsimp only [v, Function.comp_apply]
      rw [hτ₀_val, hg₀_spec_l]
      change sumProj₁ G₁ G₂ (basis k (sumGraph G₁ G₂) (sumGenEmb₁ G₁ G₂ _)) = basis k G₁ (ofLex _)
      rw [basis_eq_genElem, basis_eq_genElem]
      exact sumProj₁_genElem_emb₁ G₁ G₂ _
    have hR_arg : (fun b ↦ sumProj₂ G₁ G₂ (v (finSumFinEquiv (τ₀ (Sum.inr b))))) =
        b₂Lex ∘ S₂.val.val.orderEmbOfFin S₂.val.property := funext fun b ↦ by
      dsimp only [v, Function.comp_apply]
      rw [hτ₀_val, hg₀_spec_r]
      change sumProj₂ G₁ G₂ (basis k (sumGraph G₁ G₂) (sumGenEmb₂ G₁ G₂ _)) = basis k G₂ (ofLex _)
      rw [basis_eq_genElem, basis_eq_genElem]
      exact sumProj₂_genElem_emb₂ G₁ G₂ _
    let l0 : k := (b₁ S₁).val (fun a ↦ sumProj₁ G₁ G₂ (v (finSumFinEquiv (τ₀ (Sum.inl a)))))
    let r0 : k := (b₂ S₂).val (fun b ↦ sumProj₂ G₁ G₂ (v (finSumFinEquiv (τ₀ (Sum.inr b)))))
    change (Equiv.Perm.sign τ₀ : ℤ) • (l0 * r0) = _
    have hl0 : l0 = 1 := by
      dsimp only [l0]; rw [hL_arg, essBasis_apply,
        LieCohomology.Compute.basisCochain_apply_orderEmbOfFin, ite_eq_left rfl]
    have hr0 : r0 = 1 := by
      dsimp only [r0]; rw [hR_arg, essBasis_apply,
        LieCohomology.Compute.basisCochain_apply_orderEmbOfFin, ite_eq_left rfl]
    rw [hl0, hr0, mul_one, zsmul_eq_mul, mul_one]

/-- Off-diagonal evaluation of `cupPair` on essential basis elements vanishes. -/
private lemma sumTensorMap_essBasis_offDiag [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (m : ℕ) (p : Fin (m + 1)) (S₁ : EssIdx G₁ p.val) (S₂ : EssIdx G₂ (m - p.val))
    (T : EssIdx (sumGraph G₁ G₂) m) (hT : T ≠ essIdxEquiv G₁ G₂ m ⟨p, S₁, S₂⟩) :
    (cupPair (k := k) G₁ G₂ p.val (m - p.val)
        (essBasis (k := k) G₁ p.val S₁) (essBasis (k := k) G₂ (m - p.val) S₂)).val
      (((basis k (sumGraph G₁ G₂)).reindex toLex) ∘
        T.val.val.orderEmbOfFin T.val.property ∘
        finCongr (by omega : p.val + (m - p.val) = m)) = 0 := by
  let T₀ := essIdxEquiv G₁ G₂ m ⟨p, S₁, S₂⟩
  let bGLex := (basis k (sumGraph G₁ G₂)).reindex toLex
  let b₁Lex := (basis k G₁).reindex toLex
  let b₂Lex := (basis k G₂).reindex toLex
  let b₁ := essBasis (k := k) G₁ p.val
  let b₂ := essBasis (k := k) G₂ (m - p.val)
  let v : Fin (p.val + (m - p.val)) → DaniMainkar k (sumGraph G₁ G₂) :=
    bGLex ∘ T.val.val.orderEmbOfFin T.val.property ∘
      finCongr (by omega : p.val + (m - p.val) = m)
  change (LieModule.Cohomology.cupProduct k (DaniMainkar k (sumGraph G₁ G₂))
      (trivialMul (k := k) (DaniMainkar k (sumGraph G₁ G₂))) p.val (m - p.val)
      (pullbackCochain (sumProj₁ G₁ G₂) p.val (b₁ S₁).val)
      (pullbackCochain (sumProj₂ G₁ G₂) (m - p.val) (b₂ S₂).val) v : k) = 0
  rw [scalarCup_apply_sum (k := k)]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  induction σ using Quotient.inductionOn with | _ τ =>
  rw [cupSummand_scalar_mk (k := k)]
  have hne_set : T.val.val ≠ T₀.val.val := fun h ↦ hT (Subtype.ext (Subtype.ext h))
  have hsub_or : ¬T.val.val ⊆ T₀.val.val := fun hsub ↦
    hne_set (Finset.eq_of_subset_of_card_le hsub (by rw [T.val.property, T₀.val.property]))
  obtain ⟨z, hzT, hzT0⟩ := Finset.not_subset.mp hsub_or
  have hz_range : z ∈ Set.range (T.val.val.orderEmbOfFin T.val.property) := by
    rw [Finset.range_orderEmbOfFin]; exact hzT
  obtain ⟨idx, hidx⟩ := hz_range
  let pre := τ⁻¹ (finSumFinEquiv.symm (finCongr (by omega : m = p.val + (m - p.val)) idx))
  have hpre : finSumFinEquiv (τ pre) = finCongr (by omega : m = p.val + (m - p.val)) idx := by
    simp [pre]
  let lhs : k := (b₁ S₁).val (fun a ↦ sumProj₁ G₁ G₂ (v (finSumFinEquiv (τ (Sum.inl a)))))
  let rhs : k := (b₂ S₂).val (fun b ↦ sumProj₂ G₁ G₂ (v (finSumFinEquiv (τ (Sum.inr b)))))
  suffices hzero : lhs * rhs = 0 by
    change (Equiv.Perm.sign τ : ℤ) • (lhs * rhs) = 0
    rw [hzero, smul_zero]
  cases hpre_val : pre with
    | inl a =>
      have h0 : lhs = 0 := by
        dsimp only [lhs]
        have hv_eq : v (finSumFinEquiv (τ (Sum.inl a))) =
            basis k (sumGraph G₁ G₂) (ofLex z) := by
          dsimp only [v, Function.comp_apply]
          rw [← hpre_val, hpre]; simp [bGLex, hidx]
        rcases hsum : (sumGenEquiv G₁ G₂).symm (ofLex z) with x | y
        · have hzx : z = embLex₁ G₁ G₂ (toLex x) := (embLex₁_toLex_of_symm G₁ G₂ hsum).symm
          have hx_not : toLex x ∉ S₁.val.val := fun hxS ↦
            hzT0 (hzx ▸ Finset.mem_union_left _ (Finset.mem_map.mpr ⟨toLex x, hxS, rfl⟩))
          rw [essBasis_apply]
          change Matrix.det (fun i j : Fin p.val ↦
            b₁Lex.repr (sumProj₁ G₁ G₂ (v (finSumFinEquiv (τ (Sum.inl i)))))
              (S₁.val.val.orderEmbOfFin S₁.val.property j)) = 0
          refine Matrix.det_eq_zero_of_row_eq_zero a fun j ↦ ?_
          rw [hv_eq, hzx]
          change b₁Lex.repr (sumProj₁ G₁ G₂ (basis k (sumGraph G₁ G₂) (sumGenEmb₁ G₁ G₂ x)))
              (S₁.val.val.orderEmbOfFin S₁.val.property j) = 0
          have hp : sumProj₁ G₁ G₂ (basis k (sumGraph G₁ G₂) (sumGenEmb₁ G₁ G₂ x)) =
              basis k G₁ x := by
            rw [basis_eq_genElem, basis_eq_genElem]
            convert sumProj₁_genElem_emb₁ (k := k) G₁ G₂ x
          rw [hp]
          change (b₁Lex.repr (b₁Lex (toLex x))) _ = 0
          rw [b₁Lex.repr_self, Finsupp.single_apply, ite_eq_right]
          intro heq; exact hx_not (heq ▸ Finset.orderEmbOfFin_mem S₁.val.val S₁.val.property j)
        · have hzy : ofLex z = sumGenEmb₂ G₁ G₂ y := by
            have := (sumGenEquiv G₁ G₂).apply_symm_apply (ofLex z)
            rw [hsum] at this; exact this.symm
          refine (b₁ S₁).val.map_coord_zero a ?_
          rw [hv_eq, hzy, basis_eq_genElem]
          exact sumProj₁_genElem_emb₂ G₁ G₂ y
      rw [h0, zero_mul]
    | inr b =>
      have h0 : rhs = 0 := by
        dsimp only [rhs]
        have hv_eq : v (finSumFinEquiv (τ (Sum.inr b))) =
            basis k (sumGraph G₁ G₂) (ofLex z) := by
          dsimp only [v, Function.comp_apply]
          rw [← hpre_val, hpre]; simp [bGLex, hidx]
        rcases hsum : (sumGenEquiv G₁ G₂).symm (ofLex z) with x | y
        · have hzx : ofLex z = sumGenEmb₁ G₁ G₂ x := by
            have := (sumGenEquiv G₁ G₂).apply_symm_apply (ofLex z)
            rw [hsum] at this; exact this.symm
          refine (b₂ S₂).val.map_coord_zero b ?_
          rw [hv_eq, hzx, basis_eq_genElem]
          exact sumProj₂_genElem_emb₁ G₁ G₂ x
        · have hzy : z = embLex₂ G₁ G₂ (toLex y) := (embLex₂_toLex_of_symm G₁ G₂ hsum).symm
          have hy_not : toLex y ∉ S₂.val.val := fun hyS ↦
            hzT0 (hzy ▸ Finset.mem_union_right _ (Finset.mem_map.mpr ⟨toLex y, hyS, rfl⟩))
          rw [essBasis_apply]
          change Matrix.det (fun i j : Fin (m - p.val) ↦
            b₂Lex.repr (sumProj₂ G₁ G₂ (v (finSumFinEquiv (τ (Sum.inr i)))))
              (S₂.val.val.orderEmbOfFin S₂.val.property j)) = 0
          refine Matrix.det_eq_zero_of_row_eq_zero b fun j ↦ ?_
          rw [hv_eq, hzy]
          change b₂Lex.repr (sumProj₂ G₁ G₂ (basis k (sumGraph G₁ G₂) (sumGenEmb₂ G₁ G₂ y)))
              (S₂.val.val.orderEmbOfFin S₂.val.property j) = 0
          have hp : sumProj₂ G₁ G₂ (basis k (sumGraph G₁ G₂) (sumGenEmb₂ G₁ G₂ y)) =
              basis k G₂ y := by
            rw [basis_eq_genElem, basis_eq_genElem]
            convert sumProj₂_genElem_emb₂ (k := k) G₁ G₂ y
          rw [hp]
          change (b₂Lex.repr (b₂Lex (toLex y))) _ = 0
          rw [b₂Lex.repr_self, Finsupp.single_apply, ite_eq_right]
          intro heq; exact hy_not (heq ▸ Finset.orderEmbOfFin_mem S₂.val.val S₂.val.property j)
      rw [h0, mul_zero]

/-- `sumTensorMap m` is bijective, sending each tensor basis element to `±1` times the matching
essential basis element of `sumGraph G₁ G₂`. -/
private lemma sumTensorMap_bijective (m : ℕ) :
    Function.Bijective (sumTensorMap (k := k) G₁ G₂ m) := by
  classical
  let b₁ (p : ℕ) := essBasis (k := k) G₁ p
  let b₂ (q : ℕ) := essBasis (k := k) G₂ q
  let bG := essBasis (k := k) (sumGraph G₁ G₂) m
  let Idx := Σ p : Fin (m + 1), EssIdx G₁ p.val × EssIdx G₂ (m - p.val)
  let domBasis : Module.Basis Idx k
      (∀ p : Fin (m + 1),
        supportCochain k G₁ Finset.univ p.val ⊗[k] supportCochain k G₂ Finset.univ (m - p.val)) :=
    Module.Basis.ofEquivFun
      { toFun := fun t ⟨p, S₁, S₂⟩ ↦ ((b₁ p.val).tensorProduct (b₂ (m - p.val))).repr (t p) (S₁, S₂)
        invFun := fun g p ↦ ∑ x : EssIdx G₁ p.val × EssIdx G₂ (m - p.val),
          g ⟨p, x⟩ • (b₁ p.val x.1 ⊗ₜ[k] b₂ (m - p.val) x.2)
        map_add' := fun t₁ t₂ ↦ funext fun ⟨p, S₁, S₂⟩ ↦ by
          change ((b₁ p.val).tensorProduct (b₂ (m - p.val))).repr (t₁ p + t₂ p) (S₁, S₂) = _
          rw [map_add]; rfl
        map_smul' := fun r t ↦ funext fun ⟨p, S₁, S₂⟩ ↦ by
          change ((b₁ p.val).tensorProduct (b₂ (m - p.val))).repr (r • t p) (S₁, S₂) = _
          rw [map_smul]; rfl
        left_inv := fun t ↦ funext fun p ↦ by
          have h := ((b₁ p.val).tensorProduct (b₂ (m - p.val))).sum_repr (t p)
          simpa only [Module.Basis.tensorProduct_apply, Fintype.sum_prod_type] using h
        right_inv := fun g ↦ funext fun ⟨p, S₁, S₂⟩ ↦ by
          dsimp only
          rw [map_sum, sum_apply,
            Finset.sum_eq_single_of_mem (S₁, S₂) (Finset.mem_univ _)]
          · rw [map_smul, smul_apply, ← Module.Basis.tensorProduct_apply,
              Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
          · intro x _ hx
            rw [map_smul, smul_apply, ← Module.Basis.tensorProduct_apply,
              Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hx), smul_zero] }
  have hdiag : ∀ i : Idx, ∃ s : k, s ≠ 0 ∧
      sumTensorMap (k := k) G₁ G₂ m (domBasis i) = s • bG (essIdxEquiv G₁ G₂ m i) := by
    rintro ⟨p, S₁, S₂⟩
    have hdom : domBasis ⟨p, S₁, S₂⟩ =
        Pi.single p (b₁ p.val S₁ ⊗ₜ[k] b₂ (m - p.val) S₂) := by
      let _ : DecidableEq Idx := Classical.decEq Idx
      apply domBasis.repr.injective; ext ⟨p', S₁', S₂'⟩
      rw [Module.Basis.repr_self, Finsupp.single_apply]
      dsimp only [domBasis]
      rw [Module.Basis.ofEquivFun_repr_apply]
      by_cases hp : p' = p
      · subst hp
        rw [eq_comm]
        dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Pi.single_eq_same, ← Module.Basis.tensorProduct_apply, Module.Basis.repr_self,
          Finsupp.single_apply]
        by_cases h1 : S₁ = S₁'
        · subst h1
          by_cases h2 : S₂ = S₂'
          · subst h2; simp
          · have hne : (⟨p', (S₁, S₂')⟩ : Idx) ≠ ⟨p', (S₁, S₂)⟩ := fun h ↦ h2 (by cases h; rfl)
            simp [hne, Ne.symm h2]
        · have hne : (⟨p', (S₁', S₂')⟩ : Idx) ≠ ⟨p', (S₁, S₂)⟩ := fun h ↦ h1 (by cases h; rfl)
          simp [hne, Ne.symm h1]
      · dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Pi.single_eq_of_ne hp, map_zero, zero_apply,
          ite_eq_right (fun h ↦ hp (congrArg Sigma.fst h))]
    let T₀ := essIdxEquiv G₁ G₂ m ⟨p, S₁, S₂⟩
    let bGLex := (basis k (sumGraph G₁ G₂)).reindex toLex
    have heval_T : ∀ T : EssIdx (sumGraph G₁ G₂) m,
        bG.repr (sumTensorMap (k := k) G₁ G₂ m (domBasis ⟨p, S₁, S₂⟩)) T =
          (cupPair G₁ G₂ p.val (m - p.val) (b₁ p.val S₁) (b₂ (m - p.val) S₂)).val
            (bGLex ∘ T.val.val.orderEmbOfFin T.val.property ∘
              finCongr (by omega : p.val + (m - p.val) = m)) := by
      intro T
      rw [hdom]
      change (sumTensorMap G₁ G₂ m (Pi.single p (b₁ p.val S₁ ⊗ₜ b₂ (m - p.val) S₂))).val
          (bGLex ∘ T.val.val.orderEmbOfFin T.val.property) = _
      unfold sumTensorMap
      rw [LinearMap.sum_apply, Submodule.coe_sum, sum_apply,
        Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
      · simp [supportDomCongr, TensorProduct.lift.tmul,
          AlternatingMap.domDomCongr_apply, Function.comp_assoc]
      · intro p' _ hp'; simp [hp']
    have hmem₁ : ∀ a : Fin p.val,
        embLex₁ G₁ G₂ (S₁.val.val.orderEmbOfFin S₁.val.property a) ∈
          Set.range (T₀.val.val.orderEmbOfFin T₀.val.property) := fun a ↦ by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr (essIdxEquiv_mem_left G₁ G₂ m p S₁ S₂
        (Finset.orderEmbOfFin_mem S₁.val.val S₁.val.property a))
    have hmem₂ : ∀ b : Fin (m - p.val),
        embLex₂ G₁ G₂ (S₂.val.val.orderEmbOfFin S₂.val.property b) ∈
          Set.range (T₀.val.val.orderEmbOfFin T₀.val.property) := fun b ↦ by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr (essIdxEquiv_mem_right G₁ G₂ m p S₁ S₂
        (Finset.orderEmbOfFin_mem S₂.val.val S₂.val.property b))
    let g₀ : Fin p.val ⊕ Fin (m - p.val) → Fin (p.val + (m - p.val)) :=
      Sum.elim
        (fun a ↦ finCongr (by omega : m = p.val + (m - p.val)) (Classical.choose (hmem₁ a)))
        (fun b ↦ finCongr (by omega : m = p.val + (m - p.val)) (Classical.choose (hmem₂ b)))
    have hg₀_spec_l : ∀ a, T₀.val.val.orderEmbOfFin T₀.val.property
        (finCongr (by omega : p.val + (m - p.val) = m) (g₀ (Sum.inl a))) =
        embLex₁ G₁ G₂ (S₁.val.val.orderEmbOfFin S₁.val.property a) := fun a ↦ by
      dsimp only [g₀, Sum.elim_inl]; simp [Classical.choose_spec (hmem₁ a)]
    have hg₀_spec_r : ∀ b, T₀.val.val.orderEmbOfFin T₀.val.property
        (finCongr (by omega : p.val + (m - p.val) = m) (g₀ (Sum.inr b))) =
        embLex₂ G₁ G₂ (S₂.val.val.orderEmbOfFin S₂.val.property b) := fun b ↦ by
      dsimp only [g₀, Sum.elim_inr]; simp [Classical.choose_spec (hmem₂ b)]
    have hg₀_inj : Function.Injective g₀ := fun x y hxy ↦ by
      have heq := congrArg (fun idx ↦ T₀.val.val.orderEmbOfFin T₀.val.property
        (finCongr (by omega : p.val + (m - p.val) = m) idx)) hxy
      cases x with
      | inl a => cases y with
        | inl a' =>
          rw [hg₀_spec_l, hg₀_spec_l] at heq
          exact congrArg Sum.inl ((S₁.val.val.orderEmbOfFin S₁.val.property).injective
            ((embLex₁ G₁ G₂).injective heq))
        | inr b =>
          rw [hg₀_spec_l, hg₀_spec_r] at heq
          exact absurd ⟨_, heq.symm⟩ (fun h ↦
            Set.disjoint_left.mp (disjoint_embLex G₁ G₂) ⟨_, rfl⟩ h)
      | inr b => cases y with
        | inl a =>
          rw [hg₀_spec_r, hg₀_spec_l] at heq
          exact absurd ⟨_, heq⟩ (fun h ↦
            Set.disjoint_left.mp (disjoint_embLex G₁ G₂) ⟨_, rfl⟩ h)
        | inr b' =>
          rw [hg₀_spec_r, hg₀_spec_r] at heq
          exact congrArg Sum.inr ((S₂.val.val.orderEmbOfFin S₂.val.property).injective
            ((embLex₂ G₁ G₂).injective heq))
    let τ₀ : Equiv.Perm (Fin p.val ⊕ Fin (m - p.val)) :=
      (finSumFinEquiv.trans
        (Equiv.ofBijective g₀
          ((Fintype.bijective_iff_injective_and_card g₀).mpr
            ⟨hg₀_inj, by simp [Fintype.card_sum]⟩)).symm).symm
    have hτ₀_val : ∀ x, finSumFinEquiv (τ₀ x) = g₀ x := fun x ↦ by
      simp [τ₀]
    let s : k := ((Equiv.Perm.sign τ₀ : ℤ) : k)
    have hs_ne : s ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ₀) with h | h <;> simp [s, h]
    refine ⟨s, hs_ne, ?_⟩
    apply bG.repr.injective; ext T
    rw [heval_T T, map_smul, smul_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hT : T = T₀
    · subst hT
      rw [ite_eq_left rfl, smul_eq_mul, mul_one]
      exact sumTensorMap_essBasis_diag G₁ G₂ m p S₁ S₂ g₀ τ₀ hτ₀_val hg₀_spec_l hg₀_spec_r
    · rw [ite_eq_right hT, smul_zero]
      exact sumTensorMap_essBasis_offDiag G₁ G₂ m p S₁ S₂ T hT
  choose s hs hΨ using hdiag
  let eIdx := essIdxEquiv G₁ G₂ m
  let invMap : supportCochain k (sumGraph G₁ G₂) Finset.univ m →ₗ[k]
      (∀ p : Fin (m + 1),
        supportCochain k G₁ Finset.univ p.val ⊗[k] supportCochain k G₂ Finset.univ (m - p.val)) :=
    bG.constr k fun T ↦ (s (eIdx.symm T))⁻¹ • domBasis (eIdx.symm T)
  refine Function.bijective_iff_has_inverse.mpr ⟨invMap, ?_, ?_⟩
  · intro x
    have : invMap.comp (sumTensorMap G₁ G₂ m) = LinearMap.id :=
      domBasis.ext fun i ↦ by
        simp [invMap, hΨ i, eIdx, hs i]
    exact LinearMap.congr_fun this x
  · intro y
    have : (sumTensorMap G₁ G₂ m).comp invMap = LinearMap.id :=
      bG.ext fun T ↦ by
        simp [invMap, hΨ (eIdx.symm T), eIdx, hs (eIdx.symm T)]
    exact LinearMap.congr_fun this y

private lemma essentialBetti_sum (n : ℕ) :
    essentialBetti k (sumGraph G₁ G₂) n =
      ∑ p : Fin (n + 1),
        essentialBetti k G₁ p.val * essentialBetti k G₂ (n - p.val) := by
  classical
  let K₁ := supportCochainComplex k G₁ Finset.univ
  let K₂ := supportCochainComplex k G₂ Finset.univ
  let K := supportCochainComplex k (sumGraph G₁ G₂) Finset.univ
  have _ : ∀ p, Module.Finite k (K₁.X p) :=
    fun p ↦ Module.Finite.of_basis (essBasis (k := k) G₁ p)
  have _ : ∀ q, Module.Finite k (K₂.X q) :=
    fun q ↦ Module.Finite.of_basis (essBasis (k := k) G₂ q)
  let d₁ (p : ℕ) : K₁.X p →ₗ[k] K₁.X (p + 1) := (K₁.d p (p + 1)).hom
  let d₂ (q : ℕ) : K₂.X q →ₗ[k] K₂.X (q + 1) := (K₂.d q (q + 1)).hom
  let dG (m : ℕ) : K.X m →ₗ[k] K.X (m + 1) := (K.d m (m + 1)).hom
  have hd₁ : ∀ p, (d₁ (p + 1)).comp (d₁ p) = 0 := fun p ↦
    congrArg ModuleCat.Hom.hom (K₁.d_comp_d p (p + 1) (p + 2))
  have hd₂ : ∀ q, (d₂ (q + 1)).comp (d₂ q) = 0 := fun q ↦
    congrArg ModuleCat.Hom.hom (K₂.d_comp_d q (q + 1) (q + 2))
  have hd₁_eq : d₁ = supportDifferential k G₁ Finset.univ := funext fun p ↦ by
    dsimp only [d₁, K₁]; rw [supportCochainComplex_d]; rfl
  have hd₂_eq : d₂ = supportDifferential k G₂ Finset.univ := funext fun q ↦ by
    dsimp only [d₂, K₂]; rw [supportCochainComplex_d]; rfl
  have hdG_eq : ∀ m, dG m = supportDifferential k (sumGraph G₁ G₂) Finset.univ m := fun m ↦ by
    dsimp only [dG, K]; rw [supportCochainComplex_d]; rfl
  let eChain (m : ℕ) : (∀ p : Fin (m + 1), K₁.X p.val ⊗[k] K₂.X (m - p.val)) ≃ₗ[k] K.X m :=
    LinearEquiv.ofBijective (sumTensorMap (k := k) G₁ G₂ m) (sumTensorMap_bijective G₁ G₂ m)
  have h1 : essentialBetti k (sumGraph G₁ G₂) n =
      Module.finrank k (LinearMap.ker (tensorDiff d₁ d₂ n) ⧸
        (coboundaries (tensorDiff d₁ d₂) n).comap (LinearMap.ker (tensorDiff d₁ d₂ n)).subtype) :=
    (homologyEquivQuotient K n).finrank_eq.trans
      (homologyQuotEquivOfChainEquiv (tensorDiff d₁ d₂) dG eChain
        (fun m t ↦ by
          rw [hdG_eq m, hd₁_eq, hd₂_eq]
          exact sumTensorMap_comm_d G₁ G₂ m t) n).symm.finrank_eq
  have hE₁ : ∀ p, Module.finrank k (LinearMap.ker (d₁ p) ⧸
      ((match p with | 0 => ⊥ | q + 1 => LinearMap.range (d₁ q)) : Submodule k (K₁.X p)).comap
        (LinearMap.ker (d₁ p)).subtype) = essentialBetti k G₁ p :=
    fun p ↦ (homologyEquivQuotient K₁ p).symm.finrank_eq
  have hE₂ : ∀ q, Module.finrank k (LinearMap.ker (d₂ q) ⧸
      ((match q with | 0 => ⊥ | r + 1 => LinearMap.range (d₂ r)) : Submodule k (K₂.X q)).comap
        (LinearMap.ker (d₂ q)).subtype) = essentialBetti k G₂ q :=
    fun q ↦ (homologyEquivQuotient K₂ q).symm.finrank_eq
  have hK := kunneth_finrank (fun p ↦ K₁.X p) (fun q ↦ K₂.X q) d₁ hd₁ d₂ hd₂ n
  rw [h1]
  refine hK.trans (Finset.sum_congr rfl fun p _ ↦ ?_)
  dsimp only
  rw [hE₁ p.val, hE₂ (n - p.val)]

end SumGraphProof

section Invariants

variable (k : Type u) [Field k] {V : Type u} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V)

/-- Multiplicativity of essential Poincaré polynomials under disjoint union (`2611.17014v2`,
Eq. (2)): `β(G₁ + G₂, x) = β(G₁, x) * β(G₂, x)`. -/
theorem essentialPoincarePoly_sum {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂]
    [LinearOrder V₁] [LinearOrder V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    essentialPoincarePoly k (sumGraph G₁ G₂) =
      essentialPoincarePoly k G₁ * essentialPoincarePoly k G₂ := by
  ext n
  rw [coeff_essentialPoincarePoly, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (essentialPoincarePoly k G₁).coeff a * (essentialPoincarePoly k G₂).coeff b) n,
    essentialBetti_sum G₁ G₂ n,
    Fin.sum_univ_eq_sum_range
      (fun p ↦ essentialBetti k G₁ p * essentialBetti k G₂ (n - p)) (n + 1)]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [coeff_essentialPoincarePoly, coeff_essentialPoincarePoly]

end Invariants

/-- Monotonicity under induced subgraphs (`2611.17014v2`, Rem. 2.7):
`b_p(G[S]) ≤ b_p(G)` for every vertex subset `S`. -/
theorem bettiNumber_mono_of_induce (k : Type u) [Field k] {V : Type u} [Finite V] [LinearOrder V]
    (G : SimpleGraph V) (S : Finset V) (p : ℕ) :
    bettiNumber k (G.induce (S : Set V)) p ≤ bettiNumber k G p := by
  let _ := Fintype.ofFinite V
  rw [bettiNumber_eq_sum_essential k (G.induce (S : Set V)) p,
    bettiNumber_eq_sum_essential k G p]
  let emb : (S : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hsum : ∑ T : Finset (S : Set V),
        essentialBetti k ((G.induce (S : Set V)).induce (T : Set (S : Set V))) p =
      ∑ T ∈ Finset.univ.image (fun T : Finset (S : Set V) ↦ T.map emb),
        essentialBetti k (G.induce (T : Set V)) p := by
    rw [Finset.sum_image (fun T₁ _ T₂ _ h ↦ Finset.map_injective emb h)]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    refine essentialBetti_congr ((G.induce (S : Set V)).induce (T : Set (S : Set V)))
      (G.induce ((T.map emb) : Set V))
      { toFun := fun ⟨⟨v, hvS⟩, hvT⟩ ↦
          ⟨v, by
            rw [Finset.mem_coe, Finset.mem_map]
            exact ⟨(⟨v, hvS⟩ : (S : Set V)), hvT, rfl⟩⟩
        invFun := fun ⟨v, hv⟩ ↦
          let hm : ∃ a ∈ T, a.val = v := Finset.mem_map.mp (Finset.mem_coe.mp hv)
          ⟨hm.choose, hm.choose_spec.1⟩
        left_inv := fun ⟨⟨v, hvS⟩, hvT⟩ ↦ by
          apply Subtype.ext; apply Subtype.ext
          exact (Finset.mem_map.mp (Finset.mem_coe.mp
            (show v ∈ ((T.map emb) : Set V) from
              Finset.mem_coe.mpr
                (Finset.mem_map.mpr ⟨(⟨v, hvS⟩ : (S : Set V)), hvT, rfl⟩)))).choose_spec.2
        right_inv := fun ⟨v, hv⟩ ↦ by
          apply Subtype.ext
          exact (Finset.mem_map.mp (Finset.mem_coe.mp hv)).choose_spec.2
        map_rel_iff' := by intro _ _; rfl } p
  rw [hsum]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

section Invariants

variable (k : Type u) [Field k] {V : Type u} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V)

/-- Vanishing Euler characteristic of a nonempty Dani–Mainkar nilmanifold (`2611.17014v2`,
Rem. 2.4): `b(G, -1) = 0`. -/
theorem poincarePoly_eval_neg_one [DecidableRel G.Adj] [Nonempty V] :
    ((poincarePoly k G).map (Nat.castRingHom ℤ)).eval (-1) = 0 := by
  let I₀ := V ⊕ₗ OrderedEdge G
  let _ : DecidableEq I₀ := LinearOrder.toDecidableEq
  let d := Fintype.card V + Fintype.card (OrderedEdge G)
  have hd_eq : Fintype.card I₀ = d :=
    (Fintype.card_congr toLex.symm).trans Fintype.card_sum
  let b : Module.Basis I₀ k (DaniMainkar k G) := (basis k G).reindex toLex
  let c : I₀ → I₀ → I₀ → k := fun i j l ↦ b.repr ⁅b i, b j⁆ l
  let r (p : ℕ) : ℤ := (LieCohomology.Compute.ceDiffMatrix c p).rank
  have hfinC : ∀ p, Module.Finite k
      (LieModule.Cohomology.cochain k (DaniMainkar k G)
        (TrivialLieModule k (DaniMainkar k G) k) p) :=
    fun p ↦ Module.Finite.of_basis (LieCohomology.Compute.cochainBasis b p)
  have hcardC : ∀ p, Module.finrank k
      (LieModule.Cohomology.cochain k (DaniMainkar k G)
        (TrivialLieModule k (DaniMainkar k G) k) p) = Nat.choose d p := fun p ↦ by
    rw [Module.finrank_eq_card_basis (LieCohomology.Compute.cochainBasis b p), ← hd_eq]
    have heq : Fintype.card (LieCohomology.Compute.CochainIdx I₀ p) =
        Fintype.card ↥(Finset.univ.powersetCard p : Finset (Finset I₀)) :=
      Fintype.card_congr
        { toFun := fun s ↦ ⟨s.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.property⟩⟩
          invFun := fun s ↦ ⟨s.val, (Finset.mem_powersetCard.mp s.property).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]
  have hrank_eq : ∀ p, (LieCohomology.Compute.ceDiffMatrix c p).rank =
      Module.finrank k (LinearMap.range
        (LieModule.Cohomology.ceDifferential k (DaniMainkar k G)
          (TrivialLieModule k (DaniMainkar k G) k) p)) := fun p ↦ by
    rw [← LieCohomology.Compute.ceDiffMatrix_toLin_eq b c (fun _ _ _ ↦ rfl) p]
    exact Matrix.rank_eq_finrank_range_toLin _ _ _
  have hrel : ∀ p : ℕ, (bettiNumber k G p : ℤ) =
      (Nat.choose d p : ℤ) - r p - (match p with | 0 => 0 | q + 1 => r q) := fun p ↦ by
    have _ := hfinC p
    have h := LieCohomology.Compute.finrank_cohomology_eq b c (fun _ _ _ ↦ rfl) p
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (LieModule.Cohomology.ceDifferential k (DaniMainkar k G)
        (TrivialLieModule k (DaniMainkar k G) k) p)
    have hle : (LieCohomology.Compute.ceDiffMatrix c p).rank +
        (match p with | 0 => 0 | q + 1 => (LieCohomology.Compute.ceDiffMatrix c q).rank) ≤
        Nat.choose d p := by
      have hp := hrank_eq p; have hc := hcardC p
      cases p with
      | zero => dsimp only; omega
      | succ q =>
        have hq := hrank_eq q
        have hsub : LinearMap.range
            (LieModule.Cohomology.ceDifferential k (DaniMainkar k G)
              (TrivialLieModule k (DaniMainkar k G) k) q) ≤
            LinearMap.ker (LieModule.Cohomology.ceDifferential k (DaniMainkar k G)
              (TrivialLieModule k (DaniMainkar k G) k) (q + 1)) := by
          rintro _ ⟨x, rfl⟩
          exact LinearMap.congr_fun
            (LieModule.Cohomology.ceDifferential_comp_ceDifferential k (DaniMainkar k G)
              (TrivialLieModule k (DaniMainkar k G) k) q) x
        have hkle := Submodule.finrank_mono hsub
        dsimp only
        omega
    change (Module.finrank k _ : ℤ) = _
    rw [h, hd_eq]
    cases p with
    | zero => simp [r, Nat.choose_zero_right] at hle ⊢; omega
    | succ q => simp [r] at hle ⊢; omega
  have hrd : r d = 0 := by
    have _ := hfinC (d + 1)
    have hdp := hrank_eq d
    have hle := Submodule.finrank_le (LinearMap.range
      (LieModule.Cohomology.ceDifferential k (DaniMainkar k G)
        (TrivialLieModule k (DaniMainkar k G) k) d))
    have hc : Nat.choose d (d + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self d)
    have hcard := hcardC (d + 1)
    change ((LieCohomology.Compute.ceDiffMatrix c d).rank : ℤ) = 0
    have : (LieCohomology.Compute.ceDiffMatrix c d).rank = 0 := by omega
    exact_mod_cast this
  have heval : ((poincarePoly k G).map (Nat.castRingHom ℤ)).eval (-1) =
      ∑ p ∈ Finset.range (d + 1), (bettiNumber k G p : ℤ) * (-1 : ℤ) ^ p := by
    rw [poincarePoly, Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ by
      simp [Polynomial.coe_evalRingHom, Polynomial.map_monomial, Polynomial.eval_monomial]
  rw [heval]
  simp_rw [hrel]
  have htel : ∑ p ∈ Finset.range (d + 1),
      ((Nat.choose d p : ℤ) - r p - (match p with | 0 => 0 | q + 1 => r q)) * (-1 : ℤ) ^ p =
      ∑ p ∈ Finset.range (d + 1), (Nat.choose d p : ℤ) * (-1 : ℤ) ^ p := by
    have hsplit : ∑ p ∈ Finset.range (d + 1),
        (r p + (match p with | 0 => 0 | q + 1 => r q)) * (-1 : ℤ) ^ p = 0 := by
      have h1 : ∑ p ∈ Finset.range (d + 1), r p * (-1 : ℤ) ^ p =
          ∑ p ∈ Finset.range d, r p * (-1 : ℤ) ^ p := by
        rw [Finset.sum_range_succ, hrd, zero_mul, add_zero]
      have h2 : ∑ p ∈ Finset.range (d + 1),
          (match p with | 0 => (0 : ℤ) | q + 1 => r q) * (-1 : ℤ) ^ p =
          -∑ p ∈ Finset.range d, r p * (-1 : ℤ) ^ p := by
        rw [Finset.sum_range_succ', zero_mul, add_zero, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ by rw [pow_succ]; ring
      calc ∑ p ∈ Finset.range (d + 1),
              (r p + (match p with | 0 => (0 : ℤ) | q + 1 => r q)) * (-1 : ℤ) ^ p
          = (∑ p ∈ Finset.range (d + 1), r p * (-1 : ℤ) ^ p) +
              (∑ p ∈ Finset.range (d + 1),
                (match p with | 0 => (0 : ℤ) | q + 1 => r q) * (-1 : ℤ) ^ p) := by
            simp_rw [add_mul, Finset.sum_add_distrib]
        _ = 0 := by rw [h1, h2, add_neg_cancel]
    have : ∀ p, ((Nat.choose d p : ℤ) - r p - (match p with | 0 => 0 | q + 1 => r q)) *
        (-1 : ℤ) ^ p =
        (Nat.choose d p : ℤ) * (-1 : ℤ) ^ p -
          (r p + (match p with | 0 => 0 | q + 1 => r q)) * (-1 : ℤ) ^ p := fun _ ↦ by ring
    simp_rw [this, Finset.sum_sub_distrib, hsplit, sub_zero]
  rw [htel]
  have hbin := add_pow (-1 : ℤ) 1 d
  have hd_pos : d ≠ 0 := by have : 0 < Fintype.card V := Fintype.card_pos; omega
  simp only [neg_add_cancel, zero_pow hd_pos, one_pow, mul_one] at hbin
  rw [Finset.sum_congr rfl fun p _ ↦ mul_comm _ _]
  exact hbin.symm

/-- Alternating sum of essential Betti numbers (`2611.17014v2`, Rem. 2.4):
`β(G, -1) = (-1)^|V|`. -/
theorem essentialPoincarePoly_eval_neg_one [DecidableRel G.Adj] :
    ((essentialPoincarePoly k G).map (Nat.castRingHom ℤ)).eval (-1) =
      (-1 : ℤ) ^ Fintype.card V := by
  have haux : ∀ n : ℕ, ∀ (W : Type u) [Fintype W] [LinearOrder W] (H : SimpleGraph W)
      [DecidableRel H.Adj], Fintype.card W = n →
      ((essentialPoincarePoly k H).map (Nat.castRingHom ℤ)).eval (-1) = (-1 : ℤ) ^ n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro W _ _ H _ hn
      cases n with
      | zero =>
        have hempty : IsEmpty W := Fintype.card_eq_zero_iff.mp hn
        have hedge : Fintype.card (OrderedEdge H) = 0 :=
          Fintype.card_eq_zero_iff.mpr ⟨fun e ↦ hempty.false e.val.1⟩
        have hb0 : essentialBetti k H 0 = 1 := by
          have h1 := bettiNumber_eq_sum_essential k H 0
          have huniv : (Finset.univ : Finset (Finset W)) = {∅} := by
            ext S
            simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            exact Finset.eq_empty_of_isEmpty S
          rw [huniv, Finset.sum_singleton] at h1
          have hcong := essentialBetti_congr (k := k) H (H.induce ((∅ : Finset W) : Set W))
            { toFun := fun v ↦ hempty.elim v
              invFun := fun v ↦ hempty.elim v.val
              left_inv := fun v ↦ hempty.elim v
              right_inv := fun v ↦ hempty.elim v.val
              map_rel_iff' := fun {a _} ↦ hempty.elim a } 0
          have h1' : bettiNumber k H 0 = essentialBetti k H 0 := by
            refine h1.trans ?_
            dsimp only [essentialBetti, essentialCohomology]
            exact hcong.symm
          rw [← h1']
          let _ : DecidableEq (W ⊕ₗ OrderedEdge H) := LinearOrder.toDecidableEq
          let b := (basis k H).reindex toLex
          have hr := LieCohomology.Compute.finrank_cohomology_eq b
            (fun i j l ↦ b.repr ⁅b i, b j⁆ l) (fun _ _ _ ↦ rfl) 0
          have hcard0 : Fintype.card (W ⊕ₗ OrderedEdge H) = 0 := by
            rw [Fintype.card_congr toLex.symm, Fintype.card_sum, hn, hedge]
          have _ : Module.Finite k (LieModule.Cohomology.cochain k (DaniMainkar k H)
              (TrivialLieModule k (DaniMainkar k H) k) 1) :=
            Module.Finite.of_basis (LieCohomology.Compute.cochainBasis b 1)
          have hr0 : (LieCohomology.Compute.ceDiffMatrix
              (fun i j l ↦ b.repr ⁅b i, b j⁆ l) 0).rank = 0 := by
            have hmeq : (LieCohomology.Compute.ceDiffMatrix
                (fun i j l ↦ b.repr ⁅b i, b j⁆ l) 0).rank =
                Module.finrank k (LinearMap.range
                  (LieModule.Cohomology.ceDifferential k (DaniMainkar k H)
                    (TrivialLieModule k (DaniMainkar k H) k) 0)) := by
              rw [← LieCohomology.Compute.ceDiffMatrix_toLin_eq b _ (fun _ _ _ ↦ rfl) 0]
              exact Matrix.rank_eq_finrank_range_toLin _ _ _
            have hle := Submodule.finrank_le (LinearMap.range
              (LieModule.Cohomology.ceDifferential k (DaniMainkar k H)
                (TrivialLieModule k (DaniMainkar k H) k) 0))
            have hc1 : Module.finrank k (LieModule.Cohomology.cochain k (DaniMainkar k H)
                (TrivialLieModule k (DaniMainkar k H) k) 1) = 0 := by
              rw [Module.finrank_eq_card_basis (LieCohomology.Compute.cochainBasis b 1)]
              have heq1 : Fintype.card (LieCohomology.Compute.CochainIdx
                    (W ⊕ₗ OrderedEdge H) 1) =
                  Fintype.card ↥(Finset.univ.powersetCard 1 :
                    Finset (Finset (W ⊕ₗ OrderedEdge H))) :=
                Fintype.card_congr
                  { toFun := fun s ↦
                      ⟨s.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.property⟩⟩
                    invFun := fun s ↦ ⟨s.val, (Finset.mem_powersetCard.mp s.property).2⟩
                    left_inv := fun _ ↦ rfl
                    right_inv := fun _ ↦ rfl }
              rw [heq1, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, hcard0]
              decide
            rw [hc1] at hle; omega
          change Module.finrank k _ = 1
          rw [hr, hcard0, hr0]; simp
        simp [essentialPoincarePoly, hb0]
      | succ m =>
        have _ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
        have hsum0 : ∑ S : Finset W,
            ((essentialPoincarePoly k (H.induce (S : Set W))).map (Nat.castRingHom ℤ)).eval (-1) =
            0 := by
          have := poincarePoly_eval_neg_one k H
          rw [poincarePoly_eq_sum_essential k H, Polynomial.map_sum,
            ← Polynomial.coe_evalRingHom, map_sum] at this
          simpa [Polynomial.coe_evalRingHom] using this
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun S : Finset W ↦
            ((essentialPoincarePoly k (H.induce (S : Set W))).map (Nat.castRingHom ℤ)).eval (-1))
          (Finset.mem_univ (Finset.univ : Finset W))
        rw [hsum0] at hsplit
        have herase : ∑ S ∈ Finset.univ.erase (Finset.univ : Finset W),
            ((essentialPoincarePoly k (H.induce (S : Set W))).map (Nat.castRingHom ℤ)).eval (-1) =
            ∑ S ∈ Finset.univ.erase (Finset.univ : Finset W), (-1 : ℤ) ^ S.card := by
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          have hlt : S.card < m + 1 := by
            have := Finset.card_lt_card
              (Finset.ssubset_univ_iff.mpr (Finset.mem_erase.mp hS).1)
            rwa [Finset.card_univ, hn] at this
          exact ih S.card hlt (S : Set W) (H.induce (S : Set W)) (Fintype.card_coe S)
        have hbin : ∑ S : Finset W, (-1 : ℤ) ^ S.card = 0 := by
          have h := add_pow (-1 : ℤ) 1 (m + 1)
          simp only [neg_add_cancel, zero_pow (Nat.succ_ne_zero m), one_pow, mul_one] at h
          have hfib : ∑ S : Finset W, (-1 : ℤ) ^ S.card =
              ∑ j ∈ Finset.range (Fintype.card W + 1),
                ∑ _ ∈ Finset.univ.filter (fun S : Finset W ↦ S.card = j), (-1 : ℤ) ^ j :=
            (Finset.sum_fiberwise_of_maps_to' (s := (Finset.univ : Finset (Finset W)))
              (t := Finset.range (Fintype.card W + 1)) (g := Finset.card)
              (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ S)))
              (fun j ↦ (-1 : ℤ) ^ j)).symm
          rw [hfib, hn]
          have hstep : ∑ j ∈ Finset.range (m + 1 + 1),
                ∑ _ ∈ Finset.univ.filter (fun S : Finset W ↦ S.card = j), (-1 : ℤ) ^ j =
              ∑ j ∈ Finset.range (m + 1 + 1), (-1 : ℤ) ^ j * (Nat.choose (m + 1) j : ℤ) :=
            Finset.sum_congr rfl fun j _ ↦ by
              have : (Finset.univ.filter fun S : Finset W ↦ S.card = j) =
                  Finset.univ.powersetCard j := by ext S; simp [Finset.mem_powersetCard]
              rw [this, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, hn,
                nsmul_eq_mul, mul_comm]
          rw [hstep, ← h]
        have hbin_split := Finset.add_sum_erase Finset.univ
          (fun S : Finset W ↦ (-1 : ℤ) ^ S.card)
          (Finset.mem_univ (Finset.univ : Finset W))
        rw [hbin, Finset.card_univ, hn] at hbin_split
        have huniv_eq :
            ((essentialPoincarePoly k (H.induce ((Finset.univ : Finset W) : Set W))).map
              (Nat.castRingHom ℤ)).eval (-1) =
            ((essentialPoincarePoly k H).map (Nat.castRingHom ℤ)).eval (-1) := by
          have hcardU : Fintype.card ((Finset.univ : Finset W) : Set W) = Fintype.card W :=
            Fintype.card_congr
              { toFun := Subtype.val
                invFun := fun v ↦ ⟨v, Finset.mem_univ v⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
          have heqE : Fintype.card (OrderedEdge (H.induce ((Finset.univ : Finset W) : Set W))) =
              Fintype.card (OrderedEdge H) :=
            Fintype.card_congr
              { toFun := fun e ↦ ⟨(e.val.1.val, e.val.2.val), e.property⟩
                invFun := fun e ↦
                  ⟨(⟨e.val.1, Finset.mem_univ _⟩, ⟨e.val.2, Finset.mem_univ _⟩), e.property⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
          have hpoly : essentialPoincarePoly k (H.induce ((Finset.univ : Finset W) : Set W)) =
              essentialPoincarePoly k H := by
            simp only [essentialPoincarePoly, hcardU, heqE]
            refine Finset.sum_congr rfl fun p _ ↦ congrArg (Polynomial.monomial p) ?_
            exact essentialBetti_congr (H.induce ((Finset.univ : Finset W) : Set W)) H
              { toFun := Subtype.val
                invFun := fun v ↦ ⟨v, Finset.mem_univ v⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl
                map_rel_iff' := Iff.rfl } p
          rw [hpoly]
        rw [herase, huniv_eq] at hsplit
        linarith
  exact haux (Fintype.card V) V G rfl

end Invariants

end DaniMainkar
