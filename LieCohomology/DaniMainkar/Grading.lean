/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Basic
public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

/-!
# Weight grading on Dani–Mainkar cochains

Assigning weight `1` to vertex duals and weight `2` to edge duals decomposes the scalar
Chevalley–Eilenberg complex of `DaniMainkar R G` into finite-dimensional weight subcomplexes
preserved by `ceDifferential`.

## Main definitions

* `DaniMainkar.genWeight`: weight `1` on vertices, weight `2` on edges.
* `DaniMainkar.subsetWeight`: total weight `|S ∩ V| + 2 |S ∩ E|` of a basis subset.
* `DaniMainkar.weightCochain`: weight-`w` submodule of `p`-cochains.
* `DaniMainkar.basisFilterProj`: transposition-invariant basis-tuple projection on cochains.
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

/-- The basis generator of `DaniMainkar R G` indexed by `x : V ⊕ OrderedEdge G`. -/
def genElem [DecidableEq V] : V ⊕ OrderedEdge G → DaniMainkar R G
  | Sum.inl a => vertGen R G a
  | Sum.inr e => edgeGen R G e

@[simp]
lemma genElem_inl [DecidableEq V] (a : V) : genElem R G (Sum.inl a) = vertGen R G a := rfl

@[simp]
lemma genElem_inr [DecidableEq V] (e : OrderedEdge G) :
    genElem R G (Sum.inr e) = edgeGen R G e := rfl

lemma basis_eq_genElem [Fintype V] (x : V ⊕ OrderedEdge G) :
    basis R G x = genElem R G x := by
  cases x with
  | inl a => exact basis_inl R G a
  | inr e => exact basis_inr R G e

/-- The weight-`w` submodule of degree-`p` scalar cochains on `DaniMainkar R G`:
cochains that vanish on any `p`-tuple of basis elements whose weights do not sum to `w`. -/
def weightCochain [DecidableEq V] (p w : ℕ) :
    Submodule R (LieModule.Cohomology.cochain R (DaniMainkar R G)
      (TrivialLieModule R (DaniMainkar R G) R) p) where
  carrier := {α | ∀ f : Fin p → V ⊕ OrderedEdge G,
    (∑ i : Fin p, genWeight G (f i)) ≠ w →
    α (genElem R G ∘ f) = 0}
  add_mem' {α β} hα hβ f hf := by
    change α (genElem R G ∘ f) + β (genElem R G ∘ f) = 0
    rw [hα f hf, hβ f hf, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' r α hα f hf := by
    change r • α (genElem R G ∘ f) = 0
    rw [hα f hf, smul_zero]

/-- Splitting a sum over `Fin (m + 2)` at a pair `i < j` into the two removed entries plus
the sum over `removeTwo i j hij`. -/
lemma sum_eq_add_sum_removeTwo {α : Type*} {β : Type*} [AddCommMonoid β] {m : ℕ}
    (i j : Fin (m + 2)) (hij : i < j) (f : Fin (m + 2) → α) (φ : α → β) :
    ∑ k : Fin (m + 2), φ (f k) =
      φ (f i) + φ (f j) + ∑ k : Fin m, φ (LieModule.Cohomology.removeTwo i j hij f k) := by
  let i₀ : Fin (m + 1) := ⟨i.val, Nat.lt_of_lt_of_le hij (Nat.lt_succ_iff.mp j.isLt)⟩
  rw [Fin.sum_univ_succAbove (fun k ↦ φ (f k)) j]
  have hrm : ∑ k : Fin (m + 1), φ (f (j.succAbove k)) =
      φ (f (j.succAbove i₀)) + ∑ k : Fin m, φ (f (j.succAbove (i₀.succAbove k))) :=
    Fin.sum_univ_succAbove (fun k ↦ φ (f (j.succAbove k))) i₀
  rw [hrm]
  have hi₀ : j.succAbove i₀ = i := by
    ext
    rw [Fin.succAbove_of_castSucc_lt j i₀ (by
      change i.val < j.val; exact Fin.lt_def.mp hij)]
    rfl
  rw [hi₀]
  have htail : ∑ k : Fin m, φ (f (j.succAbove (i₀.succAbove k))) =
      ∑ k : Fin m, φ (LieModule.Cohomology.removeTwo i j hij f k) := rfl
  rw [htail, ← add_assoc, add_comm (φ (f j)) (φ (f i))]

open scoped Classical in
/-- The Chevalley–Eilenberg differential preserves weight `w`. -/
theorem ceDifferential_mem_weightCochain [DecidableEq V] (p w : ℕ)
    {α : LieModule.Cohomology.cochain R (DaniMainkar R G)
      (TrivialLieModule R (DaniMainkar R G) R) p}
    (hα : α ∈ weightCochain R G p w) :
    LieModule.Cohomology.ceDifferential R (DaniMainkar R G)
      (TrivialLieModule R (DaniMainkar R G) R) p α ∈
      weightCochain R G (p + 1) w := by
  intro f hf
  cases p with
  | zero =>
    rw [LieModule.Cohomology.ceDifferential_zero_apply]
    exact trivial_lie_zero (DaniMainkar R G) (TrivialLieModule R (DaniMainkar R G) R) _ _
  | succ m =>
    rw [LieModule.Cohomology.ceDifferential_succ_apply_of_isTrivial]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have hsum : ∑ i : Fin (m + 2), genWeight G (f i) =
        genWeight G (f q.val.1) + genWeight G (f q.val.2) +
          ∑ i : Fin m, genWeight G
            (LieModule.Cohomology.removeTwo q.val.1 q.val.2 q.property f i) :=
      sum_eq_add_sum_removeTwo q.val.1 q.val.2 q.property f (genWeight G)
    have hrm_comp :
        LieModule.Cohomology.removeTwo q.val.1 q.val.2 q.property (genElem R G ∘ f) =
          genElem R G ∘ LieModule.Cohomology.removeTwo q.val.1 q.val.2 q.property f := rfl
    rw [hrm_comp]
    cases h1 : f q.val.1 with
    | inr e =>
      simp only [Function.comp_apply, h1, genElem_inr, bracket_edgeGen_left]
      rw [α.map_coord_zero 0 (by simp), smul_zero]
    | inl a =>
      cases h2 : f q.val.2 with
      | inr e =>
        simp only [Function.comp_apply, h2, genElem_inr, bracket_edgeGen_right]
        rw [α.map_coord_zero 0 (by simp), smul_zero]
      | inl b =>
        simp only [Function.comp_apply, h1, h2, genElem_inl]
        have hbr : ⁅vertGen R G a, vertGen R G b⁆ =
            if h : a < b ∧ G.Adj a b then edgeGen R G ⟨(a, b), h⟩
            else if h' : b < a ∧ G.Adj b a then -edgeGen R G ⟨(b, a), h'⟩
            else 0 := bracket_vertGen R G a b
        rw [hbr]
        by_cases hlt : a < b ∧ G.Adj a b
        · rw [dite_eq_left hlt]
          let g : Fin (m + 1) → V ⊕ OrderedEdge G :=
            Matrix.vecCons (Sum.inr ⟨(a, b), hlt⟩)
              (LieModule.Cohomology.removeTwo q.val.1 q.val.2 q.property f)
          have harg : Matrix.vecCons (edgeGen R G ⟨(a, b), hlt⟩)
              (genElem R G ∘ LieModule.Cohomology.removeTwo q.val.1 q.val.2 q.property f) =
              genElem R G ∘ g := by
            funext i; cases i using Fin.cases <;> rfl
          have hgw : ∑ i : Fin (m + 1), genWeight G (g i) ≠ w := by
            intro heq
            apply hf
            rw [hsum, h1, h2]
            simpa [g, Fin.sum_univ_succ, genWeight] using heq
          rw [harg, hα g hgw, smul_zero]
        · rw [dite_eq_right hlt]
          by_cases hgt : b < a ∧ G.Adj b a
          · rw [dite_eq_left hgt]
            let g : Fin (m + 1) → V ⊕ OrderedEdge G :=
              Matrix.vecCons (Sum.inr ⟨(b, a), hgt⟩)
                (LieModule.Cohomology.removeTwo q.val.1 q.val.2 q.property f)
            have harg : Matrix.vecCons (edgeGen R G ⟨(b, a), hgt⟩)
                (genElem R G ∘ LieModule.Cohomology.removeTwo q.val.1 q.val.2 q.property f) =
                genElem R G ∘ g := by
              funext i; cases i using Fin.cases <;> rfl
            have hgw : ∑ i : Fin (m + 1), genWeight G (g i) ≠ w := by
              intro heq
              apply hf
              rw [hsum, h1, h2]
              simpa [g, Fin.sum_univ_succ, genWeight] using heq
            rw [show -edgeGen R G ⟨(b, a), hgt⟩ = (-1 : R) • edgeGen R G ⟨(b, a), hgt⟩ by simp,
              α.map_vecCons_smul, harg, hα g hgw, smul_zero, smul_zero]
          · rw [dite_eq_right hgt, α.map_coord_zero 0 (by simp), smul_zero]

/-- Transposition-invariant linear projection on scalar `p`-cochains that retains only basis
tuples satisfying `P`. Works over any commutative ring `R` (no division by `2`). -/
noncomputable def basisFilterProj [Fintype V] [DecidableRel G.Adj] {p : ℕ}
    (P : (Fin p → V ⊕ OrderedEdge G) → Prop) [DecidablePred P]
    (hP : ∀ f (a b : Fin p), P (f ∘ Equiv.swap a b) ↔ P f) :
    LieModule.Cohomology.cochain R (DaniMainkar R G)
      (TrivialLieModule R (DaniMainkar R G) R) p →ₗ[R]
    LieModule.Cohomology.cochain R (DaniMainkar R G)
      (TrivialLieModule R (DaniMainkar R G) R) p where
  toFun α :=
    { toFun := fun v ↦
        ∑ f : Fin p → V ⊕ OrderedEdge G,
          if P f then (∏ i : Fin p, (basis R G).repr (v i) (f i)) • α (genElem R G ∘ f) else 0
      map_update_add' := @fun inst v k x y ↦ by
        have hinst : inst = instDecidableEqFin p := Subsingleton.elim _ _
        subst hinst
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        by_cases hf : P f
        · rw [ite_eq_left hf, ite_eq_left hf, ite_eq_left hf, ← add_smul]
          congr 1
          rw [Fintype.prod_eq_mul_prod_compl k, Fintype.prod_eq_mul_prod_compl k,
            Fintype.prod_eq_mul_prod_compl k]
          have htail : ∀ z : DaniMainkar R G,
              ∏ i ∈ {k}ᶜ, (basis R G).repr (Function.update v k z i) (f i) =
                ∏ i ∈ {k}ᶜ, (basis R G).repr (v i) (f i) := fun z ↦
            Finset.prod_congr rfl fun i hi ↦ by
              have hne : i ≠ k := by simpa using hi
              simp [hne]
          simp only [Function.update_self, htail, map_add, add_apply, add_mul]
        · rw [ite_eq_right hf, ite_eq_right hf, ite_eq_right hf, add_zero]
      map_update_smul' := @fun inst v k r x ↦ by
        have hinst : inst = instDecidableEqFin p := Subsingleton.elim _ _
        subst hinst
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        by_cases hf : P f
        · rw [ite_eq_left hf, ite_eq_left hf, smul_smul]
          congr 1
          rw [Fintype.prod_eq_mul_prod_compl k, Fintype.prod_eq_mul_prod_compl k]
          have htail : ∀ z : DaniMainkar R G,
              ∏ i ∈ {k}ᶜ, (basis R G).repr (Function.update v k z i) (f i) =
                ∏ i ∈ {k}ᶜ, (basis R G).repr (v i) (f i) := fun z ↦
            Finset.prod_congr rfl fun i hi ↦ by
              have hne : i ≠ k := by simpa using hi
              simp [hne]
          simp only [Function.update_self, htail, map_smul, smul_apply, smul_eq_mul,
            RingHom.id_apply, mul_assoc]
        · rw [ite_eq_right hf, ite_eq_right hf, smul_zero]
      map_eq_zero_of_eq' := fun v a b hv hab ↦ by
        refine Finset.sum_involution (fun f _ ↦ f ∘ Equiv.swap a b) ?_ ?_ ?_ ?_
        · intro f _
          by_cases hf : P f
          · have hf' : P (f ∘ Equiv.swap a b) := (hP f a b).mpr hf
            rw [ite_eq_left hf, ite_eq_left hf']
            have hprod : ∏ i : Fin p, (basis R G).repr (v i) ((f ∘ Equiv.swap a b) i) =
                ∏ i : Fin p, (basis R G).repr (v i) (f i) := by
              refine Equiv.prod_comp (Equiv.swap a b)
                (fun i ↦ (basis R G).repr (v i) (f (Equiv.swap a b i))) |>.symm.trans ?_
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              have hsw : v (Equiv.swap a b i) = v i := by
                by_cases hia : i = a
                · subst hia; rw [Equiv.swap_apply_left, hv]
                · by_cases hib : i = b
                  · subst hib; rw [Equiv.swap_apply_right, hv]
                  · rw [Equiv.swap_apply_of_ne_of_ne hia hib]
              simp only [Equiv.swap_apply_self, hsw]
            have halt : α (genElem R G ∘ (f ∘ Equiv.swap a b)) = -α (genElem R G ∘ f) := by
              simpa [Function.comp_assoc] using α.map_swap (genElem R G ∘ f) hab
            rw [hprod, halt, smul_neg, add_neg_cancel]
          · have hf' : ¬P (f ∘ Equiv.swap a b) := mt (hP f a b).mp hf
            rw [ite_eq_right hf, ite_eq_right hf', add_zero]
        · intro f _ hne hfix
          apply hne
          by_cases hf : P f
          · rw [ite_eq_left hf]
            have hfab : f a = f b := by
              have h := congrFun hfix b
              simpa [Function.comp_apply, Equiv.swap_apply_right] using h
            have hzero : α (genElem R G ∘ f) = 0 :=
              α.map_eq_zero_of_eq (genElem R G ∘ f) (i := a) (j := b)
                (by simp [hfab]) hab
            rw [hzero, smul_zero]
          · exact ite_eq_right hf
        · intro _ _; exact Finset.mem_univ _
        · intro f _; funext i; simp [Function.comp_apply, Equiv.swap_apply_self] }
  map_add' α β := by
    ext v
    rw [add_apply]
    change (∑ f, if P f then (∏ i : Fin p, (basis R G).repr (v i) (f i)) •
        (α + β) (genElem R G ∘ f) else 0) =
      (∑ f, if P f then (∏ i : Fin p, (basis R G).repr (v i) (f i)) •
        α (genElem R G ∘ f) else 0) +
      (∑ f, if P f then (∏ i : Fin p, (basis R G).repr (v i) (f i)) •
        β (genElem R G ∘ f) else 0)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hf : P f
    · simp only [ite_eq_left hf, add_apply, smul_add]
    · simp [hf]
  map_smul' r α := by
    ext v
    rw [smul_apply]
    change (∑ f, if P f then (∏ i : Fin p, (basis R G).repr (v i) (f i)) •
        (r • α) (genElem R G ∘ f) else 0) =
      r • (∑ f, if P f then (∏ i : Fin p, (basis R G).repr (v i) (f i)) •
        α (genElem R G ∘ f) else 0)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hf : P f
    · simp only [ite_eq_left hf, smul_apply, smul_comm r]
    · simp [hf]

/-- Evaluating `basisFilterProj` on a tuple of basis generators keeps `α` if `P g` holds and
returns `0` otherwise. -/
@[simp]
lemma basisFilterProj_apply_genElem [Fintype V] [DecidableRel G.Adj] {p : ℕ}
    (P : (Fin p → V ⊕ OrderedEdge G) → Prop) [DecidablePred P]
    (hP : ∀ f (a b : Fin p), P (f ∘ Equiv.swap a b) ↔ P f)
    (α : LieModule.Cohomology.cochain R (DaniMainkar R G)
      (TrivialLieModule R (DaniMainkar R G) R) p)
    (g : Fin p → V ⊕ OrderedEdge G) :
    basisFilterProj R G P hP α (genElem R G ∘ g) =
      if P g then α (genElem R G ∘ g) else 0 := by
  change ∑ f : Fin p → V ⊕ OrderedEdge G,
      (if P f then (∏ i : Fin p, (basis R G).repr (genElem R G (g i)) (f i)) •
        α (genElem R G ∘ f) else 0) = _
  rw [Finset.sum_eq_single_of_mem g (Finset.mem_univ g)]
  · have hprod : ∏ i : Fin p, (basis R G).repr (genElem R G (g i)) (g i) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by
        rw [← basis_eq_genElem R G (g i), (basis R G).repr_self, Finsupp.single_eq_same]
    rw [hprod, one_smul]
  · intro f _ hfg
    by_cases hf : P f
    · rw [ite_eq_left hf]
      have ⟨i, hi⟩ : ∃ i, g i ≠ f i := by
        by_contra h; push Not at h; exact hfg (funext fun i ↦ (h i).symm)
      have hzero : ∏ j : Fin p, (basis R G).repr (genElem R G (g j)) (f j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by
          rw [← basis_eq_genElem R G (g i), (basis R G).repr_self, Finsupp.single_eq_of_ne hi.symm])
      rw [hzero, zero_smul]
    · exact ite_eq_right hf

/-- Partitioning basis tuples by a finite transposition-invariant invariant `κ` decomposes every
cochain as the sum of its filtered projections. -/
lemma sum_basisFilterProj_eq [Fintype V] [DecidableRel G.Adj] {p : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : (Fin p → V ⊕ OrderedEdge G) → ι)
    (hκ : ∀ f (a b : Fin p), κ (f ∘ Equiv.swap a b) = κ f)
    (α : LieModule.Cohomology.cochain R (DaniMainkar R G)
      (TrivialLieModule R (DaniMainkar R G) R) p) :
    ∑ s : ι, basisFilterProj R G (fun f ↦ κ f = s)
        (fun f a b ↦ by rw [hκ f a b]) α = α := by
  ext v
  have hsum : (∑ s : ι, basisFilterProj R G (fun f ↦ κ f = s)
        (fun f a b ↦ by rw [hκ f a b]) α) v =
      ∑ f : Fin p → V ⊕ OrderedEdge G,
        (∏ i : Fin p, (basis R G).repr (v i) (f i)) • α (genElem R G ∘ f) := by
    rw [sum_apply]
    change ∑ s : ι, ∑ f : Fin p → V ⊕ OrderedEdge G,
        (if κ f = s then (∏ i : Fin p, (basis R G).repr (v i) (f i)) • α (genElem R G ∘ f)
          else 0) = _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ by simp
  rw [hsum]
  have hv : v = fun i : Fin p ↦
      ∑ x : V ⊕ OrderedEdge G, (basis R G).repr (v i) x • genElem R G x := by
    funext i
    have hb := (basis R G).sum_repr (v i)
    calc v i = ∑ x : V ⊕ OrderedEdge G, (basis R G).repr (v i) x • basis R G x := hb.symm
      _ = ∑ x : V ⊕ OrderedEdge G, (basis R G).repr (v i) x • genElem R G x :=
          Finset.sum_congr rfl fun x _ ↦ by rw [basis_eq_genElem]
  conv_rhs => rw [hv]
  have hexp := α.toMultilinearMap.map_sum_finset
    (fun (i : Fin p) (x : V ⊕ OrderedEdge G) ↦ (basis R G).repr (v i) x • genElem R G x)
    (fun _ ↦ (Finset.univ : Finset (V ⊕ OrderedEdge G)))
  symm
  refine hexp.trans ?_
  have hpi : Fintype.piFinset (fun _ : Fin p ↦ (Finset.univ : Finset (V ⊕ OrderedEdge G))) =
      Finset.univ := by ext f; simp
  rw [hpi]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  change α.toMultilinearMap (fun i ↦ (basis R G).repr (v i) (f i) • genElem R G (f i)) = _
  rw [α.toMultilinearMap.map_smul_univ]
  rfl

/-- For fixed degree `p`, every scalar cochain decomposes as a direct sum over weights `w`
(in fact `p ≤ w ≤ 2 * p`). -/
theorem iSup_weightCochain_eq_top [Finite V] (p : ℕ) :
    ⨆ w : ℕ, weightCochain R G p w = ⊤ := by
  let _ := Fintype.ofFinite V
  let _ := Classical.decRel G.Adj
  rw [eq_top_iff]
  intro α _
  let κ : (Fin p → V ⊕ OrderedEdge G) → Fin (2 * p + 1) := fun f ↦
    ⟨∑ i : Fin p, genWeight G (f i), by
      have hle : ∀ x, genWeight G x ≤ 2 := fun x ↦ by cases x <;> dsimp [genWeight] <;> omega
      have hsum : ∑ i : Fin p, genWeight G (f i) ≤ ∑ _ : Fin p, 2 :=
        Finset.sum_le_sum fun i _ ↦ hle (f i)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
      omega⟩
  have hκ : ∀ f (a b : Fin p), κ (f ∘ Equiv.swap a b) = κ f := fun f a b ↦
    Fin.ext (Equiv.sum_comp (Equiv.swap a b) (fun i ↦ genWeight G (f i)))
  have hdecomp := sum_basisFilterProj_eq R G κ hκ α
  rw [← hdecomp]
  refine Submodule.sum_mem _ fun s _ ↦ Submodule.mem_iSup_of_mem s.val ?_
  intro g hg
  rw [basisFilterProj_apply_genElem]
  have hne : κ g ≠ s := fun h ↦ hg (congrArg Fin.val h)
  exact ite_eq_right hne

end Grading

end DaniMainkar
