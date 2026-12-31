/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Grading
public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.CartanMagic
public import LieCohomology.ForMathlib.LinearAlgebra.Matrix.RankCert
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.Sum.Order

/-!
# Explicit differential matrices and Betti-number bridge

Expresses the scalar Chevalley–Eilenberg differential `ceDifferential` in the ordered basis of
`p`-cochains indexed by `p`-element subsets (`CochainIdx I p`), specializes to weight-blocked
`{-1, 0, 1}` matrices for `DaniMainkar R G`, and connects cohomology dimensions to matrix ranks
(ready to be certified via `Matrix.rank_eq_of_cert`).
-/

@[expose] public section

universe u v

namespace LieCohomology.Compute

section DiffMatrix

/-- Canonical lexicographic linear order on `DaniMainkar.OrderedEdge G`. -/
instance orderedEdgeLinearOrder {V : Type v} [LinearOrder V] (G : SimpleGraph V) :
    LinearOrder (DaniMainkar.OrderedEdge G) :=
  LinearOrder.lift' (fun e ↦ toLex e.val) fun _ _ h ↦ Subtype.ext (toLex.injective h)

/-- Canonical `Fintype` instance on the linearly ordered sum `V ⊕ₗ DaniMainkar.OrderedEdge G`. -/
instance lexSumFintype {α β : Type v} [Fintype α] [Fintype β] : Fintype (α ⊕ₗ β) :=
  Fintype.ofEquiv (α ⊕ β) toLex

variable {R : Type u} [CommRing R] {I : Type v} [Fintype I] [LinearOrder I]

/-- The basis index type for `p`-cochains: subsets of `I` of cardinality `p`. -/
abbrev CochainIdx (I : Type v) (p : ℕ) : Type v :=
  { s : Finset I // s.card = p }

/-- Explicit Chevalley–Eilenberg differential matrix `D_p` for trivial coefficients `R`,
given structure constants `c i j k` representing `⁅e_i, e_j⁆ = ∑ k, c i j k • e_k`.
Rows are indexed by `(p + 1)`-subsets `T` and columns by `p`-subsets `S`. -/
def ceDiffMatrix (c : I → I → I → R) (p : ℕ) :
    Matrix (CochainIdx I (p + 1)) (CochainIdx I p) R :=
  fun T S ↦
    let ts := T.val.sort (· ≤ ·)
    -- Sum over pairs `a < b` in `ts` and `k ∈ S` such that `S \ {k} = T \ {a, b}`.
    (List.finRange (ts.length)).foldl (fun acc ia ↦
      (List.finRange (ts.length)).foldl (fun acc' ib ↦
        if _ : ia.val < ib.val then
          let a := ts[ia]
          let b := ts[ib]
          let rest := (T.val.erase a).erase b
          if rest ⊆ S.val then
            let sDiff := S.val \ rest
            acc' + sDiff.sum fun k ↦
              -- Sign from removing `a, b` and inserting `k` in sorted order in `S`.
              (-1 : R) ^ (ia.val + ib.val) *
              (-1 : R) ^ ((S.val.filter (· < k)).card) *
              c a b k
          else acc'
        else acc') acc) 0

/-- Weight of a subset of the linearly ordered basis `V ⊕ₗ DaniMainkar.OrderedEdge G`. -/
def subsetWeightLex {V : Type v} [LinearOrder V] (G : SimpleGraph V)
    (S : Finset (V ⊕ₗ DaniMainkar.OrderedEdge G)) : ℕ :=
  S.sum fun x ↦ DaniMainkar.genWeight G (ofLex x)

/-- For `DaniMainkar R G`, the weight-`w` block of `D_p` has entries in `{-1, 0, 1}`. -/
def dmDiffMatrix {V : Type v} [LinearOrder V] (G : SimpleGraph V) (p w : ℕ) :
    Matrix
      { T : CochainIdx (V ⊕ₗ DaniMainkar.OrderedEdge G) (p + 1) //
        subsetWeightLex G T.val = w }
      { S : CochainIdx (V ⊕ₗ DaniMainkar.OrderedEdge G) p //
        subsetWeightLex G S.val = w }
      ℤ :=
  fun T S ↦
    ceDiffMatrix (fun i j k ↦
      match ofLex i, ofLex j, ofLex k with
      | Sum.inl a, Sum.inl b, Sum.inr e =>
        if a = e.val.1 ∧ b = e.val.2 then 1
        else if a = e.val.2 ∧ b = e.val.1 then -1
        else 0
      | _, _, _ => 0) p T.val S.val

/-- The elementary scalar `p`-cochain associated with a `p`-subset `S : CochainIdx I p`,
given as the determinant of the matrix of dual coordinates in increasing order. -/
noncomputable def basisCochain {L : Type v} [LieRing L] [LieAlgebra R L]
    (b : Module.Basis I R L) {p : ℕ} (S : CochainIdx I p) :
    LieModule.Cohomology.cochain R L (TrivialLieModule R L R) p :=
  ((Matrix.detRowAlternating : (Fin p → R) [⋀^Fin p]→ₗ[R] R)).compLinearMap
    { toFun := fun v j ↦ b.repr v (S.val.orderEmbOfFin S.property j)
      map_add' := fun _ _ ↦ by funext j; simp
      map_smul' := fun _ _ ↦ by funext j; simp }

omit [Fintype I] in
lemma basisCochain_apply {L : Type v} [LieRing L] [LieAlgebra R L]
    (b : Module.Basis I R L) {p : ℕ} (S : CochainIdx I p) (v : Fin p → L) :
    (basisCochain b S v : R) =
      Matrix.det (fun i j : Fin p ↦ b.repr (v i) (S.val.orderEmbOfFin S.property j)) :=
  rfl

omit [Fintype I] in
/-- Evaluating `basisCochain b S` on `b ∘ f` gives the determinant of the indicator matrix. -/
lemma basisCochain_apply_basis {L : Type v} [LieRing L] [LieAlgebra R L]
    (b : Module.Basis I R L) {p : ℕ} (S : CochainIdx I p) (f : Fin p → I) :
    (basisCochain b S (b ∘ f) : R) =
      Matrix.det (fun i j : Fin p ↦
        if f i = S.val.orderEmbOfFin S.property j then (1 : R) else 0) := by
  rw [basisCochain_apply]
  congr 1; ext i j
  simp only [Function.comp_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]

omit [Fintype I] in
/-- Kronecker delta property of `basisCochain` on ordered `p`-tuples of basis vectors. -/
@[simp]
lemma basisCochain_apply_orderEmbOfFin {L : Type v} [LieRing L] [LieAlgebra R L]
    (b : Module.Basis I R L) {p : ℕ} (S T : CochainIdx I p) :
    (basisCochain b S (b ∘ T.val.orderEmbOfFin T.property) : R) =
      if S = T then (1 : R) else (0 : R) := by
  rw [basisCochain_apply_basis]
  by_cases hST : S = T
  · subst hST
    rw [ite_eq_left rfl]
    have hmat : (fun i j : Fin p ↦
        if S.val.orderEmbOfFin S.property i = S.val.orderEmbOfFin S.property j
        then (1 : R) else 0) = (1 : Matrix (Fin p) (Fin p) R) := by
      ext i j
      simp [Matrix.one_apply, (S.val.orderEmbOfFin S.property).injective.eq_iff]
    rw [hmat, Matrix.det_one]
  · rw [ite_eq_right hST]
    have hnot : ¬S.val ⊆ T.val := fun hsub ↦
      hST (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [S.property, T.property])))
    obtain ⟨x, hxS, hxT⟩ := Finset.not_subset.mp hnot
    have hxrange : x ∈ Set.range (S.val.orderEmbOfFin S.property) := by
      rw [Finset.range_orderEmbOfFin]; exact hxS
    obtain ⟨j, hj⟩ := hxrange
    refine Matrix.det_eq_zero_of_column_eq_zero (A := fun i k : Fin p ↦
        if T.val.orderEmbOfFin T.property i = S.val.orderEmbOfFin S.property k
        then (1 : R) else 0) j fun i ↦ ?_
    have hne : T.val.orderEmbOfFin T.property i ≠ S.val.orderEmbOfFin S.property j := fun heq ↦ by
      apply hxT
      rw [← hj, ← heq]
      exact Finset.orderEmbOfFin_mem T.val T.property i
    exact ite_eq_right hne

omit [Fintype I] in
/-- Two scalar `p`-cochains that agree on all increasing `p`-tuples of basis vectors are equal. -/
lemma cochain_eq_of_eq_on_orderEmbOfFin [Finite I] {L : Type v} [LieRing L] [LieAlgebra R L]
    (b : Module.Basis I R L) {p : ℕ}
    {α β : LieModule.Cohomology.cochain R L (TrivialLieModule R L R) p}
    (h : ∀ T : CochainIdx I p,
      α (b ∘ T.val.orderEmbOfFin T.property) = β (b ∘ T.val.orderEmbOfFin T.property)) :
    α = β := by
  have heq_f : ∀ f : Fin p → I, α (b ∘ f) = β (b ∘ f) := fun f ↦ by
    by_cases hinj : Function.Injective f
    · let T : CochainIdx I p :=
        ⟨Finset.univ.image f, by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]⟩
      have hmem : ∀ i : Fin p, f i ∈ Set.range (T.val.orderEmbOfFin T.property) := fun i ↦ by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_image_of_mem f (Finset.mem_univ i)
      let g : Fin p → Fin p := fun i ↦ Classical.choose (hmem i)
      have hg_spec : ∀ i, T.val.orderEmbOfFin T.property (g i) = f i := fun i ↦
        Classical.choose_spec (hmem i)
      have hg_inj : Function.Injective g := fun i j hij ↦
        hinj (by rw [← hg_spec i, ← hg_spec j, hij])
      let σ : Equiv.Perm (Fin p) :=
        Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
      have hf : b ∘ f = (b ∘ T.val.orderEmbOfFin T.property) ∘ σ := by
        funext i; simp [σ, hg_spec]
      rw [hf, α.map_perm, β.map_perm, h T]
    · have ⟨i, j, hij, hne⟩ : ∃ i j : Fin p, f i = f j ∧ i ≠ j := by
        unfold Function.Injective at hinj
        push Not at hinj
        exact hinj
      rw [α.map_eq_zero_of_eq (b ∘ f) (i := i) (j := j) (by simp [hij]) hne,
        β.map_eq_zero_of_eq (b ∘ f) (i := i) (j := j) (by simp [hij]) hne]
  let _ := Fintype.ofFinite I
  have hexp : ∀ (γ : LieModule.Cohomology.cochain R L (TrivialLieModule R L R) p) (v : Fin p → L),
      γ v = ∑ f : Fin p → I, (∏ i : Fin p, b.repr (v i) (f i)) • γ (b ∘ f) := fun γ v ↦ by
    have hv : v = fun i : Fin p ↦ ∑ x : I, b.repr (v i) x • b x := by
      funext i; exact (b.sum_repr (v i)).symm
    conv_lhs => rw [hv]
    refine (γ.toMultilinearMap.map_sum_finset
      (fun (i : Fin p) (x : I) ↦ b.repr (v i) x • b x)
      (fun _ ↦ (Finset.univ : Finset I))).trans ?_
    have hpi : Fintype.piFinset (fun _ : Fin p ↦ (Finset.univ : Finset I)) = Finset.univ := by
      ext f; simp
    rw [hpi]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    change γ.toMultilinearMap (fun i ↦ b.repr (v i) (f i) • b (f i)) = _
    rw [γ.toMultilinearMap.map_smul_univ]; rfl
  ext v
  rw [hexp α v, hexp β v]
  exact Finset.sum_congr rfl fun f _ ↦ by rw [heq_f f]

/-- Linear equivalence identifying scalar `p`-cochains with functions on `CochainIdx I p`. -/
noncomputable def cochainEquivFun {L : Type v} [LieRing L] [LieAlgebra R L]
    (b : Module.Basis I R L) (p : ℕ) :
    LieModule.Cohomology.cochain R L (TrivialLieModule R L R) p ≃ₗ[R] (CochainIdx I p → R) where
  toFun α T := α (b ∘ T.val.orderEmbOfFin T.property)
  invFun g := ∑ S : CochainIdx I p, g S • basisCochain b S
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv α := cochain_eq_of_eq_on_orderEmbOfFin b fun T ↦ by
    let f : CochainIdx I p → R := fun S ↦ α (b ∘ S.val.orderEmbOfFin S.property)
    change (∑ S : CochainIdx I p, f S • basisCochain b S)
        (b ∘ T.val.orderEmbOfFin T.property) = f T
    rw [sum_apply]
    simp only [smul_apply]
    change ∑ S : CochainIdx I p,
      f S • (basisCochain b S (b ∘ T.val.orderEmbOfFin T.property) : R) = f T
    simp only [basisCochain_apply_orderEmbOfFin]
    rw [Finset.sum_eq_single_of_mem T (Finset.mem_univ T)]
    · simp only [↓reduceIte]; exact (smul_eq_mul (f T) 1).trans (mul_one (f T))
    · intro S _ hST; simp only [hST, ↓reduceIte]; exact (smul_eq_mul (f S) 0).trans (mul_zero (f S))
  right_inv g := by
    funext T
    change (∑ S : CochainIdx I p, g S • basisCochain b S) (b ∘ T.val.orderEmbOfFin T.property) =
      g T
    rw [sum_apply]
    simp only [smul_apply]
    change ∑ S : CochainIdx I p,
      g S • (basisCochain b S (b ∘ T.val.orderEmbOfFin T.property) : R) = g T
    simp only [basisCochain_apply_orderEmbOfFin]
    rw [Finset.sum_eq_single_of_mem T (Finset.mem_univ T)]
    · simp only [↓reduceIte]; exact (smul_eq_mul (g T) 1).trans (mul_one (g T))
    · intro S _ hST; simp only [hST, ↓reduceIte]; exact (smul_eq_mul (g S) 0).trans (mul_zero (g S))

/-- The basis of `p`-cochains (with trivial scalar coefficients) induced by a basis `b` of `L`,
indexed by `p`-element subsets `CochainIdx I p`. -/
noncomputable def cochainBasis {L : Type v} [LieRing L] [LieAlgebra R L]
    (b : Module.Basis I R L) (p : ℕ) :
    Module.Basis (CochainIdx I p) R
      (LieModule.Cohomology.cochain R L (TrivialLieModule R L R) p) :=
  Module.Basis.ofEquivFun (cochainEquivFun b p)

@[simp]
lemma cochainBasis_repr {L : Type v} [LieRing L] [LieAlgebra R L]
    (b : Module.Basis I R L) (p : ℕ)
    (α : LieModule.Cohomology.cochain R L (TrivialLieModule R L R) p)
    (T : CochainIdx I p) :
    (cochainBasis b p).repr α T = α (b ∘ T.val.orderEmbOfFin T.property) :=
  rfl

@[simp]
lemma cochainBasis_apply {L : Type v} [LieRing L] [LieAlgebra R L]
    (b : Module.Basis I R L) (p : ℕ) (S : CochainIdx I p) :
    cochainBasis b p S = basisCochain b S := by
  apply (cochainBasis b p).repr.injective
  refine Finsupp.ext fun T ↦ ?_
  simp [cochainBasis_repr, basisCochain_apply_orderEmbOfFin, Module.Basis.repr_self,
    Finsupp.single_apply, eq_comm]

private lemma list_foldl_add {α β : Type*} [AddCommMonoid β]
    (xs : List α) (f : α → β) (init : β) :
    xs.foldl (fun acc x ↦ acc + f x) init = init + (xs.map f).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, add_assoc]

omit [Fintype I] in
/-- Rewrites `ceDiffMatrix` from nested `List.foldl` into a `Finset.sum` over ordered pairs. -/
lemma ceDiffMatrix_eq_sum (c : I → I → I → R) (p : ℕ)
    (T : CochainIdx I (p + 1)) (S : CochainIdx I p) :
    ceDiffMatrix c p T S =
      ∑ q : { q : Fin (p + 1) × Fin (p + 1) // q.1 < q.2 },
        let a := T.val.orderEmbOfFin T.property q.val.1
        let b := T.val.orderEmbOfFin T.property q.val.2
        let rest := (T.val.erase a).erase b
        if rest ⊆ S.val then
          (S.val \ rest).sum fun k ↦
            (-1 : R) ^ (q.val.1.val + q.val.2.val) *
            (-1 : R) ^ ((S.val.filter (· < k)).card) *
            c a b k
        else 0 := by
  let ts := T.val.sort (· ≤ ·)
  have hlen : ts.length = p + 1 := by
    rw [Finset.length_sort, T.property]
  have hget : ∀ (i : Fin ts.length),
      ts[i] = T.val.orderEmbOfFin T.property (i.cast hlen) := by
    let g : Fin (p + 1) → I := fun j ↦ ts[j.cast hlen.symm]
    have hg_strict : StrictMono g := fun i j hij ↦ by
      have hp := (Finset.pairwise_sort T.val (· ≤ ·))
      have hle : g i ≤ g j := (List.pairwise_iff_getElem.mp hp) i.val j.val
        (by rw [hlen]; exact i.isLt) (by rw [hlen]; exact j.isLt) (Fin.lt_def.mp hij)
      have hne : g i ≠ g j := fun heq ↦ by
        have hnd := Finset.sort_nodup T.val (· ≤ ·)
        have := (List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨i.val, by rw [hlen]; exact i.isLt⟩)
          (a₂ := ⟨j.val, by rw [hlen]; exact j.isLt⟩) heq
        exact ne_of_lt hij (Fin.ext (Fin.mk.inj this))
      exact lt_of_le_of_ne hle hne
    have hg_mem : ∀ j, g j ∈ T.val := fun j ↦
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have heq := Finset.orderEmbOfFin_unique T.property hg_mem hg_strict
    intro i
    have := congrFun heq (i.cast hlen)
    simpa [g] using this
  let term : Fin ts.length → Fin ts.length → R := fun ia ib ↦
    if ia.val < ib.val then
      let a := ts[ia]
      let b := ts[ib]
      let rest := (T.val.erase a).erase b
      if rest ⊆ S.val then
        (S.val \ rest).sum fun k ↦
          (-1 : R) ^ (ia.val + ib.val) *
          (-1 : R) ^ ((S.val.filter (· < k)).card) *
          c a b k
      else 0
    else 0
  have hfold_sum : ∀ (f : Fin ts.length → R),
      ((List.finRange ts.length).map f).sum = ∑ i : Fin ts.length, f i := fun f ↦ by
    have hmap : (List.finRange ts.length).map f = List.ofFn f :=
      List.ext_getElem (by simp) fun i h1 h2 ↦ by simp
    rw [hmap, List.sum_ofFn]
  have hfold : ceDiffMatrix c p T S = ∑ ia : Fin ts.length, ∑ ib : Fin ts.length, term ia ib := by
    unfold ceDiffMatrix
    have hinner : ∀ acc ia,
        (List.finRange ts.length).foldl (fun acc' ib ↦
          if _ : ia.val < ib.val then
            let a := ts[ia]
            let b := ts[ib]
            let rest := (T.val.erase a).erase b
            if rest ⊆ S.val then
              let sDiff := S.val \ rest
              acc' + sDiff.sum fun k ↦
                (-1 : R) ^ (ia.val + ib.val) *
                (-1 : R) ^ ((S.val.filter (· < k)).card) *
                c a b k
            else acc'
          else acc') acc = acc + ∑ ib : Fin ts.length, term ia ib := fun acc ia ↦ by
      have heq : (fun acc' ib ↦
          if _ : ia.val < ib.val then
            let a := ts[ia]
            let b := ts[ib]
            let rest := (T.val.erase a).erase b
            if rest ⊆ S.val then
              let sDiff := S.val \ rest
              acc' + sDiff.sum fun k ↦
                (-1 : R) ^ (ia.val + ib.val) *
                (-1 : R) ^ ((S.val.filter (· < k)).card) *
                c a b k
            else acc'
          else acc') = fun acc' ib ↦ acc' + term ia ib := by
        funext acc' ib
        dsimp only [term]
        split_ifs <;> simp
      rw [heq, list_foldl_add, hfold_sum]
    refine (congrArg (fun fn ↦ (List.finRange ts.length).foldl fn 0)
      (funext fun acc ↦ funext fun ia ↦ hinner acc ia)).trans ?_
    rw [list_foldl_add, zero_add, hfold_sum]
  rw [hfold]
  have hcast : ∑ ia : Fin ts.length, ∑ ib : Fin ts.length, term ia ib =
      ∑ q : Fin (p + 1) × Fin (p + 1),
        if q.1 < q.2 then
          let a := T.val.orderEmbOfFin T.property q.1
          let b := T.val.orderEmbOfFin T.property q.2
          let rest := (T.val.erase a).erase b
          if rest ⊆ S.val then
            (S.val \ rest).sum fun k ↦
              (-1 : R) ^ (q.1.val + q.2.val) *
              (-1 : R) ^ ((S.val.filter (· < k)).card) *
              c a b k
          else 0
        else 0 := by
    rw [Fintype.sum_prod_type]
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun ia ↦ ?_
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun ib ↦ ?_
    dsimp only [term, Fin.lt_def, finCongr_apply]
    simp only [hget]
    rfl
  rw [hcast, ← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter fun q : Fin (p + 1) × Fin (p + 1) ↦ q.1 < q.2)
    (fun _ ↦ by simp) _

omit [Fintype I] in
/-- The image of `removeTwo q.1 q.2 q.property (T.orderEmbOfFin)` is `(T.erase a).erase b`. -/
private lemma image_removeTwo_orderEmbOfFin {m : ℕ}
    (T : CochainIdx I (m + 2))
    (q : { q : Fin (m + 2) × Fin (m + 2) // q.1 < q.2 }) :
    let tOrd := T.val.orderEmbOfFin T.property
    Finset.univ.image (LieModule.Cohomology.removeTwo q.val.1 q.val.2 q.property tOrd) =
      (T.val.erase (tOrd q.val.1)).erase (tOrd q.val.2) := by
  intro tOrd
  let i₀ : Fin (m + 1) := ⟨q.val.1.val,
    Nat.lt_of_lt_of_le q.property (Nat.lt_succ_iff.mp q.val.2.isLt)⟩
  have hi₀ : q.val.2.succAbove i₀ = q.val.1 := by
    ext
    rw [Fin.succAbove_of_castSucc_lt q.val.2 i₀ (by
      change q.val.1.val < q.val.2.val; exact Fin.lt_def.mp q.property)]
    rfl
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨fun heq ↦ Fin.succAbove_ne q.val.2 (i₀.succAbove j) (tOrd.injective heq),
      fun heq ↦ Fin.succAbove_ne i₀ j
        (Fin.succAbove_right_injective ((tOrd.injective heq).trans hi₀.symm)),
      Finset.orderEmbOfFin_mem T.val T.property _⟩
  · rintro ⟨hy2, hy1, hyT⟩
    have hyr : y ∈ Set.range tOrd := by rw [Finset.range_orderEmbOfFin]; exact hyT
    obtain ⟨idx, hidx⟩ := hyr
    have hne2 : idx ≠ q.val.2 := fun h ↦ hy2 (by rw [← hidx, h])
    obtain ⟨idx1, hidx1⟩ := Fin.exists_succAbove_eq hne2
    have hne1 : idx1 ≠ i₀ := fun h ↦ hy1 (by rw [← hidx, ← hidx1, h, hi₀])
    obtain ⟨idx2, hidx2⟩ := Fin.exists_succAbove_eq hne1
    exact ⟨idx2, by
      change tOrd (q.val.2.succAbove (i₀.succAbove idx2)) = y
      rw [hidx2, hidx1, hidx]⟩

omit [Fintype I] in
/-- Inserting `k ∈ S` into `S \ {k}` in sorted order moves `k` right past `(S.filter (· < k)).card`
positions, yielding `S.orderEmbOfFin`. -/
private lemma vecCons_eq_orderEmbOfFin_after_move {m : ℕ}
    (S : CochainIdx I (m + 1)) (T : CochainIdx I (m + 2))
    (q : { q : Fin (m + 2) × Fin (m + 2) // q.1 < q.2 })
    (hsub : (T.val.erase (T.val.orderEmbOfFin T.property q.val.1)).erase
      (T.val.orderEmbOfFin T.property q.val.2) ⊆ S.val)
    {k : I} (hk : k ∈ S.val \ ((T.val.erase (T.val.orderEmbOfFin T.property q.val.1)).erase
      (T.val.orderEmbOfFin T.property q.val.2))) :
    let pos := (S.val.filter (· < k)).card
    let r : Fin m → I :=
      LieModule.Cohomology.removeTwo q.val.1 q.val.2 q.property (T.val.orderEmbOfFin T.property)
    let w : Fin (m + 1) → I := Matrix.vecCons k r
    ∃ (hpos : pos < m + 1),
      ∀ j : Fin (m + 1),
        S.val.orderEmbOfFin S.property j =
          if hj : j.val < pos then w ⟨j.val + 1, by omega⟩
          else if j.val = pos then w ⟨0, Nat.zero_lt_succ m⟩
          else w j := by
  intro pos r w
  have hkS : k ∈ S.val := (Finset.mem_sdiff.mp hk).1
  have hk_not_rest : k ∉ (T.val.erase (T.val.orderEmbOfFin T.property q.val.1)).erase
      (T.val.orderEmbOfFin T.property q.val.2) := (Finset.mem_sdiff.mp hk).2
  have hpos_lt : pos < m + 1 := by
    have hlt : (S.val.filter (· < k)).card < S.val.card :=
      Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨k, hkS, lt_irrefl k⟩)
    rw [S.property] at hlt
    exact hlt
  have hpos_le : pos ≤ m := by omega
  refine ⟨hpos_lt, ?_⟩
  let tOrd := T.val.orderEmbOfFin T.property
  let sOrd := S.val.orderEmbOfFin S.property
  have hw_succ : ∀ (j : Fin (m + 1)) (hj : 0 < j.val), w j = r ⟨j.val - 1, by omega⟩ :=
    fun j hj ↦ by
      cases j using Fin.cases with
      | zero => simp at hj
      | succ t => rfl
  have hr_strict : StrictMono r := by
    intro i j hij
    change tOrd (q.val.2.succAbove (Fin.succAbove _ i)) <
      tOrd (q.val.2.succAbove (Fin.succAbove _ j))
    exact tOrd.strictMono ((Fin.strictMono_succAbove _).comp (Fin.strictMono_succAbove _) hij)
  have hrest_eq : Finset.univ.image r =
      (T.val.erase (tOrd q.val.1)).erase (tOrd q.val.2) :=
    image_removeTwo_orderEmbOfFin T q
  have hS_eq : S.val = insert k (Finset.univ.image r) := by
    rw [hrest_eq]
    have hcard_rest : ((T.val.erase (tOrd q.val.1)).erase (tOrd q.val.2)).card = m := by
      rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, T.property]
      · omega
      · exact Finset.orderEmbOfFin_mem T.val T.property q.val.1
      · exact Finset.mem_erase.mpr
          ⟨tOrd.injective.ne (ne_of_gt q.property),
            Finset.orderEmbOfFin_mem T.val T.property q.val.2⟩
    refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset hkS hsub) ?_).symm
    rw [Finset.card_insert_of_notMem hk_not_rest, hcard_rest, S.property]
  let g : Fin (m + 1) → I := fun j ↦
    if hj : j.val < pos then w ⟨j.val + 1, by omega⟩
    else if j.val = pos then w ⟨0, Nat.zero_lt_succ m⟩
    else w j
  have hcard_lt_fin : ∀ (t : ℕ), t ≤ m →
      (Finset.univ.filter fun u : Fin m ↦ u.val < t).card = t := fun t ht ↦ by
    have hbij : (Finset.univ.filter fun u : Fin m ↦ u.val < t).card = (Finset.range t).card :=
      Finset.card_bij (fun u _ ↦ u.val)
        (fun u hu ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun n hn ↦ ⟨⟨n, lt_of_lt_of_le (Finset.mem_range.mp hn) ht⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
    rw [hbij, Finset.card_range]
  have hlt_iff : ∀ i : Fin m, r i < k ↔ i.val < pos := fun i ↦ by
    have hcard_eq : (S.val.filter (· < k)).card =
        (Finset.univ.filter fun t : Fin m ↦ r t < k).card := by
      rw [hS_eq, Finset.filter_insert, ite_eq_right (lt_irrefl k),
        Finset.filter_image, Finset.card_image_of_injective _ hr_strict.injective]
    change r i < k ↔ i.val < (S.val.filter (· < k)).card
    rw [hcard_eq]
    constructor
    · intro hri
      have hsub' : Finset.univ.filter (fun t : Fin m ↦ t.val < i.val + 1) ⊆
          Finset.univ.filter (fun t : Fin m ↦ r t < k) := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact lt_of_le_of_lt (hr_strict.monotone (show t ≤ i by
          change t.val ≤ i.val; omega)) hri
      have hle := Finset.card_le_card hsub'
      rw [hcard_lt_fin (i.val + 1) (by omega)] at hle
      omega
    · intro hilt
      by_contra hnot
      have hge : k ≤ r i := not_lt.mp hnot
      have hsub' : Finset.univ.filter (fun t : Fin m ↦ r t < k) ⊆
          Finset.univ.filter (fun t : Fin m ↦ t.val < i.val) := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        by_contra hge'
        exact not_lt_of_ge (le_trans hge (hr_strict.monotone (not_lt.mp hge'))) ht
      have hle := Finset.card_le_card hsub'
      rw [hcard_lt_fin i.val (by omega)] at hle
      omega
  have hg_strict : StrictMono g := by
    intro a b hab
    have habv : a.val < b.val := Fin.lt_def.mp hab
    dsimp only [g]
    by_cases ha : a.val < pos
    · by_cases hb : b.val < pos
      · rw [dite_eq_left ha, dite_eq_left hb]
        exact hr_strict (show (⟨a.val, by omega⟩ : Fin m) < ⟨b.val, by omega⟩ by
          change a.val < b.val; exact habv)
      · rw [dite_eq_left ha, dite_eq_right hb]
        by_cases hbe : b.val = pos
        · rw [ite_eq_left hbe]
          exact (hlt_iff ⟨a.val, by omega⟩).mpr ha
        · rw [ite_eq_right hbe, hw_succ b (by omega)]
          have h1 : r ⟨a.val, by omega⟩ < k := (hlt_iff ⟨a.val, by omega⟩).mpr ha
          have h2 : ¬r ⟨b.val - 1, by omega⟩ < k :=
            mt (hlt_iff ⟨b.val - 1, by omega⟩).mp (by change ¬b.val - 1 < pos; omega)
          exact lt_of_lt_of_le h1 (not_lt.mp h2)
    · rw [dite_eq_right ha]
      have hb : ¬b.val < pos := by omega
      rw [dite_eq_right hb]
      by_cases hae : a.val = pos
      · rw [ite_eq_left hae, ite_eq_right (by omega : b.val ≠ pos), hw_succ b (by omega)]
        have h2 : ¬r ⟨b.val - 1, by omega⟩ < k :=
          mt (hlt_iff ⟨b.val - 1, by omega⟩).mp (by change ¬b.val - 1 < pos; omega)
        have hne : r ⟨b.val - 1, by omega⟩ ≠ k := fun heq ↦
          hk_not_rest (hrest_eq ▸
            Finset.mem_image.mpr ⟨⟨b.val - 1, by omega⟩, Finset.mem_univ _, heq⟩)
        exact lt_of_le_of_ne (not_lt.mp h2) hne.symm
      · rw [ite_eq_right hae, ite_eq_right (by omega : b.val ≠ pos),
          hw_succ a (by omega), hw_succ b (by omega)]
        exact hr_strict (show (⟨a.val - 1, by omega⟩ : Fin m) < ⟨b.val - 1, by omega⟩ by
          change a.val - 1 < b.val - 1; omega)
  have hg_img : Finset.univ.image g = S.val := by
    rw [hS_eq]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨j, rfl⟩
      dsimp only [g]
      by_cases hj : j.val < pos
      · rw [dite_eq_left hj]; exact Or.inr ⟨⟨j.val, by omega⟩, rfl⟩
      · rw [dite_eq_right hj]
        by_cases hje : j.val = pos
        · rw [ite_eq_left hje]; exact Or.inl rfl
        · rw [ite_eq_right hje, hw_succ j (by omega)]
          exact Or.inr ⟨⟨j.val - 1, by omega⟩, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨⟨pos, hpos_lt⟩, by simp [g, w]⟩
      · by_cases hi : i.val < pos
        · refine ⟨⟨i.val, by omega⟩, ?_⟩
          simp [g, hi, w]
        · refine ⟨⟨i.val + 1, by omega⟩, ?_⟩
          have h1 : ¬i.val + 1 < pos := by omega
          have h2 : i.val + 1 ≠ pos := by omega
          simp [g, h1, h2, w]
  have heq : g = sOrd :=
    Finset.orderEmbOfFin_unique S.property (fun j ↦ by
      rw [← hg_img]; exact Finset.mem_image_of_mem g (Finset.mem_univ j)) hg_strict
  intro j
  have := congrFun heq.symm j
  simpa [g] using this

/-- Bridge theorem: `ceDiffMatrix` represents `ceDifferential` in the ordered basis of
`p`-cochains induced by a basis of `L`. -/
theorem ceDiffMatrix_toLin_eq {L : Type v} [LieRing L] [LieAlgebra R L]
    (b : Module.Basis I R L) (c : I → I → I → R)
    (hc : ∀ i j k, b.repr ⁅b i, b j⁆ k = c i j k) (p : ℕ) :
    Matrix.toLin (cochainBasis b p) (cochainBasis b (p + 1)) (ceDiffMatrix c p) =
      LieModule.Cohomology.ceDifferential R L (TrivialLieModule R L R) p := by
  apply (cochainBasis b p).ext; intro S
  apply (cochainBasis b (p + 1)).repr.injective; refine Finsupp.ext fun T ↦ ?_
  have hLHS : ((cochainBasis b (p + 1)).repr
      ((Matrix.toLin (cochainBasis b p) (cochainBasis b (p + 1)) (ceDiffMatrix c p))
        (cochainBasis b p S))) T = ceDiffMatrix c p T S := by
    have hsum_apply : ∀ (s : Finset (CochainIdx I (p + 1)))
        (g : CochainIdx I (p + 1) → CochainIdx I (p + 1) →₀ R),
        (∑ x ∈ s, g x) T = ∑ x ∈ s, g x T := fun s g ↦ by
      induction s using Finset.cons_induction <;> simp [*]
    rw [Matrix.toLin_self, map_sum, hsum_apply]
    rw [Finset.sum_eq_single_of_mem T (Finset.mem_univ T)]
    · simp
    · intro x _ hxT; simp [hxT]
  rw [hLHS, cochainBasis_repr, cochainBasis_apply]
  rw [ceDiffMatrix_eq_sum]
  cases p with
  | zero =>
    rw [LieModule.Cohomology.ceDifferential_zero_apply,
      trivial_lie_zero L (TrivialLieModule R L R)]
    exact Finset.sum_eq_zero fun q _ ↦ absurd q.property (by omega)
  | succ m =>
    rw [LieModule.Cohomology.ceDifferential_succ_apply_of_isTrivial]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    let tOrd := T.val.orderEmbOfFin T.property
    let a := tOrd q.val.1
    let bb := tOrd q.val.2
    let rest := (T.val.erase a).erase bb
    let r : Fin m → I := LieModule.Cohomology.removeTwo q.val.1 q.val.2 q.property tOrd
    have hrm_comp : LieModule.Cohomology.removeTwo q.val.1 q.val.2 q.property (b ∘ tOrd) =
        b ∘ r := rfl
    rw [hrm_comp]
    have hbr : ⁅b a, b bb⁆ = ∑ k : I, c a bb k • b k := by
      rw [← b.sum_repr ⁅b a, b bb⁆]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hc a bb k]
    change (if rest ⊆ S.val then _ else 0) =
      (-1 : ℤ) ^ (q.val.1.val + q.val.2.val) •
        basisCochain b S (Matrix.vecCons ⁅b a, b bb⁆ (b ∘ r))
    have hexp_vec : basisCochain b S (Matrix.vecCons ⁅b a, b bb⁆ (b ∘ r)) =
        ∑ k : I, c a bb k • basisCochain b S (Matrix.vecCons (b k) (b ∘ r)) := by
      have hupd : Matrix.vecCons ⁅b a, b bb⁆ (b ∘ r) =
          Function.update (Matrix.vecCons (0 : L) (b ∘ r)) 0 (∑ k : I, c a bb k • b k) := by
        funext i; cases i using Fin.cases with
        | zero => simp [hbr]
        | succ j => simp
      rw [hupd, (basisCochain b S).map_update_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [(basisCochain b S).map_update_smul]
      have hf : Function.update (Matrix.vecCons (0 : L) (b ∘ r)) 0 (b k) =
          Matrix.vecCons (b k) (b ∘ r) := by
        funext i; cases i using Fin.cases <;> simp
      rw [hf]
    rw [hexp_vec, Finset.smul_sum]
    have hsign_int : ∀ (z : R), ((-1 : ℤ) ^ (q.val.1.val + q.val.2.val)) • z =
        (-1 : R) ^ (q.val.1.val + q.val.2.val) * z := fun z ↦ by
      simp [zsmul_eq_mul]
    have hrhs_cast : (∑ k : I, (-1 : ℤ) ^ (q.val.1.val + q.val.2.val) •
          c a bb k • basisCochain b S (Matrix.vecCons (b k) (b ∘ r))) =
        ∑ k : I, ((-1 : R) ^ (q.val.1.val + q.val.2.val) * c a bb k) •
          basisCochain b S (Matrix.vecCons (b k) (b ∘ r)) :=
      Finset.sum_congr rfl fun k _ ↦ by
        let z : R := basisCochain b S (Matrix.vecCons (b k) (b ∘ r))
        change ((-1 : ℤ) ^ (q.val.1.val + q.val.2.val)) • (c a bb k • z) =
          ((-1 : R) ^ (q.val.1.val + q.val.2.val) * c a bb k) • z
        rw [smul_eq_mul, smul_eq_mul, hsign_int, mul_assoc]
    rw [hrhs_cast]
    have hterm_zero_of_not_sub : ¬rest ⊆ S.val → ∀ k : I,
        (basisCochain b S (Matrix.vecCons (b k) (b ∘ r)) : R) = 0 := fun hns k ↦ by
      obtain ⟨x, hxR, hxS⟩ := Finset.not_subset.mp hns
      have hxrange : x ∈ Set.range r := by
        have : x ∈ Finset.univ.image r := (image_removeTwo_orderEmbOfFin T q).symm ▸ hxR
        simpa using this
      obtain ⟨j, hj⟩ := hxrange
      change Matrix.det (fun i col : Fin (m + 1) ↦
        b.repr (Matrix.vecCons (b k) (b ∘ r) i) (S.val.orderEmbOfFin S.property col)) = 0
      refine Matrix.det_eq_zero_of_row_eq_zero j.succ fun col ↦ ?_
      simp only [Matrix.cons_val_succ, Function.comp_apply, Module.Basis.repr_self,
        Finsupp.single_apply]
      have hne : r j ≠ S.val.orderEmbOfFin S.property col := fun heq ↦
        hxS (hj ▸ heq ▸ Finset.orderEmbOfFin_mem S.val S.property col)
      exact ite_eq_right hne.symm
    let evalB : I → R := fun k ↦ basisCochain b S (Matrix.vecCons (b k) (b ∘ r))
    change (if rest ⊆ S.val then
        (S.val \ rest).sum fun k ↦
          (-1 : R) ^ (q.val.1.val + q.val.2.val) *
            (-1 : R) ^ ((S.val.filter (· < k)).card) * c a bb k
        else (0 : R)) =
      ∑ k : I, ((-1 : R) ^ (q.val.1.val + q.val.2.val) * c a bb k) * evalB k
    by_cases hsub : rest ⊆ S.val
    · rw [ite_eq_left hsub]
      have heval : ∀ k ∈ S.val \ rest,
          evalB k = (-1 : R) ^ ((S.val.filter (· < k)).card) := fun k hk ↦ by
        obtain ⟨hpos_lt, hmove⟩ := vecCons_eq_orderEmbOfFin_after_move S T q hsub hk
        let pos := (S.val.filter (· < k)).card
        have hm := LieModule.Cohomology.alternating_moveRight
          (basisCochain b S) (b ∘ Matrix.vecCons k r) 0 pos (by omega)
        have hLHS : (fun j : Fin (m + 1) ↦
            if j.val < 0 then (b ∘ Matrix.vecCons k r) j
            else if hj : j.val < 0 + pos then (b ∘ Matrix.vecCons k r) ⟨j.val + 1, by omega⟩
            else if j.val = 0 + pos then (b ∘ Matrix.vecCons k r) ⟨0, by omega⟩
            else (b ∘ Matrix.vecCons k r) j) = b ∘ S.val.orderEmbOfFin S.property := by
          funext j
          simp only [Nat.not_lt_zero, ↓reduceIte, Nat.zero_add, Function.comp_apply, hmove j]
          split_ifs <;> rfl
        rw [hLHS, basisCochain_apply_orderEmbOfFin, ite_eq_left rfl] at hm
        have hinv : (-1 : ℤ) ^ pos * (-1 : ℤ) ^ pos = 1 := by
          rw [← mul_pow]; norm_num
        have hvec : b ∘ Matrix.vecCons k r = Matrix.vecCons (b k) (b ∘ r) := by
          funext i; cases i using Fin.cases <;> rfl
        rw [hvec] at hm
        have hres := congrArg (((-1 : ℤ) ^ pos) • ·) hm
        simp only [smul_smul, hinv, one_smul] at hres
        change ((-1 : ℤ) ^ pos) • (1 : R) = evalB k at hres
        rw [← hres, zsmul_eq_mul, mul_one]
        simp [Int.cast_pow, Int.cast_neg, Int.cast_one]
        rfl
      have hzero_out : ∀ k : I, k ∉ S.val \ rest → evalB k = 0 := fun k hk ↦ by
        by_cases hkS : k ∈ S.val
        · have hkR : k ∈ rest := by
            by_contra hnr; exact hk (Finset.mem_sdiff.mpr ⟨hkS, hnr⟩)
          have hkimg : k ∈ Finset.univ.image r :=
            (image_removeTwo_orderEmbOfFin T q).symm ▸ hkR
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hkimg
          exact (basisCochain b S).map_eq_zero_of_eq _ (i := 0) (j := j.succ)
            (by simp [hj]) (Fin.succ_ne_zero j).symm
        · change Matrix.det (fun i col : Fin (m + 1) ↦
            b.repr (Matrix.vecCons (b k) (b ∘ r) i) (S.val.orderEmbOfFin S.property col)) = 0
          refine Matrix.det_eq_zero_of_row_eq_zero 0 fun col ↦ ?_
          simp only [Matrix.cons_val_zero, Module.Basis.repr_self, Finsupp.single_apply]
          exact ite_eq_right fun heq : S.val.orderEmbOfFin S.property col = k ↦
            hkS (heq ▸ Finset.orderEmbOfFin_mem S.val S.property col)
      rw [← Finset.sum_subset (Finset.subset_univ (S.val \ rest))
        (fun k _ hk ↦ by rw [hzero_out k hk, mul_zero])]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [heval k hk]; ring
    · rw [ite_eq_right hsub]
      symm
      exact Finset.sum_eq_zero fun k _ ↦ by
        have h0 : evalB k = 0 := hterm_zero_of_not_sub hsub k
        rw [h0, mul_zero]

/-- Exact Betti number formula over a field `k`:
`dim_k H^p(L, k) = choose d p - rank D_p - rank D_{p-1}` (with `D_{-1} = 0`). -/
theorem finrank_cohomology_eq {k : Type u} [Field k] {L : Type u} [LieRing L] [LieAlgebra k L]
    {I₀ : Type u} [Fintype I₀] [LinearOrder I₀]
    (b : Module.Basis I₀ k L) (c : I₀ → I₀ → I₀ → k)
    (hc : ∀ i j l, b.repr ⁅b i, b j⁆ l = c i j l) (p : ℕ) :
    let dp := (ceDiffMatrix c p).rank
    let dm := match p with | 0 => 0 | q + 1 => (ceDiffMatrix c q).rank
    Module.finrank k (LieModule.Cohomology.ceCohomology k L (TrivialLieModule k L k) p) =
      Nat.choose (Fintype.card I₀) p - dp - dm := by
  intro dp dm
  let K := LieModule.Cohomology.ceCochainComplex k L (TrivialLieModule k L k)
  have : Module.Finite k
      (LieModule.Cohomology.cochain k L (TrivialLieModule k L k) p) :=
    Module.Finite.of_basis (cochainBasis b p)
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (LieModule.Cohomology.ceDifferential k L (TrivialLieModule k L k) p)
  have hcard : Module.finrank k
      (LieModule.Cohomology.cochain k L (TrivialLieModule k L k) p) =
      Nat.choose (Fintype.card I₀) p := by
    rw [Module.finrank_eq_card_basis (cochainBasis b p)]
    have hc_eq : Fintype.card (CochainIdx I₀ p) =
        (Finset.univ.powersetCard p : Finset (Finset I₀)).card := by
      rw [Fintype.card_subtype]
      congr 1; ext s; simp [Finset.mem_powersetCard]
    rw [hc_eq, Finset.card_powersetCard, Finset.card_univ]
  have hdp : Module.finrank k
      (LinearMap.range (LieModule.Cohomology.ceDifferential k L (TrivialLieModule k L k) p)) =
      dp := by
    rw [← ceDiffMatrix_toLin_eq b c hc p]
    exact (Matrix.rank_eq_finrank_range_toLin (ceDiffMatrix c p)
      (cochainBasis b (p + 1)) (cochainBasis b p)).symm
  have hhom_dim : ∀ (i : ℕ) (prev : ℕ) (hp : (ComplexShape.up ℕ).prev i = prev),
      let S := K.sc' prev i (i + 1)
      Module.finrank k (K.homology i) + Module.finrank k (LinearMap.range S.f.hom) =
        Module.finrank k (LinearMap.ker S.g.hom) := fun i prev hp ↦ by
    intro S
    let eH : K.homology i ≃ₗ[k] (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
      (CategoryTheory.ShortComplex.homologyMapIso
        (K.isoSc' prev i (i + 1) hp ((ComplexShape.up ℕ).next_eq' rfl)) ≪≫
        S.moduleCatHomologyIso).toLinearEquiv
    have hfinH : Module.finrank k (K.homology i) =
        Module.finrank k (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
      eH.finrank_eq
    have : Module.Finite k S.X₂ := Module.Finite.of_basis (cochainBasis b i)
    have hquot := Submodule.finrank_quotient_add_finrank (LinearMap.range S.moduleCatToCycles)
    have hrange_eq : Module.finrank k (LinearMap.range S.moduleCatToCycles) =
        Module.finrank k (LinearMap.range S.f.hom) := by
      have hcomp : (LinearMap.ker S.g.hom).subtype.comp S.moduleCatToCycles = S.f.hom := rfl
      calc Module.finrank k (LinearMap.range S.moduleCatToCycles)
          = Module.finrank k
              (Submodule.map (LinearMap.ker S.g.hom).subtype
                (LinearMap.range S.moduleCatToCycles)) :=
            (Submodule.finrank_map_subtype_eq _ _).symm
        _ = Module.finrank k
              (LinearMap.range ((LinearMap.ker S.g.hom).subtype.comp S.moduleCatToCycles)) := by
            rw [LinearMap.range_comp]
        _ = Module.finrank k (LinearMap.range S.f.hom) := by rw [hcomp]
    rw [hfinH, ← hrange_eq]; exact hquot
  cases p with
  | zero =>
    have h := hhom_dim 0 ((ComplexShape.up ℕ).prev 0) rfl
    have hg : (K.sc' ((ComplexShape.up ℕ).prev 0) 0 1).g.hom =
        LieModule.Cohomology.ceDifferential k L (TrivialLieModule k L k) 0 := by
      change (K.d 0 1).hom = _
      rw [LieModule.Cohomology.ceCochainComplex_d]; rfl
    have hf : (K.sc' ((ComplexShape.up ℕ).prev 0) 0 1).f.hom = 0 := by
      have hprev : ¬(ComplexShape.up ℕ).Rel ((ComplexShape.up ℕ).prev 0) 0 := by
        intro hrel; have : (ComplexShape.up ℕ).prev 0 + 1 = 0 := hrel; omega
      change (K.d ((ComplexShape.up ℕ).prev 0) 0).hom = 0
      rw [K.shape _ _ hprev]; rfl
    dsimp only at h
    rw [hg, hf, LinearMap.range_zero, finrank_bot, add_zero] at h
    have hker : Module.finrank k
        (LinearMap.ker (LieModule.Cohomology.ceDifferential k L (TrivialLieModule k L k) 0)) =
        Nat.choose (Fintype.card I₀) 0 - dp := by
      rw [hcard, hdp] at hrn; omega
    have h' : Module.finrank k (K.homology 0) =
        Module.finrank k
          (LinearMap.ker (LieModule.Cohomology.ceDifferential k L (TrivialLieModule k L k) 0)) := h
    change Module.finrank k (K.homology 0) = Nat.choose (Fintype.card I₀) 0 - dp - 0
    omega
  | succ q =>
    have h := hhom_dim (q + 1) q ((ComplexShape.up ℕ).prev_eq' rfl)
    have hg : (K.sc' q (q + 1) (q + 2)).g.hom =
        LieModule.Cohomology.ceDifferential k L (TrivialLieModule k L k) (q + 1) := by
      change (K.d (q + 1) (q + 2)).hom = _
      rw [LieModule.Cohomology.ceCochainComplex_d]; rfl
    have hf : (K.sc' q (q + 1) (q + 2)).f.hom =
        LieModule.Cohomology.ceDifferential k L (TrivialLieModule k L k) q := by
      change (K.d q (q + 1)).hom = _
      rw [LieModule.Cohomology.ceCochainComplex_d]; rfl
    have hdm : Module.finrank k
        (LinearMap.range (LieModule.Cohomology.ceDifferential k L (TrivialLieModule k L k) q)) =
        dm := by
      rw [← ceDiffMatrix_toLin_eq b c hc q]
      exact (Matrix.rank_eq_finrank_range_toLin (ceDiffMatrix c q)
        (cochainBasis b (q + 1)) (cochainBasis b q)).symm
    dsimp only at h
    rw [hg, hf] at h
    have h' : Module.finrank k (K.homology (q + 1)) +
        Module.finrank k
          (LinearMap.range (LieModule.Cohomology.ceDifferential k L (TrivialLieModule k L k) q)) =
        Module.finrank k
          (LinearMap.ker
            (LieModule.Cohomology.ceDifferential k L (TrivialLieModule k L k) (q + 1))) := h
    change Module.finrank k (K.homology (q + 1)) = Nat.choose (Fintype.card I₀) (q + 1) - dp - dm
    rw [hcard, hdp] at hrn
    omega

end DiffMatrix

end LieCohomology.Compute
