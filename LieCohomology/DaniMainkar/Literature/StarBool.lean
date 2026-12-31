/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Literature.BooleanLattice

/-!
# Star-graph basis, block invariants, and differential formula

Provides the interleaved linearly ordered basis index `StarIdx n`,
structure constants, block decomposition invariants, and differential entry formula for
`DaniMainkar k₀ (starGraph n)`, used by `LieCohomology.DaniMainkar.Literature.StarGraphs`.
-/

@[expose] public section

namespace DaniMainkar.Literature

open LieCohomology.Compute

section StarBasis

/-- Interleaved linearly ordered basis index for `DaniMainkar k₀ (starGraph n)`. -/
inductive StarIdx (n : ℕ) : Type
  | center : StarIdx n
  | leaf : (Fin n ×ₗ Bool) → StarIdx n

/-- Equivalence between `StarIdx n` and `Option (Fin n ×ₗ Bool)`. -/
def starIdxOptionEquiv (n : ℕ) : StarIdx n ≃ Option (Fin n ×ₗ Bool) where
  toFun | .center => none | .leaf p => some p
  invFun | none => .center | some p => .leaf p
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance (n : ℕ) : Fintype (StarIdx n) :=
  Fintype.ofEquiv (Option (Fin n ×ₗ Bool)) (starIdxOptionEquiv n).symm

/-- Cardinality of `StarIdx n`. -/
lemma card_starIdx (n : ℕ) : Fintype.card (StarIdx n) = 2 * n + 1 := by
  rw [Fintype.card_congr (starIdxOptionEquiv n), Fintype.card_option,
    Fintype.card_congr toLex.symm, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega

/-- Numeric rank embedding giving `StarIdx n` its canonical linear order (`center` first, then
`leaf (toLex (j, false))`, `leaf (toLex (j, true))` in lexicographic order). -/
def starIdxRank {n : ℕ} : StarIdx n → Fin (2 * n + 1)
  | .center => 0
  | .leaf p => ⟨1 + 2 * (ofLex p).1.val + if (ofLex p).2 then 1 else 0, by
      have := (ofLex p).1.isLt; cases (ofLex p).2 <;> simp <;> omega⟩

/-- Injectivity of `starIdxRank`. -/
lemma starIdxRank_injective {n : ℕ} : Function.Injective (@starIdxRank n) := fun a b h ↦ by
  cases a with
  | center => cases b with
    | center => rfl
    | leaf q =>
      have hv : (0 : ℕ) = 1 + 2 * (ofLex q).1.val + (if (ofLex q).2 then 1 else 0) :=
        congrArg Fin.val h
      omega
  | leaf p => cases b with
    | center =>
      have hv : 1 + 2 * (ofLex p).1.val + (if (ofLex p).2 then 1 else 0) = (0 : ℕ) :=
        congrArg Fin.val h
      omega
    | leaf q =>
      have hv := congrArg Fin.val h; dsimp only [starIdxRank] at hv
      have h1 : (ofLex p).1 = (ofLex q).1 := Fin.ext (by
        cases hp : (ofLex p).2 <;> cases hq : (ofLex q).2 <;> simp [hp, hq] at hv <;> omega)
      have h2 : (ofLex p).2 = (ofLex q).2 := by
        cases hp : (ofLex p).2 <;> cases hq : (ofLex q).2 <;> simp [hp, hq] at hv ⊢ <;> omega
      congr 1; exact (toLex_ofLex p).symm.trans ((congrArg toLex (Prod.ext h1 h2)).trans
        (toLex_ofLex q))

/-- Canonical linear order on `StarIdx n`, lifted from `starIdxRank`. -/
instance (n : ℕ) : LinearOrder (StarIdx n) :=
  LinearOrder.lift' starIdxRank starIdxRank_injective

/-- `StarIdx.center` is strictly below every `StarIdx.leaf p`. -/
@[simp]
lemma starIdx_center_lt_leaf {n : ℕ} (p : Fin n ×ₗ Bool) :
    (StarIdx.center : StarIdx n) < StarIdx.leaf p := by
  change (starIdxRank StarIdx.center).val < (starIdxRank (StarIdx.leaf p)).val
  dsimp only [starIdxRank, Fin.val_zero]; omega

/-- No element of `StarIdx n` is strictly below `StarIdx.center`. -/
@[simp]
lemma starIdx_not_lt_center {n : ℕ} (x : StarIdx n) : ¬(x < StarIdx.center) := by
  change ¬((starIdxRank x).val < (starIdxRank StarIdx.center).val)
  dsimp only [starIdxRank, Fin.val_zero]; omega

/-- `StarIdx.center` is the bottom element for `≤` on `StarIdx n`. -/
@[simp]
lemma starIdx_center_le {n : ℕ} (x : StarIdx n) : (StarIdx.center : StarIdx n) ≤ x := by
  change (starIdxRank StarIdx.center).val ≤ (starIdxRank x).val
  dsimp only [starIdxRank, Fin.val_zero]; omega

/-- Order on `StarIdx.leaf` elements agrees with `Fin n ×ₗ Bool`. -/
@[simp]
lemma starIdx_leaf_lt_leaf {n : ℕ} (p q : Fin n ×ₗ Bool) :
    (StarIdx.leaf p : StarIdx n) < StarIdx.leaf q ↔ p < q := by
  change starIdxRank (StarIdx.leaf p) < starIdxRank (StarIdx.leaf q) ↔ p < q
  rw [Fin.lt_def, Prod.Lex.lt_iff]
  dsimp only [starIdxRank]
  cases hp : (ofLex p).2 <;> cases hq : (ofLex q).2 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, lt_self_iff_false, and_false, or_false,
      show (false : Bool) < true by decide, and_true,
      show ¬((true : Bool) < false) by decide,
      Fin.lt_def, Fin.ext_iff] <;> omega

/-- Equivalence between `StarIdx n` and the vertex-and-edge basis index of `starGraph n`. -/
def starIdxEquiv (n : ℕ) : StarIdx n ≃ Fin (n + 1) ⊕ OrderedEdge (starGraph n) where
  toFun
    | .center => Sum.inl 0
    | .leaf p =>
      if (ofLex p).2 then
        Sum.inr ⟨(0, (ofLex p).1.succ), Fin.succ_pos _, Or.inl ⟨rfl, Fin.succ_ne_zero _⟩⟩
      else Sum.inl (ofLex p).1.succ
  invFun
    | Sum.inl i => if h : i = 0 then StarIdx.center else StarIdx.leaf (toLex (i.pred h, false))
    | Sum.inr e =>
      have hne : e.val.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) e.property.1)
      StarIdx.leaf (toLex (e.val.2.pred hne, true))
  left_inv x := by
    cases x with
    | center => simp
    | leaf p =>
      cases hb : (ofLex p).2
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, Fin.succ_ne_zero, ↓reduceDIte,
          Fin.pred_succ]
        congr 1
        have hp : ((ofLex p).1, false) = ofLex p := Prod.ext rfl hb.symm
        exact congrArg toLex hp
      · simp only [hb, ↓reduceIte, Fin.pred_succ]
        congr 1
        have hp : ((ofLex p).1, true) = ofLex p := Prod.ext rfl hb.symm
        exact congrArg toLex hp
  right_inv y := by
    cases y with
    | inl i =>
      by_cases hi : i = 0
      · subst hi; simp
      · simp [hi, Fin.succ_pred]
    | inr e =>
      have h0 : e.val.1 = 0 := by
        rcases e.property.2 with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact h1
        · exact absurd (h2 ▸ e.property.1) (Fin.not_lt_zero _)
      simp only [↓reduceIte, ofLex_toLex, Fin.succ_pred]
      congr 1; exact Subtype.ext (Prod.ext h0.symm rfl)

/-- Structure constants of `DaniMainkar k₀ (starGraph n)` in the `StarIdx n` basis. -/
def starStructConst (k₀ : Type) [CommRing k₀] (n : ℕ) (i j l : StarIdx n) : k₀ :=
  match i, j, l with
  | .center, .leaf p, .leaf q =>
    if (ofLex p).2 = false ∧ (ofLex q).2 = true ∧ (ofLex p).1 = (ofLex q).1 then 1 else 0
  | .leaf p, .center, .leaf q =>
    if (ofLex p).2 = false ∧ (ofLex q).2 = true ∧ (ofLex p).1 = (ofLex q).1 then -1 else 0
  | _, _, _ => 0

/-- Specification of `starStructConst` in the reindexed `StarIdx n` basis. -/
lemma starStructConst_spec (k₀ : Type) [Field k₀] (n : ℕ) (i j l : StarIdx n) :
    let b := (basis k₀ (starGraph n)).reindex (starIdxEquiv n).symm
    b.repr ⁅b i, b j⁆ l = starStructConst k₀ n i j l := by
  intro b
  simp only [b, Module.Basis.repr_reindex, Module.Basis.reindex_apply, Equiv.symm_symm]
  cases i with
  | center => cases j with
    | center => cases l with
      | center => simp [starIdxEquiv, starStructConst, basis_inl]
      | leaf q => cases hq : (ofLex q).2 <;> simp [starIdxEquiv, starStructConst, basis_inl]
    | leaf p => cases hp : (ofLex p).2 with
      | true => cases l <;> simp [starIdxEquiv, starStructConst, hp, basis_inr]
      | false => cases l with
        | center => simp [starIdxEquiv, starStructConst, hp, basis_inl]
        | leaf q => cases hq : (ofLex q).2 with
          | false => simp [starIdxEquiv, starStructConst, hp, hq, basis_inl]
          | true =>
            simp only [starIdxEquiv, Finsupp.equivMapDomain_apply, Equiv.symm_symm,
              Equiv.coe_fn_mk, hp, hq, Bool.false_eq_true, ↓reduceIte, basis_inl,
              starStructConst, true_and]
            rw [basis_repr_inr]
            simp only [bracket_edge, vertGen_vert, Pi.single_apply, Fin.succ_inj,
              Ne.symm (Fin.succ_ne_zero _), Fin.succ_ne_zero]
            by_cases heq : (ofLex p).1 = (ofLex q).1
            · simp [heq]
            · simp [heq, Ne.symm heq]
  | leaf p => cases hp : (ofLex p).2 with
    | true => cases j <;> cases l <;> simp [starIdxEquiv, starStructConst, hp, basis_inr]
    | false => cases j with
      | leaf p' => cases hp' : (ofLex p').2 with
        | true => cases l <;> simp [starIdxEquiv, starStructConst, hp, hp', basis_inr]
        | false => cases l with
          | center => simp [starIdxEquiv, starStructConst, hp, hp', basis_inl]
          | leaf q => cases hq : (ofLex q).2 <;>
              simp [starIdxEquiv, starStructConst, hp, hp', hq, basis_inl, bracket_edge,
                vertGen_vert, Ne.symm (Fin.succ_ne_zero _)]
      | center => cases l with
        | center => simp [starIdxEquiv, starStructConst, hp, basis_inl]
        | leaf q => cases hq : (ofLex q).2 with
          | false => simp [starIdxEquiv, starStructConst, hp, hq, basis_inl]
          | true =>
            simp only [starIdxEquiv, Finsupp.equivMapDomain_apply, Equiv.symm_symm,
              Equiv.coe_fn_mk, hp, hq, Bool.false_eq_true, ↓reduceIte, basis_inl,
              starStructConst, true_and]
            rw [basis_repr_inr]
            simp only [bracket_edge, vertGen_vert, Pi.single_apply, Fin.succ_inj,
              Ne.symm (Fin.succ_ne_zero _), Fin.succ_ne_zero]
            by_cases heq : (ofLex p).1 = (ofLex q).1
            · simp [heq]
            · simp [heq, Ne.symm heq]

/-- Vertex support of a generator in `StarIdx n` coordinates. -/
def starSupport (n : ℕ) : StarIdx n → Finset (Fin (n + 1))
  | .center => {0}
  | .leaf p => if (ofLex p).2 then {0, (ofLex p).1.succ} else {(ofLex p).1.succ}

/-- Agreement of `starSupport` with `genSupport` via `starIdxEquiv`. -/
lemma starSupport_eq (n : ℕ) (x : StarIdx n) :
    starSupport n x = genSupport (starGraph n) (starIdxEquiv n x) := by
  cases x with
  | center => rfl
  | leaf p => cases hb : (ofLex p).2 <;> simp [starSupport, starIdxEquiv, genSupport, hb]

/-- Leaves appearing in both vertex and edge form inside `S`. -/
def starBlockI {n : ℕ} (S : Finset (StarIdx n)) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦
    StarIdx.leaf (toLex (j, false)) ∈ S ∧ StarIdx.leaf (toLex (j, true)) ∈ S

/-- Leaves appearing in exactly one of vertex or edge form inside `S`. -/
def starBlockJ {n : ℕ} (S : Finset (StarIdx n)) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦
    (StarIdx.leaf (toLex (j, false)) ∈ S) ≠ (StarIdx.leaf (toLex (j, true)) ∈ S)

/-- Count of leaves in `starBlockJ S` appearing in vertex (`false`) form. -/
def starBlockS {n : ℕ} (S : Finset (StarIdx n)) : ℕ :=
  ((starBlockJ S).filter fun j ↦ StarIdx.leaf (toLex (j, false)) ∈ S).card

/-- Canonical subset of `StarIdx n` attached to `(I, J, A)`. -/
def starMkSet {n : ℕ} (I J : Finset (Fin n)) (A : Finset J) : Finset (StarIdx n) :=
  I.image (fun j ↦ StarIdx.leaf (toLex (j, false))) ∪
  I.image (fun j ↦ StarIdx.leaf (toLex (j, true))) ∪
  A.image (fun j : J ↦ StarIdx.leaf (toLex (j.val, false))) ∪
  (J \ A.image Subtype.val).image (fun j ↦ StarIdx.leaf (toLex (j, true)))

/-- Membership characterization for `false`-tagged elements of `starMkSet`. -/
lemma starMkSet_mem_false {n : ℕ} {I J : Finset (Fin n)} {A : Finset J} (i : Fin n) :
    StarIdx.leaf (toLex (i, false)) ∈ starMkSet I J A ↔
      i ∈ I ∨ ∃ h : i ∈ J, (⟨i, h⟩ : J) ∈ A := by
  simp only [starMkSet, Finset.mem_union, Finset.mem_image, StarIdx.leaf.injEq,
    toLex.injective.eq_iff, Prod.mk.injEq, and_true, Bool.true_eq_false, and_false,
    exists_false, or_false]
  exact ⟨by rintro (⟨j, hj, rfl⟩ | ⟨⟨j, hj⟩, hA, rfl⟩)
            · exact Or.inl hj
            · exact Or.inr ⟨hj, hA⟩,
    by rintro (hi | ⟨hi, hA⟩)
       · exact Or.inl ⟨i, hi, rfl⟩
       · exact Or.inr ⟨⟨i, hi⟩, hA, rfl⟩⟩

/-- Membership characterization for `true`-tagged elements of `starMkSet`. -/
lemma starMkSet_mem_true {n : ℕ} {I J : Finset (Fin n)} {A : Finset J} (i : Fin n) :
    StarIdx.leaf (toLex (i, true)) ∈ starMkSet I J A ↔
      i ∈ I ∨ (i ∈ J ∧ ¬∃ h : i ∈ J, (⟨i, h⟩ : J) ∈ A) := by
  simp only [starMkSet, Finset.mem_union, Finset.mem_image, StarIdx.leaf.injEq,
    toLex.injective.eq_iff, Prod.mk.injEq, and_true, Bool.false_eq_true, and_false,
    exists_false, false_or, or_false, Finset.mem_sdiff]
  exact ⟨by
      rintro (⟨j, hj, rfl⟩ | ⟨j, ⟨hj, hnot⟩, rfl⟩)
      · exact Or.inl hj
      · exact Or.inr ⟨hj, fun ⟨h, hA⟩ ↦ hnot ⟨⟨j, h⟩, hA, rfl⟩⟩,
    by
      rintro (hi | ⟨hi, hnot⟩)
      · exact Or.inl ⟨i, hi, rfl⟩
      · exact Or.inr ⟨i, ⟨hi, fun ⟨⟨j, hj⟩, hA, heq⟩ ↦ hnot ⟨heq ▸ hj, heq ▸ hA⟩⟩, rfl⟩⟩

/-- Invariants of `starMkSet I J A` for disjoint `I` and `J`. -/
lemma starMkSet_props {n : ℕ} {I J : Finset (Fin n)} (hdisj : Disjoint I J)
    (A : Finset J) :
    StarIdx.center ∉ starMkSet I J A ∧
    starBlockI (starMkSet I J A) = I ∧
    starBlockJ (starMkSet I J A) = J ∧
    starBlockS (starMkSet I J A) = A.card ∧
    (starMkSet I J A).card = 2 * I.card + J.card := by
  have hIeq : starBlockI (starMkSet I J A) = I := by
    ext i; simp only [starBlockI, Finset.mem_filter, Finset.mem_univ, true_and,
      starMkSet_mem_false, starMkSet_mem_true]
    exact ⟨by rintro ⟨hi | ⟨hJ, hA⟩, hi' | ⟨_, hnot⟩⟩ <;> try assumption
              exact absurd ⟨hJ, hA⟩ hnot,
      fun hi ↦ ⟨Or.inl hi, Or.inl hi⟩⟩
  have hJeq : starBlockJ (starMkSet I J A) = J := by
    ext i; simp only [starBlockJ, Finset.mem_filter, Finset.mem_univ, true_and,
      starMkSet_mem_false, starMkSet_mem_true]
    constructor
    · intro hne; by_cases hi : i ∈ I
      · exact absurd (by simp [hi]) hne
      · by_cases hJ : i ∈ J
        · exact hJ
        · exact absurd (by simp [hi, hJ]) hne
    · intro hJ; have hi : i ∉ I := Finset.disjoint_right.mp hdisj hJ
      by_cases hA : (⟨i, hJ⟩ : J) ∈ A <;> simp [hi, hJ, hA]
  have hSeq : starBlockS (starMkSet I J A) = A.card := by
    rw [starBlockS, hJeq]
    have : (J.filter fun i ↦ StarIdx.leaf (toLex (i, false)) ∈ starMkSet I J A) =
        A.image Subtype.val := by
      ext i; simp only [Finset.mem_filter, starMkSet_mem_false, Finset.mem_image]
      exact ⟨by rintro ⟨hJ, hi | ⟨hJ', hA⟩⟩
                · exact absurd hi (Finset.disjoint_right.mp hdisj hJ)
                · exact ⟨⟨i, hJ'⟩, hA, rfl⟩,
        by rintro ⟨⟨j, hj⟩, hA, rfl⟩; exact ⟨hj, Or.inr ⟨hj, hA⟩⟩⟩
    rw [this, Finset.card_image_of_injective _ Subtype.val_injective]
  have hcard : (starMkSet I J A).card = 2 * I.card + J.card := by
    have h1 : (starMkSet I J A).card = ∑ j : Fin n,
        ((if StarIdx.leaf (toLex (j, false)) ∈ starMkSet I J A then 1 else 0) +
         (if StarIdx.leaf (toLex (j, true)) ∈ starMkSet I J A then 1 else 0)) := by
      calc (starMkSet I J A).card
          = ∑ x : StarIdx n, if x ∈ starMkSet I J A then 1 else 0 := by
            rw [← Finset.card_filter]; congr 1; ext x; simp
        _ = _ := by
          rw [← Equiv.sum_comp (starIdxOptionEquiv n).symm,
            Fintype.sum_option,
            show (starIdxOptionEquiv n).symm none = StarIdx.center from rfl,
            ite_eq_right (by simp [starMkSet]), zero_add,
            show (∑ x : Fin n ×ₗ Bool,
              if (starIdxOptionEquiv n).symm (some x) ∈ starMkSet I J A then 1 else 0) =
              ∑ x : Fin n ×ₗ Bool, if StarIdx.leaf x ∈ starMkSet I J A then 1 else 0 from rfl,
            show (Finset.univ : Finset (Fin n ×ₗ Bool)) = Finset.univ.image toLex from by
              ext x; simp,
            Finset.sum_image (f := fun x : Fin n ×ₗ Bool ↦
              if StarIdx.leaf x ∈ starMkSet I J A then 1 else 0)
              (fun _ _ _ _ h ↦ toLex.injective h),
            Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [Fintype.sum_bool, add_comm]
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl fun j _ ↦ show
        (if StarIdx.leaf (toLex (j, false)) ∈ starMkSet I J A then 1 else 0) +
        (if StarIdx.leaf (toLex (j, true)) ∈ starMkSet I J A then 1 else 0) =
        (if j ∈ starBlockI (starMkSet I J A) then 2 else 0) +
        (if j ∈ starBlockJ (starMkSet I J A) then 1 else 0) from by
      simp only [starBlockI, starBlockJ, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1' : StarIdx.leaf (toLex (j, false)) ∈ starMkSet I J A <;>
      by_cases h2' : StarIdx.leaf (toLex (j, true)) ∈ starMkSet I J A <;> simp [h1', h2']
    rw [h1, hsum, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.univ_inter, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul, hIeq, hJeq]; omega
  exact ⟨by simp [starMkSet], hIeq, hJeq, hSeq, hcard⟩

/-- Recovery of any `StarIdx.center`-free subset of `StarIdx n` from its `(I, J, A)` parameters. -/
lemma star_eq_mkSet {n : ℕ} (S : Finset (StarIdx n)) (hnS : StarIdx.center ∉ S) :
    let I := starBlockI S; let J := starBlockJ S
    let A : Finset J := (J.filter fun j ↦ StarIdx.leaf (toLex (j, false)) ∈ S).subtype (· ∈ J)
    S = starMkSet I J A := by
  intro I J A; ext x; cases x with
  | center => simp [hnS, starMkSet]
  | leaf q =>
    cases hb : (ofLex q).2
    · have hq : q = toLex ((ofLex q).1, false) :=
        (toLex_ofLex q).symm.trans (congrArg toLex (Prod.ext rfl hb))
      rw [hq, starMkSet_mem_false]
      simp only [I, J, A, starBlockI, starBlockJ, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hF; by_cases hT : StarIdx.leaf (toLex ((ofLex q).1, true)) ∈ S
        · exact Or.inl ⟨hF, hT⟩
        · have hne : (StarIdx.leaf (toLex ((ofLex q).1, false)) ∈ S) ≠
              (StarIdx.leaf (toLex ((ofLex q).1, true)) ∈ S) := by simp [hF, hT]
          exact Or.inr ⟨hne, Finset.mem_subtype.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, hF⟩)⟩
      · rintro (⟨hF, _⟩ | ⟨_, hmem⟩)
        · exact hF
        · exact (Finset.mem_filter.mp (Finset.mem_subtype.mp hmem)).2
    · have hq : q = toLex ((ofLex q).1, true) :=
        (toLex_ofLex q).symm.trans (congrArg toLex (Prod.ext rfl hb))
      rw [hq, starMkSet_mem_true]
      simp only [I, J, A, starBlockI, starBlockJ, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hT; by_cases hF : StarIdx.leaf (toLex ((ofLex q).1, false)) ∈ S
        · exact Or.inl ⟨hF, hT⟩
        · have hne : (StarIdx.leaf (toLex ((ofLex q).1, false)) ∈ S) ≠
              (StarIdx.leaf (toLex ((ofLex q).1, true)) ∈ S) := by simp [hF, hT]
          exact Or.inr ⟨hne, fun ⟨_, hmem⟩ ↦
            hF (Finset.mem_filter.mp (Finset.mem_subtype.mp hmem)).2⟩
      · rintro (⟨_, hT⟩ | ⟨hne, hnot⟩)
        · exact hT
        · by_contra hT; have hF : StarIdx.leaf (toLex ((ofLex q).1, false)) ∈ S := by
            by_contra hF'; exact hne (by simp [hF', hT])
          exact hnot ⟨hne, Finset.mem_subtype.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, hF⟩)⟩

/-- Cardinality invariants for `StarIdx.center`-free `p`-subsets of `StarIdx n`. -/
lemma star_card_invariants {n p : ℕ} (S : CochainIdx (StarIdx n) p) (hnS : StarIdx.center ∉ S.val) :
    Disjoint (starBlockI S.val) (starBlockJ S.val) ∧
    2 * (starBlockI S.val).card + (starBlockJ S.val).card = p ∧
    starBlockS S.val ≤ (starBlockJ S.val).card := by
  have hd : Disjoint (starBlockI S.val) (starBlockJ S.val) :=
    Finset.disjoint_left.mpr fun j hI hJ ↦ by
      simp only [starBlockI, starBlockJ, Finset.mem_filter, Finset.mem_univ, true_and] at hI hJ
      exact hJ (by simp [hI.1, hI.2])
  let A : Finset (starBlockJ S.val) :=
    ((starBlockJ S.val).filter fun j ↦ StarIdx.leaf (toLex (j, false)) ∈ S.val).subtype
      (· ∈ starBlockJ S.val)
  have hp := (starMkSet_props hd A).2.2.2.2
  rw [← star_eq_mkSet S.val hnS, S.property] at hp
  exact ⟨hd, hp.symm, Finset.card_filter_le _ _⟩

/-- Inserting `StarIdx.center` does not change `starBlockI`. -/
lemma starBlockI_insert_none {n : ℕ} (S : Finset (StarIdx n)) :
    starBlockI (insert StarIdx.center S) = starBlockI S := by ext i; simp [starBlockI]

/-- Inserting `StarIdx.center` does not change `starBlockJ`. -/
lemma starBlockJ_insert_none {n : ℕ} (S : Finset (StarIdx n)) :
    starBlockJ (insert StarIdx.center S) = starBlockJ S := by ext i; simp [starBlockJ]

/-- Inserting `StarIdx.center` does not change `starBlockS`. -/
lemma starBlockS_insert_none {n : ℕ} (S : Finset (StarIdx n)) :
    starBlockS (insert StarIdx.center S) = starBlockS S := by
  unfold starBlockS; rw [starBlockJ_insert_none]; congr 1; ext i; simp

/-- Effect of a nonzero differential step on `(starBlockI, starBlockJ, starBlockS)`. -/
lemma starBlock_step {n : ℕ} {S T : Finset (StarIdx n)} {j : Fin n}
    (hjT : StarIdx.leaf (toLex (j, true)) ∈ S) (hjF : StarIdx.leaf (toLex (j, false)) ∉ S)
    (hTeq : T = insert StarIdx.center (insert (StarIdx.leaf (toLex (j, false)))
      (S.erase (StarIdx.leaf (toLex (j, true)))))) :
    starBlockI T = starBlockI S ∧ starBlockJ T = starBlockJ S ∧
      starBlockS T = starBlockS S + 1 := by
  have hI : starBlockI T = starBlockI S := by
    ext i; simp only [starBlockI, Finset.mem_filter, Finset.mem_univ, true_and, hTeq,
      Finset.mem_insert, Finset.mem_erase, reduceCtorEq, false_or]
    by_cases hij : i = j
    · subst hij; simp [hjF, hjT]
    · simp [show (StarIdx.leaf (toLex (i, false)) : StarIdx n) ≠
          StarIdx.leaf (toLex (j, false)) by simp [hij],
        show (StarIdx.leaf (toLex (i, false)) : StarIdx n) ≠ StarIdx.leaf (toLex (j, true)) by simp,
        show (StarIdx.leaf (toLex (i, true)) : StarIdx n) ≠ StarIdx.leaf (toLex (j, false)) by simp,
        show (StarIdx.leaf (toLex (i, true)) : StarIdx n) ≠
          StarIdx.leaf (toLex (j, true)) by simp [hij]]
  have hJ : starBlockJ T = starBlockJ S := by
    ext i; simp only [starBlockJ, Finset.mem_filter, Finset.mem_univ, true_and, hTeq,
      Finset.mem_insert, Finset.mem_erase, reduceCtorEq, false_or]
    by_cases hij : i = j
    · subst hij; simp [hjF, hjT]
    · simp [show (StarIdx.leaf (toLex (i, false)) : StarIdx n) ≠
          StarIdx.leaf (toLex (j, false)) by simp [hij],
        show (StarIdx.leaf (toLex (i, false)) : StarIdx n) ≠ StarIdx.leaf (toLex (j, true)) by simp,
        show (StarIdx.leaf (toLex (i, true)) : StarIdx n) ≠ StarIdx.leaf (toLex (j, false)) by simp,
        show (StarIdx.leaf (toLex (i, true)) : StarIdx n) ≠
          StarIdx.leaf (toLex (j, true)) by simp [hij]]
  have hSeq : starBlockS T = starBlockS S + 1 := by
    unfold starBlockS; rw [hJ]
    have hjJ : j ∈ starBlockJ S := by simp [starBlockJ, hjF, hjT]
    have hf : ((starBlockJ S).filter fun i ↦ StarIdx.leaf (toLex (i, false)) ∈ T) =
        insert j ((starBlockJ S).filter fun i ↦ StarIdx.leaf (toLex (i, false)) ∈ S) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_insert, hTeq, Finset.mem_erase,
        reduceCtorEq, false_or]
      by_cases hij : i = j
      · subst hij; simp [hjJ]
      · simp [hij, show (StarIdx.leaf (toLex (i, false)) : StarIdx n) ≠
            StarIdx.leaf (toLex (j, false)) by
            simp [hij],
          show (StarIdx.leaf (toLex (i, false)) : StarIdx n) ≠
            StarIdx.leaf (toLex (j, true)) by simp]
    rw [hf, Finset.card_insert_of_notMem (by simp [hjF])]
  exact ⟨hI, hJ, hSeq⟩

end StarBasis

section StarDifferential

/-- `(-1)^a = (-1)^b` whenever `a` and `b` have the same parity. -/
private lemma neg_one_pow_eq_of_mod_two {k₀ : Type} [CommRing k₀] {a b : ℕ}
    (h : a % 2 = b % 2) : (-1 : k₀) ^ a = (-1 : k₀) ^ b := by
  have h1 : ∀ t : ℕ, (-1 : k₀) ^ t = (-1 : k₀) ^ (t % 2) := fun t ↦ by
    conv_lhs => rw [← Nat.div_add_mod t 2, pow_add, pow_mul]; norm_num
  rw [h1 a, h1 b, h]

/-- If `StarIdx.center` belongs to a `(p + 1)`-subset `A`, it is the 0-th element in order. -/
private lemma starIdx_orderEmbOfFin_zero {n p : ℕ} (A : Finset (StarIdx n))
    (hA : A.card = p + 1) (hn : StarIdx.center ∈ A) :
    A.orderEmbOfFin hA 0 = StarIdx.center := by
  obtain ⟨i, hi⟩ := (Finset.range_orderEmbOfFin A hA ▸ hn :
    StarIdx.center ∈ Set.range (A.orderEmbOfFin hA))
  have h0 : A.orderEmbOfFin hA 0 ≤ StarIdx.center :=
    hi ▸ (A.orderEmbOfFin hA).monotone (Fin.zero_le i)
  cases h : A.orderEmbOfFin hA 0 with
  | center => rfl
  | leaf _ => rw [h] at h0; exact absurd h0 (by simp)

/-- Entry formula for `ceDiffMatrix (starStructConst k₀ n) p`. -/
lemma starDiffMatrix_apply (k₀ : Type) [CommRing k₀] (n p : ℕ)
    (T : CochainIdx (StarIdx n) (p + 1)) (S : CochainIdx (StarIdx n) p) :
    ceDiffMatrix (starStructConst k₀ n) p T S =
      if StarIdx.center ∉ S.val ∧ StarIdx.center ∈ T.val ∧
          ∃ j : Fin n, StarIdx.leaf (toLex (j, true)) ∈ S.val ∧
            StarIdx.leaf (toLex (j, false)) ∉ S.val ∧
            T.val = insert StarIdx.center (insert (StarIdx.leaf (toLex (j, false)))
              (S.val.erase (StarIdx.leaf (toLex (j, true)))))
      then -1 else 0 := by
  have hneg1 : ∀ a b : ℕ, a % 2 = b % 2 → (-1 : k₀) ^ a = (-1 : k₀) ^ b :=
    fun _ _ h ↦ neg_one_pow_eq_of_mod_two h
  have hpos_none := @starIdx_orderEmbOfFin_zero n p
  by_cases hcond : StarIdx.center ∉ S.val ∧ StarIdx.center ∈ T.val ∧
      ∃ j : Fin n, StarIdx.leaf (toLex (j, true)) ∈ S.val ∧
        StarIdx.leaf (toLex (j, false)) ∉ S.val ∧
        T.val = insert StarIdx.center (insert (StarIdx.leaf (toLex (j, false)))
          (S.val.erase (StarIdx.leaf (toLex (j, true)))))
  · rw [ite_eq_left hcond]; obtain ⟨hnS, hnT, j, hjT, hjF, hTeq⟩ := hcond
    let xF : StarIdx n := StarIdx.leaf (toLex (j, false))
    let xT : StarIdx n := StarIdx.leaf (toLex (j, true))
    have h0 := hpos_none T.val T.property hnT
    have hxF_mem : xF ∈ T.val := by
      rw [hTeq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    obtain ⟨ib, hib⟩ := (Finset.range_orderEmbOfFin T.val T.property ▸ hxF_mem :
      xF ∈ Set.range (T.val.orderEmbOfFin T.property))
    have hib_pos : (0 : Fin (p + 1)) < ib := by
      by_contra h; have : ib = 0 := Fin.ext (Nat.eq_zero_of_not_pos h)
      subst this; rw [h0] at hib; simp [xF] at hib
    let q₀ : { q : Fin (p + 1) × Fin (p + 1) // q.1 < q.2 } := ⟨(0, ib), hib_pos⟩
    rw [ceDiffMatrix_eq_sum, Finset.sum_eq_single q₀]
    · dsimp only [q₀]; rw [h0, hib]
      have hrest : (T.val.erase StarIdx.center).erase xF = S.val.erase xT := by
        rw [hTeq]; ext y; simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨by rintro ⟨hyF, hy0, rfl | rfl | h⟩
                  · exact absurd rfl hy0
                  · exact absurd rfl hyF
                  · exact h,
          by rintro ⟨hyT, hyS⟩
             by_cases h1 : y = xF
             · exact absurd (by dsimp only [xF] at h1; rw [← h1]; exact hyS) hjF
             · exact ⟨h1, fun h ↦ hnS (h ▸ hyS), Or.inr (Or.inr ⟨hyT, hyS⟩)⟩⟩
      rw [hrest, ite_eq_left (Finset.erase_subset _ _)]
      have hsdiff : S.val \ S.val.erase xT = {xT} := by
        ext y; simp only [Finset.mem_sdiff, Finset.mem_erase, not_and, Finset.mem_singleton]
        exact ⟨fun ⟨hy, h⟩ ↦ by by_contra hne; exact h hne hy,
          fun hy ↦ ⟨hy ▸ hjT, fun h _ ↦ h hy⟩⟩
      rw [hsdiff, Finset.sum_singleton, show starStructConst k₀ n StarIdx.center xF xT = 1 by
        simp [starStructConst, xF, xT], mul_one]
      have hfilt1 : S.val.filter (· < xT) = (S.val.erase xT).filter (· < xT) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hy, hlt⟩ ↦ ⟨⟨ne_of_lt hlt, hy⟩, hlt⟩, fun ⟨⟨_, hy⟩, hlt⟩ ↦ ⟨hy, hlt⟩⟩
      have hfilt2 : (S.val.erase xT).filter (· < xT) = (S.val.erase xT).filter (· < xF) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_erase]
        refine and_congr_right fun ⟨_, hyS⟩ ↦ ?_
        cases y with
        | center => simp [xF, xT]
        | leaf p' =>
          simp only [xF, xT, starIdx_leaf_lt_leaf, Prod.Lex.lt_iff]; constructor
          · rintro (h | ⟨h1, h2⟩)
            · exact Or.inl h
            · cases hb : (ofLex p').2
              · exact absurd (by
                  have : ofLex p' = (j, false) := Prod.ext h1 hb
                  exact congrArg toLex this : p' = toLex (j, false))
                  fun h ↦ hjF (h ▸ hyS)
              · simp [hb] at h2
          · rintro (h | ⟨_, h2⟩)
            · exact Or.inl h
            · cases hb : (ofLex p').2
              · simp [hb] at h2 ⊢
              · rw [hb] at h2; exact absurd h2 (show ¬((true : Bool) < false) by decide)
      have hpos_ib : ib.val = 1 + (S.val.filter (· < xT)).card := by
        rw [← card_filter_lt_orderEmbOfFin T.val T.property ib, hib, hTeq,
          Finset.filter_insert, ite_eq_left (by simp [xF] : (StarIdx.center : StarIdx n) < xF),
          Finset.filter_insert, ite_eq_right (lt_irrefl xF),
          Finset.card_insert_of_notMem (by
            simp only [Finset.mem_filter, Finset.mem_erase, not_and]
            exact fun h _ ↦ hnS h.2),
          hfilt1, hfilt2, add_comm]
      rw [show (0 : Fin (p + 1)).val = 0 from rfl, hpos_ib, ← pow_add]
      exact (hneg1 _ 1 (by omega)).trans (pow_one _)
    · intro q _ hqne; dsimp only; split_ifs with hsub
      · refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hlS : l ∈ S.val := (Finset.mem_sdiff.mp hl).1
        by_cases hq1 : q.val.1 = 0
        · rw [hq1, h0]
          cases h2 : T.val.orderEmbOfFin T.property q.val.2 with
          | center => simp [starStructConst]
          | leaf p2 => cases hl' : l with
            | center => simp [starStructConst]
            | leaf pl =>
              simp only [starStructConst]; split_ifs with hm
              · exfalso
                have hp2_ne : StarIdx.leaf p2 ≠ xF := fun heq ↦ hqne (Subtype.ext (Prod.ext hq1
                  ((T.val.orderEmbOfFin T.property).injective (by rw [h2, heq, hib]))))
                have hpl_eq_xT : StarIdx.leaf pl = xT := by
                  by_contra hne_t
                  have hsub_t : S.val.erase xT ⊆ T.val.erase StarIdx.center := fun z hz ↦
                    Finset.mem_erase.mpr ⟨fun h ↦ hnS (h ▸ Finset.mem_of_mem_erase hz),
                      by rw [hTeq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)⟩
                  have hpl_T := hsub_t (Finset.mem_erase.mpr ⟨hne_t, hl' ▸ hlS⟩)
                  have hnot := (Finset.mem_sdiff.mp hl).2
                  rw [hq1, h0, h2, hl'] at hnot
                  exact hnot (Finset.mem_erase.mpr ⟨fun h ↦ by
                    have := congrArg (fun z : StarIdx n ↦
                    Option.map (fun x ↦ (ofLex x).2) (starIdxOptionEquiv n z)) h
                    simp [hm.1, hm.2.1, starIdxOptionEquiv] at this, hpl_T⟩)
                have h1_eq : (ofLex p2).1 = j :=
                  hm.2.2.trans (by
                    have := congrArg (fun z : StarIdx n ↦
                    Option.map (fun x ↦ (ofLex x).1) (starIdxOptionEquiv n z)) hpl_eq_xT
                    simpa [xT, starIdxOptionEquiv] using this)
                exact hp2_ne (by
                  dsimp only [xF]; congr 1
                  exact congrArg toLex (Prod.ext h1_eq hm.1))
              · ring
        · have h1_ne : T.val.orderEmbOfFin T.property q.val.1 ≠ StarIdx.center := fun h ↦
            hq1 ((T.val.orderEmbOfFin T.property).injective (h.trans h0.symm))
          have h2_ne : T.val.orderEmbOfFin T.property q.val.2 ≠ StarIdx.center :=
            fun h ↦ hq1 (Fin.ext (by
            have hidx := (T.val.orderEmbOfFin T.property).injective (h.trans h0.symm)
            have hlt_q := q.property
            have : q.val.2.val = 0 := congrArg Fin.val hidx
            omega))
          cases h1 : T.val.orderEmbOfFin T.property q.val.1 with
          | center => exact absurd h1 h1_ne
          | leaf _ => cases h2 : T.val.orderEmbOfFin T.property q.val.2 with
            | center => exact absurd h2 h2_ne
            | leaf _ => simp [starStructConst]
      · rfl
    · intro h; exact absurd (Finset.mem_univ q₀) h
  · rw [ite_eq_right hcond, ceDiffMatrix_eq_sum]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    dsimp only; split_ifs with hsub
    · refine Finset.sum_eq_zero fun l hl ↦ ?_
      by_cases hc : starStructConst k₀ n (T.val.orderEmbOfFin T.property q.val.1)
          (T.val.orderEmbOfFin T.property q.val.2) l = 0
      · rw [hc, mul_zero]
      · exfalso; apply hcond
        have hlS : l ∈ S.val := (Finset.mem_sdiff.mp hl).1
        have hlt_ab := (T.val.orderEmbOfFin T.property).strictMono q.property
        cases ha : T.val.orderEmbOfFin T.property q.val.1 with
        | center =>
          cases hb : T.val.orderEmbOfFin T.property q.val.2 with
          | center => rw [ha, hb] at hlt_ab; exact absurd hlt_ab (lt_irrefl _)
          | leaf pb => cases hl' : l with
            | center => simp [starStructConst, ha, hb, hl'] at hc
            | leaf pl =>
              simp only [starStructConst, ha, hb, hl'] at hc; split_ifs at hc with hm
              · set j := (ofLex pb).1
                have haT : (StarIdx.center : StarIdx n) ∈ T.val :=
                  ha ▸ Finset.orderEmbOfFin_mem T.val T.property q.val.1
                have hb_eq : T.val.orderEmbOfFin T.property q.val.2 =
                    StarIdx.leaf (toLex (j, false)) := by
                  rw [hb]; congr 1; exact congrArg toLex (Prod.ext rfl hm.1)
                have hbT : StarIdx.leaf (toLex (j, false)) ∈ T.val :=
                  hb_eq ▸ Finset.orderEmbOfFin_mem T.val T.property q.val.2
                have hlT : l = StarIdx.leaf (toLex (j, true)) := by
                  rw [hl']; congr 1; exact congrArg toLex (Prod.ext hm.2.2.symm hm.2.1)
                have hpb_eq : pb = toLex (j, false) :=
                  congrArg toLex (Prod.ext rfl hm.1)
                have hrest : (T.val.erase StarIdx.center).erase (StarIdx.leaf (toLex (j, false))) =
                    S.val.erase l := by
                  have hsub' : (T.val.erase StarIdx.center).erase
                      (StarIdx.leaf (toLex (j, false))) ⊆ S.val := by
                    simpa [ha, hb, hpb_eq] using hsub
                  have hl_n : l ∉ (T.val.erase StarIdx.center).erase
                      (StarIdx.leaf (toLex (j, false))) := by
                    have hn := (Finset.mem_sdiff.mp hl).2
                    simpa [ha, hb, hpb_eq] using hn
                  refine Finset.eq_of_subset_of_card_le
                    (Finset.subset_erase.mpr ⟨hsub', fun h ↦ hl_n h⟩) ?_
                  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by simp, hbT⟩),
                    Finset.card_erase_of_mem haT, Finset.card_erase_of_mem hlS,
                    T.property, S.property]
                  omega
                refine ⟨fun hn ↦ by
                    have : StarIdx.center ∈ S.val.erase l :=
                      Finset.mem_erase.mpr ⟨by simp [hlT], hn⟩
                    rw [← hrest] at this; simp at this,
                  haT, j, hlT ▸ hlS, fun hF ↦ by
                    have : StarIdx.leaf (toLex (j, false)) ∈ S.val.erase l :=
                      Finset.mem_erase.mpr ⟨by simp [hlT], hF⟩
                    rw [← hrest] at this; simp at this, ?_⟩
                rw [← hlT, ← hrest]; ext y; simp only [Finset.mem_insert, Finset.mem_erase]
                exact ⟨fun hy ↦ by
                  by_cases h1 : y = StarIdx.center
                  · exact Or.inl h1
                  · by_cases h2 : y = StarIdx.leaf (toLex (j, false))
                    · exact Or.inr (Or.inl h2)
                    · exact Or.inr (Or.inr ⟨h2, h1, hy⟩),
                  by rintro (rfl | rfl | ⟨_, _, hy⟩) <;> assumption⟩
              · simp at hc
        | leaf _ => cases hb : T.val.orderEmbOfFin T.property q.val.2 with
          | center => rw [ha, hb] at hlt_ab; exact absurd hlt_ab (by simp)
          | leaf _ => simp [starStructConst, ha, hb] at hc
    · rfl

end StarDifferential

end DaniMainkar.Literature
