/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Literature.Common
public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.TiraoGeneral
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Basic cohomology and independence polynomials of general 2-step nilpotent Lie algebras

Core general definitions and lower bounds from Aldi, Gabrielsen, Grandini, Harris, and Kelley
(*J. Pure Appl. Algebra* **230**(7), 2026, 108169, `arXiv:2504.19836`):

* `DaniMainkar.abPullbackMap`, `DaniMainkar.basicCohomology`, `DaniMainkar.basicBetti`.
* `DaniMainkar.lieIndepPoly`, `DaniMainkar.lieIndepNum`.
* `DaniMainkar.basicBetti_lower_bound_twoStep`.
-/

@[expose] public section

universe u

namespace DaniMainkar

open LieModule.Cohomology LieCohomology.Compute

section GeneralBasicCohomology

/-- Pullback of any cochain on the abelianization `L ⧸ [L, L]` is a Chevalley–Eilenberg cocycle
on `L`. -/
lemma abPullback_mem_ceCocycles (k : Type u) [Field k] (L : Type u)
    [LieRing L] [LieAlgebra k L]
    [LieRingModule L k] [LieModule k L k] [LieModule.IsTrivial L k] (p : ℕ)
    (α : cochain k (L ⧸ LieModule.lowerCentralSeries k L L 1) k p) :
    α.compLinearMap (LieIdeal.mkQ (LieModule.lowerCentralSeries k L L 1)).toLinearMap ∈
      ceCocycles k L k p := by
  let q := LieIdeal.mkQ (LieModule.lowerCentralSeries k L L 1)
  change ceDifferential k L k p (α.compLinearMap q.toLinearMap) = 0
  cases p with
  | zero => ext v; simp [ceDifferential_zero_apply, trivial_lie_zero]
  | succ m =>
    ext v; rw [ceDifferential_succ_apply_of_isTrivial]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hq0 : q ⁅v r.val.1, v r.val.2⁆ = 0 := by
      have hmem : ⁅v r.val.1, v r.val.2⁆ ∈ LieModule.lowerCentralSeries k L L 1 := by
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie trivial trivial
      exact (Submodule.Quotient.mk_eq_zero _).mpr hmem
    have hz : α (q ∘ Matrix.vecCons ⁅v r.val.1, v r.val.2⁆
        (removeTwo r.val.1 r.val.2 r.property v)) = 0 :=
      α.map_coord_zero 0 (by simp [hq0])
    change (-1 : ℤ) ^ _ • α (q ∘ Matrix.vecCons ⁅v r.val.1, v r.val.2⁆
      (removeTwo r.val.1 r.val.2 r.property v)) = 0
    rw [hz, smul_zero]

/-- Pullback linear map `Λ^p(L ⧸ [L, L])* →ₗ[k] H^p(L, k)` induced by the abelianization
quotient `L →ₗ⁅k⁆ L ⧸ [L, L]`. -/
def abPullbackMap (k : Type u) [Field k] (L : Type u)
    [LieRing L] [LieAlgebra k L]
    [LieRingModule L k] [LieModule k L k] [LieModule.IsTrivial L k] (p : ℕ) :
    cochain k (L ⧸ LieModule.lowerCentralSeries k L L 1) k p →ₗ[k] ceCohomologyQuot k L k p where
  toFun α := Submodule.Quotient.mk
    ⟨α.compLinearMap (LieIdeal.mkQ (LieModule.lowerCentralSeries k L L 1)).toLinearMap,
      abPullback_mem_ceCocycles k L p α⟩
  map_add' _ _ := by rw [← Submodule.Quotient.mk_add]; congr 1
  map_smul' _ _ := by rw [← Submodule.Quotient.mk_smul]; congr 1

/-- Basic cohomology submodule `H^p_basic(L) ⊆ H^p(L, k)` (AGGHK 2026b, `arXiv:2504.19836`). -/
def basicCohomology (k : Type u) [Field k] (L : Type u)
    [LieRing L] [LieAlgebra k L]
    [LieRingModule L k] [LieModule k L k] [LieModule.IsTrivial L k] (p : ℕ) :
    Submodule k (ceCohomologyQuot k L k p) :=
  LinearMap.range (abPullbackMap k L p)

/-- Dimension `b_p^{basic}(L) = dim_k H^p_basic(L)` of the `p`-th basic cohomology space. -/
noncomputable def basicBetti (k : Type u) [Field k] (L : Type u)
    [LieRing L] [LieAlgebra k L]
    [LieRingModule L k] [LieModule k L k] [LieModule.IsTrivial L k] (p : ℕ) : ℕ :=
  Module.finrank k (basicCohomology k L p)

/-- The independence polynomial `∑_{p=0}^{dim L} b_p^{basic}(L) x^p` of a finite-dimensional Lie
algebra (AGGHK 2026b). -/
noncomputable def lieIndepPoly (k : Type u) [Field k] (L : Type u)
    [LieRing L] [LieAlgebra k L]
    [LieRingModule L k] [LieModule k L k] [LieModule.IsTrivial L k] : Polynomial ℕ :=
  ∑ p ∈ Finset.range (Module.finrank k L + 1), Polynomial.monomial p (basicBetti k L p)

/-- The algebraic independence number `α(L) = deg(lieIndepPoly k L)`. -/
noncomputable def lieIndepNum (k : Type u) [Field k] (L : Type u)
    [LieRing L] [LieAlgebra k L]
    [LieRingModule L k] [LieModule k L k] [LieModule.IsTrivial L k] : ℕ :=
  (lieIndepPoly k L).natDegree

/-- Basic Betti numbers are bounded above by full Chevalley–Eilenberg Betti numbers. -/
theorem basicBetti_le_finrank_ceCohomology (k : Type u) [Field k] (L : Type u)
    [LieRing L] [LieAlgebra k L] [Module.Finite k L]
    [LieRingModule L k] [LieModule k L k] [LieModule.IsTrivial L k] (p : ℕ) :
    basicBetti k L p ≤ Module.finrank k (ceCohomology k L k p) := by
  have : Module.Finite k (cochain k L k p) := finite_cochain _
  rw [(ceCohomologyEquivQuotient k L k p).finrank_eq]
  exact Submodule.finrank_le _

/-- Evaluating the independence polynomial at `1` lower-bounds the total Betti number. -/
theorem lieIndepPoly_eval_one_le_totalBetti (k : Type u) [Field k] (L : Type u)
    [LieRing L] [LieAlgebra k L] [Module.Finite k L]
    [LieRingModule L k] [LieModule k L k] [LieModule.IsTrivial L k] :
    (lieIndepPoly k L).eval 1 ≤
      ∑ p ∈ Finset.range (Module.finrank k L + 1), Module.finrank k (ceCohomology k L k p) := by
  unfold lieIndepPoly
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, one_pow, mul_one]
  exact Finset.sum_le_sum fun p _ ↦ basicBetti_le_finrank_ceCohomology k L p

/-- In degree `0`, `b_0^{basic}(L) = 1`. -/
theorem basicBetti_zero (k : Type u) [Field k] (L : Type u)
    [LieRing L] [LieAlgebra k L] [Module.Finite k L]
    [LieRingModule L k] [LieModule k L k] [LieModule.IsTrivial L k] :
    basicBetti k L 0 = 1 := by
  have hle : basicBetti k L 0 ≤ 1 := by
    calc basicBetti k L 0 ≤ Module.finrank k (ceCohomology k L k 0) :=
          basicBetti_le_finrank_ceCohomology k L 0
      _ = 1 := finrank_ceCohomology_zero_eq_one k L
  have hne : abPullbackMap k L 0 (AlternatingMap.constOfIsEmpty k _ (Fin 0) 1) ≠ 0 := by
    intro hz
    change Submodule.Quotient.mk _ = 0 at hz
    have hm := (Submodule.Quotient.mk_eq_zero _).mp hz
    have hbot : (ceCoboundaries k L k 0).comap (ceCocycles k L k 0).subtype = ⊥ := by
      ext ⟨x, _⟩; simp [ceCoboundaries]
    rw [hbot, Submodule.mem_bot] at hm
    have := congrArg (fun f : cochain k L k 0 ↦ f Fin.elim0) (congrArg Subtype.val hm)
    exact one_ne_zero this
  have hpos : 0 < basicBetti k L 0 := by
    unfold basicBetti
    have : Module.Finite k (cochain k L k 0) := finite_cochain _
    have : Module.Finite k (ceCocycles k L k 0) := Submodule.finiteDimensional_of_le le_top
    have : Module.Finite k (ceCohomologyQuot k L k 0) :=
      Module.Finite.quotient _ _
    have : Module.Finite k (basicCohomology k L 0) := Submodule.finiteDimensional_of_le le_top
    have hmem : abPullbackMap k L 0 (AlternatingMap.constOfIsEmpty k _ (Fin 0) 1) ∈
        basicCohomology k L 0 := ⟨_, rfl⟩
    have hbot : basicCohomology k L 0 ≠ ⊥ := fun h ↦ hne (by rwa [h, Submodule.mem_bot] at hmem)
    exact Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hbot)
  omega

/-- Helper: splitting a `Finset (Fin m ⊕ Fin z)` cardinality into left and right parts. -/
private lemma card_filter_left_add_right {m z : ℕ} (S : Finset (Fin m ⊕ Fin z)) :
    (S.filter (fun x ↦ x.isLeft)).card + (S.filter (fun x ↦ x.isRight)).card = S.card := by
  have h := Finset.sum_filter_add_sum_filter_not S (fun x ↦ x.isLeft) (fun _ ↦ (1 : ℕ))
  have hnot : S.filter (fun x ↦ ¬x.isLeft) = S.filter (fun x ↦ x.isRight) := by
    ext x; cases x <;> simp
  rw [hnot] at h
  simpa [Finset.sum_const, smul_eq_mul] using h

/-- Helper: splitting `S.sum twoStepWt` into left and right counts. -/
private lemma sum_twoStepWt_split {m z : ℕ} (S : Finset (Fin m ⊕ Fin z)) :
    S.sum twoStepWt = (S.filter (fun x ↦ x.isLeft)).card +
      2 * (S.filter (fun x ↦ x.isRight)).card := by
  have h := Finset.sum_filter_add_sum_filter_not S (fun x ↦ x.isLeft) twoStepWt
  have hnot : S.filter (fun x ↦ ¬x.isLeft) = S.filter (fun x ↦ x.isRight) := by
    ext x; cases x <;> simp
  rw [hnot] at h; rw [← h]
  congr 1
  · rw [Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun x hx ↦ by cases x <;> simp [twoStepWt] at hx ⊢
  · rw [Finset.card_eq_sum_ones, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx ↦ by cases x <;> simp [twoStepWt] at hx ⊢

/-- Helper: in weight `p` and degree `p`, every basis subset uses only `Sum.inl` elements, so
its cardinality is `C(m, p)`. -/
private lemma card_wt_eq_deg {m z p : ℕ} :
    Fintype.card { S : { s : Finset (Fin m ⊕ Fin z) // s.card = p } //
      S.val.sum twoStepWt = p } = Nat.choose m p := by
  have hall_inl : ∀ S : Finset (Fin m ⊕ Fin z), S.sum twoStepWt = S.card →
      ∀ x ∈ S, x.isLeft = true := fun S hsum x hx ↦ by
    cases x with
    | inl _ => rfl
    | inr r =>
      exfalso
      have hsp := sum_twoStepWt_split S
      have hcs := card_filter_left_add_right S
      have hpos : 0 < (S.filter (fun y ↦ y.isRight)).card :=
        Finset.card_pos.mpr ⟨Sum.inr r, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
      omega
  have hc : Nat.choose m p = (Finset.univ.powersetCard p : Finset (Finset (Fin m))).card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hc, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun ⟨S, hwt⟩ ↦
        ⟨S.val.biUnion fun x ↦ match x with | Sum.inl v => {v} | Sum.inr _ => ∅, by
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          have hcard_eq : (S.val.biUnion fun x ↦
              match x with | Sum.inl v => ({v} : Finset (Fin m)) | Sum.inr _ => ∅).card =
              S.val.card := by
            refine Finset.card_bij (fun v _ ↦ Sum.inl v) ?_ ?_ ?_
            · intro v hv
              obtain ⟨x, hx, hvx⟩ := Finset.mem_biUnion.mp hv
              cases x with
              | inl u => have := Finset.mem_singleton.mp hvx; subst this; exact hx
              | inr _ => simp at hvx
            · intro _ _ _ _ h; exact Sum.inl.inj h
            · intro x hx
              have hl := hall_inl S.val (hwt.trans S.property.symm) x hx
              cases x with
              | inl v => exact ⟨v, Finset.mem_biUnion.mpr ⟨Sum.inl v, hx, by simp⟩, rfl⟩
              | inr _ => simp at hl
          rw [hcard_eq, S.property]⟩
      invFun := fun ⟨T, hT⟩ ↦
        ⟨⟨T.image Sum.inl, by
          rw [Finset.card_image_of_injective _ Sum.inl_injective,
            (Finset.mem_powersetCard.mp hT).2]⟩, by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
          simp [twoStepWt, (Finset.mem_powersetCard.mp hT).2]⟩
      left_inv := fun ⟨S, hwt⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext; ext x
        simp only [Finset.mem_image, Finset.mem_biUnion]
        constructor
        · rintro ⟨v, ⟨y, hy, hvy⟩, rfl⟩
          cases y with
          | inl u => rw [Finset.mem_singleton.mp hvy]; exact hy
          | inr _ => simp at hvy
        · intro hx
          have hl := hall_inl S.val (hwt.trans S.property.symm) x hx
          cases x with
          | inl v => exact ⟨v, ⟨Sum.inl v, hx, by simp⟩, rfl⟩
          | inr _ => simp at hl
      right_inv := fun ⟨T, _⟩ ↦ by
        apply Subtype.ext; ext v
        simp only [Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨x, ⟨u, hu, rfl⟩, hv⟩; rwa [Finset.mem_singleton.mp hv]
        · intro hv; exact ⟨Sum.inl v, ⟨v, hv, rfl⟩, by simp⟩ }

/-- Helper: extract the `Fin z` index from a right summand. -/
private def getRight {m z : ℕ} : (x : Fin m ⊕ Fin z) → x.isRight = true → Fin z
  | Sum.inr j, _ => j

private lemma inr_getRight {m z : ℕ} (x : Fin m ⊕ Fin z) (hx : x.isRight = true) :
    Sum.inr (getRight x hx) = x := by
  cases x <;> simp [getRight] at hx ⊢

/-- Helper: in weight `q + 2` and degree `q + 1`, every basis subset consists of one
`Sum.inr` element and `q` `Sum.inl` elements, so its cardinality is `z * C(m, q)`. -/
private lemma card_wt_eq_deg_succ {m z q : ℕ} :
    Fintype.card { S : { s : Finset (Fin m ⊕ Fin z) // s.card = q + 1 } //
      S.val.sum twoStepWt = q + 2 } = z * Nat.choose m q := by
  have hcnt_of : ∀ S : { s : Finset (Fin m ⊕ Fin z) // s.card = q + 1 },
      S.val.sum twoStepWt = q + 2 → (S.val.filter (fun x ↦ x.isRight)).card = 1 := fun S hwt ↦ by
    have hsp := sum_twoStepWt_split S.val
    have hcs := card_filter_left_add_right S.val
    rw [S.property] at hcs; omega
  let e : { S : { s : Finset (Fin m ⊕ Fin z) // s.card = q + 1 } //
      S.val.sum twoStepWt = q + 2 } ≃
      (Fin z × { T : Finset (Fin m) // T.card = q }) :=
    { toFun := fun ⟨S, hwt⟩ ↦
        have hcnt := hcnt_of S hwt
        let rElem : Fin m ⊕ Fin z := (Finset.card_eq_one.mp hcnt).choose
        have hr_eq : S.val.filter (fun x ↦ x.isRight) = {rElem} :=
          (Finset.card_eq_one.mp hcnt).choose_spec
        have hr_mem : rElem ∈ S.val.filter (fun x ↦ x.isRight) := by rw [hr_eq]; simp
        have hr_R : rElem.isRight = true := (Finset.mem_filter.mp hr_mem).2
        let r : Fin z := getRight rElem hr_R
        let T : Finset (Fin m) :=
          S.val.biUnion fun x ↦ match x with | Sum.inl v => {v} | Sum.inr _ => ∅
        have hT_card : T.card = q := by
          have hL : (S.val.filter (fun x ↦ x.isLeft)).card = q := by
            have hcs := card_filter_left_add_right S.val
            rw [hcnt, S.property] at hcs; omega
          rw [← hL]
          refine Finset.card_bij (fun v _ ↦ Sum.inl v) ?_ ?_ ?_
          · intro v hv
            obtain ⟨x, hx, hvx⟩ := Finset.mem_biUnion.mp hv
            cases x with
            | inl u => rw [Finset.mem_singleton.mp hvx]; exact Finset.mem_filter.mpr ⟨hx, rfl⟩
            | inr _ => simp at hvx
          · intro _ _ _ _ h; exact Sum.inl.inj h
          · intro x hx
            obtain ⟨hxS, hxl⟩ := Finset.mem_filter.mp hx
            cases x with
            | inl v => exact ⟨v, Finset.mem_biUnion.mpr ⟨Sum.inl v, hxS, by simp⟩, rfl⟩
            | inr _ => simp at hxl
        (r, ⟨T, hT_card⟩)
      invFun := fun ⟨r, ⟨T, hT⟩⟩ ↦
        ⟨⟨insert (Sum.inr r) (T.image Sum.inl), by
          rw [Finset.card_insert_of_notMem (by simp),
            Finset.card_image_of_injective _ Sum.inl_injective, hT]⟩, by
          rw [Finset.sum_insert (by simp),
            Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
          simp [twoStepWt, hT]; omega⟩
      left_inv := fun ⟨S, hwt⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext; dsimp only
        have hcnt := hcnt_of S hwt
        set rElem := (Finset.card_eq_one.mp hcnt).choose
        have hr_eq : S.val.filter (fun x ↦ x.isRight) = {rElem} :=
          (Finset.card_eq_one.mp hcnt).choose_spec
        have hr_mem : rElem ∈ S.val.filter (fun x ↦ x.isRight) := by rw [hr_eq]; simp
        have hr_R : rElem.isRight = true := (Finset.mem_filter.mp hr_mem).2
        have hgr : (Sum.inr (getRight rElem hr_R) : Fin m ⊕ Fin z) = rElem :=
          inr_getRight rElem hr_R
        ext x
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_biUnion]
        constructor
        · rintro (hx | ⟨v, ⟨y, hy, hvy⟩, rfl⟩)
          · rw [hx, hgr]; exact (Finset.mem_filter.mp hr_mem).1
          · cases y with
            | inl u => rw [Finset.mem_singleton.mp hvy]; exact hy
            | inr _ => simp at hvy
        · intro hx
          cases x with
          | inl v => exact Or.inr ⟨v, ⟨Sum.inl v, hx, by simp⟩, rfl⟩
          | inr j =>
            left
            have h1 : (Sum.inr j : Fin m ⊕ Fin z) ∈ S.val.filter (fun y ↦ y.isRight) :=
              Finset.mem_filter.mpr ⟨hx, rfl⟩
            rw [hr_eq, Finset.mem_singleton] at h1
            exact h1.trans hgr.symm
      right_inv := fun ⟨r, ⟨T, _⟩⟩ ↦ by
        apply Prod.ext
        · dsimp only
          have hfilt : (insert (Sum.inr r : Fin m ⊕ Fin z)
              (T.image (Sum.inl : Fin m → Fin m ⊕ Fin z))).filter
              (fun x ↦ x.isRight) = {Sum.inr r} := by
            ext x; cases x <;> simp
          have hmem : ∀ (a : Fin m ⊕ Fin z) (ha : a.isRight = true),
              (insert (Sum.inr r : Fin m ⊕ Fin z)
                (T.image (Sum.inl : Fin m → Fin m ⊕ Fin z))).filter
                (fun x ↦ x.isRight) = {a} → getRight a ha = r := fun a ha hEq ↦ by
            have := Finset.singleton_injective (hEq.symm.trans hfilt)
            exact Sum.inr.inj ((inr_getRight a ha).trans this)
          exact hmem _ _ (Finset.card_eq_one.mp (by rw [hfilt]; simp)).choose_spec
        · apply Subtype.ext; ext v
          simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image]
          constructor
          · rintro ⟨x, rfl | ⟨u, hu, rfl⟩, hv⟩
            · simp at hv
            · rwa [Finset.mem_singleton.mp hv]
          · intro hv; exact ⟨Sum.inl v, Or.inr ⟨v, hv, rfl⟩, by simp⟩ }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]
  congr 1
  rw [Fintype.card_subtype]
  have : Finset.univ.filter (fun T : Finset (Fin m) ↦ T.card = q) =
      Finset.univ.powersetCard q := by ext T; simp [Finset.mem_powersetCard]
  rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Helper: weight-sum of `orderEmbOfFin` equals `S.sum twoStepWt`. -/
private lemma sum_twoStepWt_orderEmb {m z p : ℕ}
    (S : { s : Finset (Fin m ⊕ Fin z) // s.card = p }) :
    let _ := finSumLinOrd m z
    ∑ j : Fin p, twoStepWt (S.val.orderEmbOfFin S.property j) = S.val.sum twoStepWt := by
  let _ := finSumLinOrd m z
  dsimp only
  rw [← Finset.sum_image (fun a _ c _ h ↦ (S.val.orderEmbOfFin S.property).injective h)]
  congr 1; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  change x ∈ Set.range (S.val.orderEmbOfFin S.property) ↔ x ∈ S.val
  rw [Finset.range_orderEmbOfFin]; rfl

/-- Helper: pullback of `Λ^p(L ⧸ [L, L])*` equals the pure weight-`p` cochain space
`twoStepWeightCochain b p p`. -/
private lemma twoStep_abPullback_eq_weightCochain {k : Type u} [Field k] {L : Type u}
    [LieRing L] [LieAlgebra k L] {m z p : ℕ}
    (V : Submodule k L)
    (hVZ : IsCompl (LieModule.lowerCentralSeries k L L 1).toSubmodule V)
    (bV : Module.Basis (Fin m) k V)
    (bZ : Module.Basis (Fin z) k (LieModule.lowerCentralSeries k L L 1).toSubmodule) :
    let Z := (LieModule.lowerCentralSeries k L L 1).toSubmodule
    let eVZ : (V × Z) ≃ₗ[k] L := Submodule.prodEquivOfIsCompl V Z hVZ.symm
    let b : Module.Basis (Fin m ⊕ Fin z) k L := (bV.prod bZ).map eVZ
    let qHom := (LieIdeal.mkQ (LieModule.lowerCentralSeries k L L 1)).toLinearMap
    (∀ α : cochain k (L ⧸ LieModule.lowerCentralSeries k L L 1) k p,
      α.compLinearMap qHom ∈ twoStepWeightCochain b p p) ∧
    (∀ γ ∈ twoStepWeightCochain b p p,
      ∃ α : cochain k (L ⧸ LieModule.lowerCentralSeries k L L 1) k p,
        α.compLinearMap qHom = γ) := by
  let _ := finSumLinOrd m z
  intro Z eVZ b qHom
  have hb_inl : ∀ i : Fin m, b (Sum.inl i) = (bV i : L) := fun i ↦ by
    rw [Module.Basis.map_apply]
    simp only [Module.Basis.prod_apply, Function.comp_apply, Sum.elim_inl, LinearMap.inl_apply]
    exact add_zero _
  have hb_inr : ∀ r : Fin z, b (Sum.inr r) = (bZ r : L) := fun r ↦ by
    rw [Module.Basis.map_apply]
    simp only [Module.Basis.prod_apply, Function.comp_apply, Sum.elim_inr, LinearMap.inr_apply]
    exact zero_add _
  have hq_inr : ∀ r : Fin z, qHom (b (Sum.inr r)) = 0 := fun r ↦ by
    rw [hb_inr]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (bZ r).property
  refine ⟨fun α f hf ↦ ?_, fun γ hγ ↦ ?_⟩
  · by_cases hR : ∃ j : Fin p, ∃ r : Fin z, f j = Sum.inr r
    · obtain ⟨j, r, hj⟩ := hR
      exact α.map_coord_zero j (by simp only [Function.comp_apply, hj, hq_inr])
    · exfalso; apply hf
      have h1 : ∀ j : Fin p, twoStepWt (f j) = 1 := fun j ↦ by
        cases h : f j with
        | inl _ => rfl
        | inr r => exact (hR ⟨j, r, h⟩).elim
      calc ∑ j : Fin p, twoStepWt (f j)
          = ∑ _j : Fin p, 1 := Finset.sum_congr rfl fun j _ ↦ h1 j
        _ = p := by simp
  · let sec : (L ⧸ LieModule.lowerCentralSeries k L L 1) →ₗ[k] L :=
      Z.liftQ (eVZ.toLinearMap.comp ((LinearMap.inl k V Z).comp
        ((LinearMap.fst k V Z).comp eVZ.symm.toLinearMap))) fun x hx ↦ by
        have hx' : eVZ (0, ⟨x, hx⟩) = x := zero_add x
        rw [LinearMap.mem_ker, ← hx']
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.symm_apply_apply, LinearMap.fst_apply, map_zero]
    refine ⟨γ.compLinearMap sec, cochain_eq_of_eq_on_twoStepBasis b fun S ↦ ?_⟩
    by_cases hwt : S.val.sum twoStepWt = p
    · change γ (sec ∘ qHom ∘ b ∘ S.val.orderEmbOfFin S.property) =
        γ (b ∘ S.val.orderEmbOfFin S.property)
      congr 1; funext j
      have hmem := S.val.orderEmbOfFin_mem S.property j
      cases h : S.val.orderEmbOfFin S.property j with
      | inl i =>
        have hv : eVZ (bV i, 0) = (bV i : L) := add_zero _
        simp only [Function.comp_apply, h]
        rw [hb_inl]
        change (eVZ.toLinearMap.comp ((LinearMap.inl k V Z).comp
          ((LinearMap.fst k V Z).comp eVZ.symm.toLinearMap))) (bV i : L) = (bV i : L)
        rw [← hv]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.symm_apply_apply, LinearMap.fst_apply, LinearMap.inl_apply]
      | inr r =>
        exfalso
        have hsp := sum_twoStepWt_split S.val
        have hcs := card_filter_left_add_right S.val
        have hpos : 0 < (S.val.filter (fun y ↦ y.isRight)).card :=
          Finset.card_pos.mpr ⟨Sum.inr r, Finset.mem_filter.mpr ⟨h ▸ hmem, rfl⟩⟩
        rw [S.property] at hcs; omega
    · have hne : ∑ j : Fin p, twoStepWt (S.val.orderEmbOfFin S.property j) ≠ p := by
        rwa [sum_twoStepWt_orderEmb S]
      rw [hγ _ hne]
      have hex : ∃ j : Fin p, ∃ r : Fin z, S.val.orderEmbOfFin S.property j = Sum.inr r := by
        by_contra hno; push Not at hno; apply hne
        have h1 : ∀ j : Fin p, twoStepWt (S.val.orderEmbOfFin S.property j) = 1 := fun j ↦ by
          cases h : S.val.orderEmbOfFin S.property j with
          | inl _ => rfl
          | inr r => exact (hno j r h).elim
        calc ∑ j : Fin p, twoStepWt (S.val.orderEmbOfFin S.property j)
            = ∑ _j : Fin p, 1 := Finset.sum_congr rfl fun j _ ↦ h1 j
          _ = p := by simp
      obtain ⟨j, r, hj⟩ := hex
      exact (γ.compLinearMap sec).map_coord_zero j
        (by simp only [Function.comp_apply, hj, hq_inr])

/-- Helper: in degree `q + 2`, any pure weight-`(q + 2)` cocycle that is a coboundary is the
differential of a homogeneous weight-`(q + 2)` cochain of degree `q + 1`. -/
private lemma twoStep_weight_ker_le_range {k : Type u} [Field k] {L : Type u}
    [LieRing L] [LieAlgebra k L]
    [LieRingModule L k] [LieModule k L k] [LieModule.IsTrivial L k]
    {m z q : ℕ} (b : Module.Basis (Fin m ⊕ Fin z) k L)
    (hcomm_b : ∀ i₁ i₂ : Fin m, ∀ a : Fin m,
      b.repr ⁅b (Sum.inl i₁), b (Sum.inl i₂)⁆ (Sum.inl a) = 0)
    (hcent_b : ∀ j : Fin z, ∀ x : L, ⁅b (Sum.inr j), x⁆ = 0)
    {α : cochain k L k (q + 2)}
    (hα : α ∈ twoStepWeightCochain b (q + 2) (q + 2))
    (hcob : α ∈ ceCoboundaries k L k (q + 2)) :
    ∃ δ : twoStepWeightCochain b (q + 1) (q + 2), ceDifferential k L k (q + 1) δ.val = α := by
  let _ := finSumLinOrd m z
  obtain ⟨γ, hγ⟩ := hcob
  refine ⟨twoStepWtProj b (q + 1) (q + 2) γ, ?_⟩
  have hdecomp := twoStepWtProj_sum_eq_self b (q + 1) γ
  have hwt_d : ∀ w : ℕ, ceDifferential k L k (q + 1) (twoStepWtProj b (q + 1) w γ).val ∈
      twoStepWeightCochain b (q + 2) w := fun w ↦
    ceDifferential_mem_twoStepWeightCochain b hcomm_b hcent_b (q + 1) w
      (twoStepWtProj b (q + 1) w γ).property
  refine cochain_eq_of_eq_on_twoStepBasis b fun T ↦ ?_
  by_cases hT : T.val.sum twoStepWt = q + 2
  · have heq := congrArg (fun f : cochain k L k (q + 2) ↦
      f (b ∘ T.val.orderEmbOfFin T.property)) (hγ.symm.trans (by rw [← hdecomp, map_sum]))
    have hsum_eval : ∀ (t : Finset ℕ),
        (∑ w ∈ t, ceDifferential k L k (q + 1) (twoStepWtProj b (q + 1) w γ).val)
          (b ∘ T.val.orderEmbOfFin T.property) =
        ∑ w ∈ t, (ceDifferential k L k (q + 1) (twoStepWtProj b (q + 1) w γ).val)
          (b ∘ T.val.orderEmbOfFin T.property) := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
    rw [hsum_eval, Finset.sum_eq_single (q + 2)] at heq
    · exact heq.symm
    · intro w _ hne
      refine hwt_d w _ ?_
      rw [sum_twoStepWt_orderEmb T, hT]; exact hne.symm
    · intro hnot
      exfalso; apply hnot; rw [Finset.mem_range]
      have hsum_le : T.val.sum twoStepWt ≤ m + 2 * z :=
        (Finset.sum_le_sum_of_subset (Finset.subset_univ T.val)).trans (by
          rw [Fintype.sum_sum_type]; simp [twoStepWt, mul_comm])
      omega
  · have hne : ∑ j : Fin (q + 2), twoStepWt (T.val.orderEmbOfFin T.property j) ≠ q + 2 := by
      rwa [sum_twoStepWt_orderEmb T]
    rw [hwt_d (q + 2) _ hne, hα _ hne]

/-- Computable lower bound for the basic Betti numbers of any finite-dimensional 2-step nilpotent
Lie algebra `L` over any field `k` (AGGHK 2026b, `arXiv:2504.19836`):
`C(m, p) ≤ b_p^{basic}(L) + (if p < 2 then 0 else z * C(m, p - 2))`, where
`m = dim(L ⧸ [L, L])` and `z = dim([L, L])`. -/
theorem basicBetti_lower_bound_twoStep (k : Type u) [Field k] (L : Type u)
    [LieRing L] [LieAlgebra k L] [Module.Finite k L]
    [LieRingModule L k] [LieModule k L k] [LieModule.IsTrivial L k]
    (h2step : LieModule.lowerCentralSeries k L L 2 = ⊥) (p : ℕ) :
    let Z := (LieModule.lowerCentralSeries k L L 1).toSubmodule
    let m := Module.finrank k L - Module.finrank k Z
    let z := Module.finrank k Z
    Nat.choose m p ≤ basicBetti k L p + if p < 2 then 0 else z * Nat.choose m (p - 2) := by
  classical
  intro Z m z
  obtain ⟨V, hVZ⟩ := Submodule.exists_isCompl Z
  have hdim_sum : Module.finrank k V + z = Module.finrank k L :=
    Submodule.finrank_add_eq_of_isCompl hVZ.symm
  have hVm : Module.finrank k V = m := by omega
  let eVZ : (V × Z) ≃ₗ[k] L := Submodule.prodEquivOfIsCompl V Z hVZ.symm
  let bV := (Module.finBasis k V).reindex (finCongr hVm)
  let bZ := Module.finBasis k Z
  let bSum : Module.Basis (Fin m ⊕ Fin z) k (V × Z) := bV.prod bZ
  let b : Module.Basis (Fin m ⊕ Fin z) k L := bSum.map eVZ
  have hcomm_b : ∀ i₁ i₂ : Fin m, ∀ a : Fin m,
      b.repr ⁅b (Sum.inl i₁), b (Sum.inl i₂)⁆ (Sum.inl a) = 0 := fun i₁ i₂ a ↦ by
    have hmem : ⁅b (Sum.inl i₁), b (Sum.inl i₂)⁆ ∈ Z := by
      change ⁅b (Sum.inl i₁), b (Sum.inl i₂)⁆ ∈ LieModule.lowerCentralSeries k L L 1
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie trivial trivial
    have hrep : b.repr ⁅b (Sum.inl i₁), b (Sum.inl i₂)⁆ =
        bSum.repr (0, ⟨⁅b (Sum.inl i₁), b (Sum.inl i₂)⁆, hmem⟩) := by
      rw [Module.Basis.map_repr, LinearEquiv.trans_apply]
      congr 1; apply eVZ.injective
      rw [eVZ.apply_symm_apply]; exact (zero_add _).symm
    rw [hrep]; simp [bSum]
  have hcent_b : ∀ j : Fin z, ∀ x : L, ⁅b (Sum.inr j), x⁆ = 0 := fun j x ↦ by
    have hmem : b (Sum.inr j) ∈ LieModule.lowerCentralSeries k L L 1 := by
      have hsub : b (Sum.inr j) = (bZ j : L) := by
        rw [Module.Basis.map_apply]
        simp only [bSum, Module.Basis.prod_apply, Function.comp_apply, Sum.elim_inr,
          LinearMap.inr_apply]
        exact zero_add _
      rw [hsub]; exact (bZ j).property
    have h0 : ⁅x, b (Sum.inr j)⁆ ∈ LieModule.lowerCentralSeries k L L 2 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie trivial hmem
    rw [h2step] at h0
    change ⁅x, b (Sum.inr j)⁆ = 0 at h0
    rw [← lie_skew, h0, neg_zero]
  obtain ⟨hpull_mem, hpull_surj⟩ := twoStep_abPullback_eq_weightCochain (p := p) V hVZ bV bZ
  let B := twoStepWeightCochain b p p
  let qHom := (LieIdeal.mkQ (LieModule.lowerCentralSeries k L L 1)).toLinearMap
  have hB_le_cyc : ∀ α ∈ B, α ∈ ceCocycles k L k p := fun α hα ↦ by
    obtain ⟨β, hβ⟩ := hpull_surj α hα
    rw [← hβ]; exact abPullback_mem_ceCocycles k L p β
  let πB : B →ₗ[k] ceCohomologyQuot k L k p :=
    { toFun := fun α ↦ Submodule.Quotient.mk ⟨α.val, hB_le_cyc α.val α.property⟩
      map_add' := fun _ _ ↦ by rw [← Submodule.Quotient.mk_add]; congr 1
      map_smul' := fun _ _ ↦ by rw [← Submodule.Quotient.mk_smul]; congr 1 }
  have hrange_eq : LinearMap.range πB = basicCohomology k L p := by
    ext x; constructor
    · rintro ⟨⟨α, hα⟩, rfl⟩
      obtain ⟨β, hβ⟩ := hpull_surj α hα
      exact ⟨β, by
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        congr 1; exact Subtype.ext hβ⟩
    · rintro ⟨β, rfl⟩
      exact ⟨⟨β.compLinearMap qHom, hpull_mem β⟩, rfl⟩
  let eB := twoStepWeightEquiv b p p
  let fPi := πB.comp eB.symm.toLinearMap
  have hrn : Module.finrank k (LinearMap.range fPi) + Module.finrank k (LinearMap.ker fPi) =
      Module.finrank k
        ({ S : { s : Finset (Fin m ⊕ Fin z) // s.card = p } //
          S.val.sum twoStepWt = p } → k) :=
    LinearMap.finrank_range_add_finrank_ker fPi
  have hrg : Module.finrank k (LinearMap.range fPi) = basicBetti k L p := by
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr eB.symm.surjective),
      hrange_eq]; rfl
  have hdB : Module.finrank k
      ({ S : { s : Finset (Fin m ⊕ Fin z) // s.card = p } //
        S.val.sum twoStepWt = p } → k) = Nat.choose m p := by
    rw [Module.finrank_pi k, card_wt_eq_deg]
  rw [hrg, hdB] at hrn
  have hker_le : Module.finrank k (LinearMap.ker fPi) ≤
      if p < 2 then 0 else z * Nat.choose m (p - 2) := by
    by_cases hp2 : p < 2
    · rw [ite_eq_left hp2]
      have hcob_zero : ∀ α : cochain k L k p, α ∈ ceCoboundaries k L k p → α = 0 := by
        intro α hα
        rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
        · exact hα
        · obtain ⟨γ, rfl⟩ := hα
          ext v; simp [ceDifferential_zero_apply, trivial_lie_zero]
      have hbot : LinearMap.ker fPi = ⊥ := by
        ext y; simp only [LinearMap.mem_ker, Submodule.mem_bot]
        constructor
        · intro h0
          have hm := (Submodule.Quotient.mk_eq_zero _).mp h0
          have h0' : (eB.symm y).val = 0 := hcob_zero _ hm
          change y = 0
          rw [← eB.apply_symm_apply y]
          have : eB.symm y = 0 := Subtype.ext h0'
          rw [this, map_zero]
        · intro h0; subst h0; exact map_zero fPi
      rw [hbot, finrank_bot]
    · rw [ite_eq_right hp2]
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
      let eSrc := twoStepWeightEquiv b (q + 1) (q + 2)
      let dSrc : twoStepWeightCochain b (q + 1) (q + 2) →ₗ[k] B :=
        { toFun := fun γ ↦ ⟨ceDifferential k L k (q + 1) γ.val,
            ceDifferential_mem_twoStepWeightCochain b hcomm_b hcent_b (q + 1) (q + 2) γ.property⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun r _ ↦ Subtype.ext (map_smul _ r _) }
      let fSrc := eB.toLinearMap.comp (dSrc.comp eSrc.symm.toLinearMap)
      have hker_sub : LinearMap.ker fPi ≤ LinearMap.range fSrc := by
        intro y hy
        have hcob := (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hy)
        obtain ⟨δ, hδ⟩ := twoStep_weight_ker_le_range b hcomm_b hcent_b (eB.symm y).property hcob
        refine ⟨eSrc δ, ?_⟩
        simp only [fSrc, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.symm_apply_apply]
        have : dSrc δ = eB.symm y := Subtype.ext hδ
        rw [this, eB.apply_symm_apply]
      have hle_src : Module.finrank k (LinearMap.range fSrc) ≤
          Module.finrank k
            ({ S : { s : Finset (Fin m ⊕ Fin z) // s.card = q + 1 } //
              S.val.sum twoStepWt = q + 2 } → k) := by
        have := LinearMap.finrank_range_add_finrank_ker fSrc; omega
      have hmono : Module.finrank k (LinearMap.ker fPi) ≤ Module.finrank k (LinearMap.range fSrc) :=
        Submodule.finrank_mono hker_sub
      have hdim_src : Module.finrank k
          ({ S : { s : Finset (Fin m ⊕ Fin z) // s.card = q + 1 } //
            S.val.sum twoStepWt = q + 2 } → k) = z * Nat.choose m q := by
        rw [Module.finrank_pi k, card_wt_eq_deg_succ]
      simp only [Nat.add_sub_cancel]; omega
  omega

end GeneralBasicCohomology

end DaniMainkar
