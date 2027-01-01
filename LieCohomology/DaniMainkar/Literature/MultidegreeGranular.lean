/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Literature.StarBool
public import LieCohomology.DaniMainkar.Grading

/-!
# `ℕ^V`-multidegree decomposition and granularity (Hanlon–Moon–Park 2026)

Formalizes the `ℕ^V`-multidegree (fine weight) decomposition of Chevalley–Eilenberg cohomology
of Dani–Mainkar Lie algebras and the granularity property from Hanlon, Moon, and Park
(*Cohomology of nilpotent Lie algebras associated to graphs*, `arXiv:2612.37901v1`, Dec. 22, 2026):

* `DaniMainkar.Literature.genMultideg`, `DaniMainkar.Literature.setMultideg`: `ℕ^V`-weights on
  generators and subsets.
* `DaniMainkar.Literature.multidegCochain`,
  `DaniMainkar.Literature.ceDifferential_mem_multidegCochain`.
* `DaniMainkar.Literature.multidegBetti`: dimension of the weight-`μ` cohomology
  `H^{p, μ}(L(G), k)`.
* `DaniMainkar.Literature.multidegBetti_eq_block_sub_rank`: block rank formula in any reindexed
  basis.
* `DaniMainkar.Literature.bettiNumber_eq_sum_multideg`: `b_p(G) = ∑_μ b_p^μ(G)`.
* `DaniMainkar.Literature.IsGranular`: every weight `μ` has nonzero cohomology in at most one
  degree.

Star-graph granularity (`DaniMainkar.Literature.isGranular_starGraph`) lives in
`LieCohomology.DaniMainkar.Literature.MultidegreeStar`.
Note: Hanlon–Moon–Park's spider and path granularity theorems are deferred as follow-up work.
-/

@[expose] public section

universe u

namespace DaniMainkar.Literature

open LieModule.Cohomology LieCohomology.Compute

section MultidegreeDefs

variable {V : Type u} [LinearOrder V] (G : SimpleGraph V)

/-- The `ℕ^V`-multidegree of a canonical generator `x : V ⊕ OrderedEdge G`. -/
noncomputable def genMultideg : V ⊕ OrderedEdge G → V →₀ ℕ
  | Sum.inl v => Finsupp.single v 1
  | Sum.inr e => Finsupp.single e.val.1 1 + Finsupp.single e.val.2 1

/-- Total `ℕ^V`-multidegree of a finite subset of generators. -/
noncomputable def setMultideg (S : Finset (V ⊕ OrderedEdge G)) : V →₀ ℕ :=
  ∑ x ∈ S, genMultideg G x

/-- `genMultideg` of an edge equals the sum of `genMultideg` of its endpoints. -/
lemma genMultideg_inr_eq (e : OrderedEdge G) :
    genMultideg G (Sum.inr e) =
      genMultideg G (Sum.inl e.val.1) + genMultideg G (Sum.inl e.val.2) :=
  rfl

/-- `bracket` preserves `genMultideg`: any nonzero coordinate of `⁅basis i, basis j⁆` has the
same multidegree as `i` plus `j`. -/
lemma genMultideg_eq_add_of_repr_bracket_ne_zero (k : Type u) [Field k] [Fintype V]
    {i j l : V ⊕ OrderedEdge G}
    (h : (basis k G).repr ⁅basis k G i, basis k G j⁆ l ≠ 0) :
    genMultideg G l = genMultideg G i + genMultideg G j := by
  classical
  cases i with
  | inr e => simp [basis_inr] at h
  | inl a =>
    cases j with
    | inr e => simp [basis_inr] at h
    | inl b =>
      rw [basis_inl, basis_inl, bracket_vertGen] at h
      split_ifs at h with h1 h2
      · cases l with
        | inl v => simp [basis_repr_inl] at h
        | inr e =>
          simp only [basis_repr_inr, edgeGen_edge, Pi.single_apply, ne_eq, ite_eq_right_iff,
            one_ne_zero, imp_false, not_not] at h
          subst h; rfl
      · cases l with
        | inl v => simp [basis_repr_inl] at h
        | inr e =>
          simp only [basis_repr_inr, neg_edge, edgeGen_edge, Pi.neg_apply, Pi.single_apply,
            neg_eq_zero, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
          subst h; rw [genMultideg_inr_eq, add_comm]
      · simp at h

variable (k : Type u) [Field k] {V : Type u} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V)

/-- Subspace of `p`-cochains on `DaniMainkar k G` homogeneous of multidegree `μ : V →₀ ℕ`. -/
def multidegCochain (μ : V →₀ ℕ) (p : ℕ) :
    Submodule k (cochain k (DaniMainkar k G) (TrivialLieModule k (DaniMainkar k G) k) p) where
  carrier := { α | ∀ v : Fin p → V ⊕ OrderedEdge G,
    (∑ i, genMultideg G (v i)) ≠ μ → α (fun i ↦ basis k G (v i)) = 0 }
  add_mem' ha hb v hne := by
    rw [add_apply, ha v hne, hb v hne, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' _ _ ha v hne := by
    rw [smul_apply, ha v hne, smul_zero]

/-- For any reindexed basis `b = (basis k G).reindex e.symm`, a cochain lies in
`multidegCochain k G μ p` iff its `cochainBasis b p` coordinates vanish outside weight `μ`. -/
lemma mem_multidegCochain_iff_reindex
    {I : Type u} [Fintype I] [LinearOrder I] (e : I ≃ V ⊕ OrderedEdge G) (μ : V →₀ ℕ) (p : ℕ)
    (α : cochain k (DaniMainkar k G) (TrivialLieModule k (DaniMainkar k G) k) p) :
    α ∈ multidegCochain k G μ p ↔
      ∀ S : CochainIdx I p, setMultideg G (S.val.image e) ≠ μ →
        (cochainBasis ((basis k G).reindex e.symm) p).repr α S = 0 := by
  let b := (basis k G).reindex e.symm
  have hb_eq : ∀ i : I, b i = basis k G (e i) := fun i ↦ by simp [b]
  constructor
  · intro hα S hne
    rw [cochainBasis_repr]
    have hsum : (∑ i : Fin p, genMultideg G (e (S.val.orderEmbOfFin S.property i))) =
        setMultideg G (S.val.image e) := by
      unfold setMultideg
      rw [← Finset.sum_image (f := genMultideg G)
        (g := fun i ↦ e (S.val.orderEmbOfFin S.property i))
        (fun _ _ _ _ h ↦ (S.val.orderEmbOfFin S.property).injective (e.injective h))]
      congr 1; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨_, Finset.orderEmbOfFin_mem S.val S.property i, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨i, hi⟩ := (Finset.range_orderEmbOfFin S.val S.property ▸ hy :
          y ∈ Set.range (S.val.orderEmbOfFin S.property))
        exact ⟨i, congrArg e hi⟩
    have harg : (fun i : Fin p ↦ b (S.val.orderEmbOfFin S.property i)) =
        fun i ↦ basis k G (e (S.val.orderEmbOfFin S.property i)) := funext fun i ↦ hb_eq _
    rw [show (b ∘ S.val.orderEmbOfFin S.property) = _ from harg]
    exact hα (fun i ↦ e (S.val.orderEmbOfFin S.property i)) (hsum.symm ▸ hne)
  · intro hrepr v hne
    have hv := congrArg (fun γ : cochain k (DaniMainkar k G)
      (TrivialLieModule k (DaniMainkar k G) k) p ↦ γ (fun i ↦ basis k G (v i)))
      ((cochainBasis b p).sum_repr α).symm
    rw [hv]; simp only [sum_apply, smul_apply, cochainBasis_apply]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    by_cases hS : setMultideg G (S.val.image e) = μ
    · have h0 : basisCochain b S (fun i ↦ b (e.symm (v i))) = 0 := by
        by_contra hnz
        have hsub : S.val ⊆ Finset.univ.image (fun i ↦ e.symm (v i)) := fun x hx ↦ by
          obtain ⟨j, hj⟩ := (Finset.range_orderEmbOfFin S.val S.property ▸ hx :
            x ∈ Set.range (S.val.orderEmbOfFin S.property))
          by_contra hnot; apply hnz
          change Matrix.det (fun i t ↦
            b.repr (b (e.symm (v i))) (S.val.orderEmbOfFin S.property t)) = 0
          exact Matrix.det_eq_zero_of_column_eq_zero j fun i ↦ by
            have : e.symm (v i) ≠ S.val.orderEmbOfFin S.property j := fun heq ↦
              hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.trans hj⟩)
            simp [b.repr_self, this.symm]
        have hinj : Function.Injective (fun i ↦ e.symm (v i)) := fun i j hij ↦ by
          by_contra hne_ij
          exact hnz ((basisCochain b S).map_eq_zero_of_eq _ (congrArg b hij) hne_ij)
        have heq_set : Finset.univ.image (fun i ↦ e.symm (v i)) = S.val :=
          (Finset.eq_of_subset_of_card_le hsub (by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
              Fintype.card_fin, S.property])).symm
        have hsum_eq : (∑ i : Fin p, genMultideg G (v i)) = setMultideg G (S.val.image e) := by
          unfold setMultideg
          rw [← heq_set, Finset.image_image,
            Finset.sum_image (fun _ _ _ _ h ↦ hinj (e.injective (by simpa using h)))]
          exact Finset.sum_congr rfl fun i _ ↦ by simp
        exact hne (hsum_eq.trans hS)
      have harg : (fun i ↦ basis k G (v i)) = fun i ↦ b (e.symm (v i)) :=
        funext fun i ↦ by rw [hb_eq, Equiv.apply_symm_apply]
      rw [harg, h0, smul_zero]
    · rw [hrepr S hS, zero_smul]

/-- The Chevalley–Eilenberg differential preserves every `ℕ^V`-multidegree `μ`. -/
theorem ceDifferential_mem_multidegCochain (μ : V →₀ ℕ) (p : ℕ)
    {α : cochain k (DaniMainkar k G) (TrivialLieModule k (DaniMainkar k G) k) p}
    (hα : α ∈ multidegCochain k G μ p) :
    ceDifferential k (DaniMainkar k G) (TrivialLieModule k (DaniMainkar k G) k) p α ∈
      multidegCochain k G μ (p + 1) := by
  classical
  intro v hne; let b := basis k G
  cases p with
  | zero => rw [ceDifferential_zero_apply, trivial_lie_zero]
  | succ m =>
    rw [ceDifferential_succ_apply_of_isTrivial]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hbr : ⁅b (v r.val.1), b (v r.val.2)⁆ =
        ∑ l : V ⊕ OrderedEdge G, b.repr ⁅b (v r.val.1), b (v r.val.2)⁆ l • b l :=
      (b.sum_repr _).symm
    have hvec : Matrix.vecCons ⁅b (v r.val.1), b (v r.val.2)⁆
        (removeTwo r.val.1 r.val.2 r.property (fun i ↦ b (v i))) =
        Function.update (Matrix.vecCons (0 : DaniMainkar k G)
          (removeTwo r.val.1 r.val.2 r.property (fun i ↦ b (v i)))) 0
          ⁅b (v r.val.1), b (v r.val.2)⁆ := by
      funext t; cases t using Fin.cases <;> rfl
    have hz : α (Matrix.vecCons ⁅b (v r.val.1), b (v r.val.2)⁆
        (removeTwo r.val.1 r.val.2 r.property (fun i ↦ b (v i)))) = 0 := by
      rw [hvec, hbr, α.map_update_sum]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [α.map_update_smul]
      by_cases hcoef : b.repr ⁅b (v r.val.1), b (v r.val.2)⁆ l = 0
      · rw [hcoef, zero_smul]
      · have hwt : genMultideg G l = genMultideg G (v r.val.1) + genMultideg G (v r.val.2) :=
          genMultideg_eq_add_of_repr_bracket_ne_zero G k hcoef
        let w : Fin (m + 1) → V ⊕ OrderedEdge G :=
          Matrix.vecCons l (removeTwo r.val.1 r.val.2 r.property v)
        have harg : Function.update (Matrix.vecCons (0 : DaniMainkar k G)
            (removeTwo r.val.1 r.val.2 r.property (fun i ↦ b (v i)))) 0 (b l) =
            fun i ↦ b (w i) := by funext t; cases t using Fin.cases <;> rfl
        have hw_sum : (∑ i, genMultideg G (w i)) = ∑ i, genMultideg G (v i) := by
          rw [Fin.sum_univ_succ]
          change genMultideg G l +
            ∑ j : Fin m, genMultideg G (removeTwo r.val.1 r.val.2 r.property v j) = _
          rw [hwt, ← sum_eq_add_sum_removeTwo r.val.1 r.val.2 r.property v (genMultideg G)]
        rw [harg, hα w (hw_sum.symm ▸ hne), smul_zero]
    rw [hz, smul_zero]

/-- Weight-`μ` Chevalley–Eilenberg `p`-cocycles. -/
def multidegCocycles (μ : V →₀ ℕ) (p : ℕ) :
    Submodule k (cochain k (DaniMainkar k G) (TrivialLieModule k (DaniMainkar k G) k) p) :=
  LinearMap.ker (ceDifferential k (DaniMainkar k G) (TrivialLieModule k (DaniMainkar k G) k) p) ⊓
    multidegCochain k G μ p

/-- Weight-`μ` Chevalley–Eilenberg `p`-coboundaries. -/
def multidegCoboundaries (μ : V →₀ ℕ) : (p : ℕ) →
    Submodule k (cochain k (DaniMainkar k G) (TrivialLieModule k (DaniMainkar k G) k) p)
  | 0 => ⊥
  | p + 1 => (multidegCochain k G μ p).map
      (ceDifferential k (DaniMainkar k G) (TrivialLieModule k (DaniMainkar k G) k) p)

/-- Weight-`μ` coboundaries are contained in weight-`μ` cocycles. -/
lemma multidegCoboundaries_le_cocycles (μ : V →₀ ℕ) (p : ℕ) :
    multidegCoboundaries k G μ p ≤ multidegCocycles k G μ p := by
  cases p with
  | zero => exact bot_le
  | succ p =>
    rintro _ ⟨α, hα, rfl⟩
    exact ⟨LinearMap.congr_fun (ceDifferential_comp_ceDifferential k (DaniMainkar k G)
        (TrivialLieModule k (DaniMainkar k G) k) p) α,
      ceDifferential_mem_multidegCochain k G μ p hα⟩

/-- Weight-`μ` Chevalley–Eilenberg cohomology `H^{p, μ}(L(G), k)`. -/
abbrev multidegCohomology (μ : V →₀ ℕ) (p : ℕ) :=
  multidegCocycles k G μ p ⧸
    (multidegCoboundaries k G μ p).comap (multidegCocycles k G μ p).subtype

/-- The `(p, μ)`-multidegree Betti number `b_p^μ(G) = dim_k H^{p, μ}(L(G), k)`. -/
noncomputable def multidegBetti (μ : V →₀ ℕ) (p : ℕ) : ℕ :=
  Module.finrank k (multidegCohomology k G μ p)

/-- A graph `G` is *granular* over `k` (Hanlon–Moon–Park 2026, `arXiv:2612.37901v1`) if every
`ℕ^V`-multidegree cohomology `H^{•, μ}(L(G), k)` is concentrated in at most one degree. -/
def IsGranular : Prop :=
  ∀ μ : V →₀ ℕ, ∃ r : ℕ, ∀ p : ℕ, p ≠ r → multidegBetti k G μ p = 0

end MultidegreeDefs

section BlockFormula

variable (k : Type u) [Field k] {V : Type u} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V)

/-- `ceDiffMatrix` vanishes whenever output and input multidegrees disagree. -/
lemma ceDiffMatrix_eq_zero_of_setMultideg_ne
    {I : Type u} [LinearOrder I] (e : I ≃ V ⊕ OrderedEdge G)
    (c : I → I → I → k)
    (hc : ∀ i j l, ((basis k G).reindex e.symm).repr
      ⁅(basis k G).reindex e.symm i, (basis k G).reindex e.symm j⁆ l = c i j l)
    (p : ℕ) (T : CochainIdx I (p + 1)) (S : CochainIdx I p)
    (hne : setMultideg G (T.val.image e) ≠ setMultideg G (S.val.image e)) :
    ceDiffMatrix c p T S = 0 := by
  rw [ceDiffMatrix_eq_sum]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  let tOrd := T.val.orderEmbOfFin T.property
  let a := tOrd q.val.1; let bb := tOrd q.val.2
  let rest := (T.val.erase a).erase bb
  dsimp only
  split_ifs with hsub
  · refine Finset.sum_eq_zero fun l hlm ↦ ?_
    by_cases hcl : c a bb l = 0
    · rw [show c (T.val.orderEmbOfFin T.property q.val.1)
          (T.val.orderEmbOfFin T.property q.val.2) l = 0 from hcl, mul_zero]
    · exfalso; apply hne
      have hrepr_nz : (basis k G).repr ⁅basis k G (e a), basis k G (e bb)⁆ (e l) ≠ 0 := by
        have h' := hc a bb l
        simp only [Module.Basis.repr_reindex, Module.Basis.reindex_apply, Equiv.symm_symm,
          Finsupp.equivMapDomain_apply] at h'
        exact fun hz ↦ hcl (h'.symm.trans hz)
      have hwt := genMultideg_eq_add_of_repr_bracket_ne_zero G k hrepr_nz
      have hane : a ≠ bb := fun h ↦ absurd (tOrd.injective h) (ne_of_lt q.property)
      have hrest_card : rest.card + 2 = T.val.card := by
        have hb_mem : bb ∈ T.val.erase a :=
          Finset.mem_erase.mpr ⟨hane.symm, Finset.orderEmbOfFin_mem T.val T.property q.val.2⟩
        have ha_mem : a ∈ T.val := Finset.orderEmbOfFin_mem T.val T.property q.val.1
        have h1 : rest.card = (T.val.erase a).card - 1 := Finset.card_erase_of_mem hb_mem
        have h2 : (T.val.erase a).card = T.val.card - 1 := Finset.card_erase_of_mem ha_mem
        have h3 : 1 ≤ (T.val.erase a).card := Finset.card_pos.mpr ⟨bb, hb_mem⟩
        have h4 : 1 ≤ T.val.card := Finset.card_pos.mpr ⟨a, ha_mem⟩
        dsimp only [rest] at h1 ⊢; omega
      have hS_eq : S.val = insert l rest := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset (Finset.mem_sdiff.mp hlm).1 hsub) (by
          rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hlm).2, S.property]
          change p ≤ rest.card + 1
          have hcard : rest.card + 2 = p + 1 := by rw [← T.property]; exact hrest_card
          omega)).symm
      have hT_eq : T.val = insert a (insert bb rest) := by
        ext x; simp only [rest, Finset.mem_insert, Finset.mem_erase]
        constructor
        · intro hx
          by_cases h1 : x = a
          · exact Or.inl h1
          · by_cases h2 : x = bb
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr ⟨h2, h1, hx⟩)
        · rintro (rfl | rfl | ⟨_, _, hx⟩)
          · exact Finset.orderEmbOfFin_mem T.val T.property q.val.1
          · exact Finset.orderEmbOfFin_mem T.val T.property q.val.2
          · exact hx
      have hna : a ∉ insert bb rest := by
        simp only [rest, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
        exact ⟨hane, fun _ h _ ↦ h rfl⟩
      have hnb : bb ∉ rest := by simp [rest]
      unfold setMultideg
      have hsum_ins : ∀ (x : I) (s : Finset I), x ∉ s →
          ∑ y ∈ (insert x s).image e, genMultideg G y =
            genMultideg G (e x) + ∑ y ∈ s.image e, genMultideg G y := fun x s hx ↦ by
        rw [Finset.image_insert, Finset.sum_insert fun h ↦ hx (by
          obtain ⟨z, hz, hze⟩ := Finset.mem_image.mp h; exact e.injective hze ▸ hz)]
      rw [hT_eq, hS_eq, hsum_ins a _ hna, hsum_ins bb _ hnb,
        hsum_ins l _ (Finset.mem_sdiff.mp hlm).2, ← add_assoc, hwt]
  · rfl

private noncomputable def multidegCochainEquiv
    {I : Type u} [Fintype I] [LinearOrder I] (e : I ≃ V ⊕ OrderedEdge G)
    (μ : V →₀ ℕ) (q : ℕ) :
    multidegCochain k G μ q ≃ₗ[k]
      ({ S : CochainIdx I q // setMultideg G (S.val.image e) = μ } → k) :=
  let b := (basis k G).reindex e.symm
  { toFun := fun α S ↦ (cochainBasis b q).repr α.val S.val
    invFun := fun f ↦
      ⟨∑ S : { S : CochainIdx I q // setMultideg G (S.val.image e) = μ },
          f S • cochainBasis b q S.val, by
        rw [mem_multidegCochain_iff_reindex k G e]
        intro S' hS'; rw [map_sum, sum_apply]
        refine Finset.sum_eq_zero fun S _ ↦ ?_
        rw [map_smul, smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
          ite_eq_right (fun h : S' = S.val ↦ hS' (h ▸ S.property)), smul_zero]⟩
    left_inv := fun α ↦ Subtype.ext <| by
      have hrepr := (mem_multidegCochain_iff_reindex k G e μ q α.val).mp α.property
      change ∑ S : { S : CochainIdx I q // setMultideg G (S.val.image e) = μ },
        (cochainBasis b q).repr α.val S.val • cochainBasis b q S.val = α.val
      trans ∑ S ∈ Finset.univ.filter (fun S : CochainIdx I q ↦ setMultideg G (S.val.image e) = μ),
          (cochainBasis b q).repr α.val S • cochainBasis b q S
      · exact Finset.sum_bij (fun S _ ↦ S.val)
          (fun S _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.property⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun S hS ↦ ⟨⟨S, (Finset.mem_filter.mp hS).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      · rw [Finset.sum_subset (Finset.subset_univ _) fun S _ hnot ↦ by
            have hne : setMultideg G (S.val.image e) ≠ μ :=
              fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            rw [hrepr S hne, zero_smul],
          (cochainBasis b q).sum_repr α.val]
    right_inv := fun f ↦ funext fun S ↦ by
      dsimp only
      rw [map_sum, sum_apply, Finset.sum_eq_single S]
      · simp
      · intro S' _ hne
        simp [show S'.val ≠ S.val from fun h ↦ hne (Subtype.ext h)]
      · intro h; exact absurd (Finset.mem_univ S) h
    map_add' := fun _ _ ↦ funext fun _ ↦ by rw [Pi.add_apply]; simp [map_add]
    map_smul' := fun _ _ ↦ funext fun _ ↦ by rw [Pi.smul_apply]; simp [map_smul] }

private lemma multideg_comm_diff
    {I : Type u} [Fintype I] [LinearOrder I] (e : I ≃ V ⊕ OrderedEdge G)
    (c : I → I → I → k)
    (hc : ∀ i j l, ((basis k G).reindex e.symm).repr
      ⁅(basis k G).reindex e.symm i, (basis k G).reindex e.symm j⁆ l = c i j l)
    (μ : V →₀ ℕ) (q : ℕ) (α : multidegCochain k G μ q) :
    multidegCochainEquiv k G e μ (q + 1)
      ⟨ceDifferential k (DaniMainkar k G) (TrivialLieModule k (DaniMainkar k G) k) q α.val,
        ceDifferential_mem_multidegCochain k G μ q α.property⟩ =
      Matrix.mulVecLin ((ceDiffMatrix c q).submatrix
        (Subtype.val : { T : CochainIdx I (q + 1) // setMultideg G (T.val.image e) = μ } → _)
        (Subtype.val : { S : CochainIdx I q // setMultideg G (S.val.image e) = μ } → _))
        (multidegCochainEquiv k G e μ q α) := by
  let b := (basis k G).reindex e.symm
  funext T
  have h1 := congrArg (fun f ↦ (cochainBasis b (q + 1)).repr (f α.val) T.val)
    (ceDiffMatrix_toLin_eq b c hc q)
  dsimp only [multidegCochainEquiv, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.submatrix_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← h1, Matrix.toLin_apply, map_sum, sum_apply,
    Finset.sum_eq_single T.val
      (fun U _ hne ↦ by
        rw [map_smul, smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
          ite_eq_right hne.symm, smul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h),
    map_smul, smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  change ∑ S : CochainIdx I q, ceDiffMatrix c q T.val S * (cochainBasis b q).repr α.val S = _
  rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.filter fun S : CochainIdx I q ↦ setMultideg G (S.val.image e) = μ))]
  · exact Finset.sum_bij (fun S hS ↦ ⟨S, (Finset.mem_filter.mp hS).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun S _ ↦ ⟨S.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.property⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  · intro S _ hnot
    have hne : setMultideg G (S.val.image e) ≠ μ :=
      fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hrepr := (mem_multidegCochain_iff_reindex k G e μ q α.val).mp α.property S hne
    rw [hrepr, mul_zero]

private lemma finrank_quot_comap_equiv
    {M N : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    {S : Submodule k M} (e : S ≃ₗ[k] N)
    {Z : Submodule k M} (hZS : Z ≤ S) {B : Submodule k M}
    {Z' B' : Submodule k N}
    (hZ : Submodule.map e.toLinearMap (Z.comap S.subtype) = Z')
    (hB : Submodule.map e.toLinearMap (B.comap S.subtype) = B') :
    Module.finrank k (Z ⧸ B.comap Z.subtype) = Module.finrank k (Z' ⧸ B'.comap Z'.subtype) := by
  let eZ : Z ≃ₗ[k] Z' :=
    { toFun := fun z ↦ ⟨e ⟨z.val, hZS z.property⟩, by
        rw [← hZ]; exact ⟨⟨z.val, hZS z.property⟩, z.property, rfl⟩⟩
      invFun := fun z' ↦ ⟨(e.symm z'.val).val, by
        have hm : z'.val ∈ Submodule.map e.toLinearMap (Z.comap S.subtype) :=
          hZ.symm ▸ z'.property
        obtain ⟨x, hx, heq⟩ := hm
        have hEq : x = e.symm z'.val := e.injective (heq.trans (e.apply_symm_apply _).symm)
        exact hEq ▸ hx⟩
      left_inv := fun z ↦ Subtype.ext <|
        congrArg (Subtype.val : S → M) (e.symm_apply_apply ⟨z.val, hZS z.property⟩)
      right_inv := fun z' ↦ Subtype.ext (e.apply_symm_apply z'.val)
      map_add' := fun a b ↦ Subtype.ext (map_add e ⟨a.val, hZS a.property⟩ ⟨b.val, hZS b.property⟩)
      map_smul' := fun r a ↦ Subtype.ext (map_smul e r ⟨a.val, hZS a.property⟩) }
  have hmapB : (B.comap Z.subtype).map eZ.toLinearMap = B'.comap Z'.subtype := by
    ext z'; constructor
    · rintro ⟨z, hz, rfl⟩
      change e ⟨z.val, hZS z.property⟩ ∈ B'
      rw [← hB]; exact ⟨⟨z.val, hZS z.property⟩, hz, rfl⟩
    · intro hz'
      have hm : z'.val ∈ Submodule.map e.toLinearMap (B.comap S.subtype) :=
        hB.symm ▸ hz'
      obtain ⟨x, hx, heq⟩ := hm
      refine ⟨eZ.symm z', ?_, eZ.apply_symm_apply z'⟩
      have hEq : (⟨(eZ.symm z').val, hZS (eZ.symm z').property⟩ : S) = x :=
        e.injective ((congrArg Subtype.val (eZ.apply_symm_apply z')).trans heq.symm)
      change (eZ.symm z').val ∈ B
      exact (congrArg Subtype.val hEq).symm ▸ (show x.val ∈ B from hx)
  exact (Submodule.Quotient.equiv _ _ eZ hmapB).finrank_eq

/-- Exact block formula for `multidegBetti` in any reindexed basis `e : I ≃ V ⊕ OrderedEdge G`. -/
lemma multidegBetti_eq_block_sub_rank
    {I : Type u} [Fintype I] [LinearOrder I] (e : I ≃ V ⊕ OrderedEdge G)
    (c : I → I → I → k)
    (hc : ∀ i j l, ((basis k G).reindex e.symm).repr
      ⁅(basis k G).reindex e.symm i, (basis k G).reindex e.symm j⁆ l = c i j l)
    (μ : V →₀ ℕ) (p : ℕ) :
    let wt {q : ℕ} (S : CochainIdx I q) : V →₀ ℕ := setMultideg G (S.val.image e)
    let dp := ((ceDiffMatrix c p).submatrix
      (Subtype.val : { T : CochainIdx I (p + 1) // wt T = μ } → _)
      (Subtype.val : { S : CochainIdx I p // wt S = μ } → _)).rank
    let dm := match p with
      | 0 => 0
      | q + 1 => ((ceDiffMatrix c q).submatrix
          (Subtype.val : { T : CochainIdx I (q + 1) // wt T = μ } → _)
          (Subtype.val : { S : CochainIdx I q // wt S = μ } → _)).rank
    dp + dm ≤ Fintype.card { S : CochainIdx I p // wt S = μ } ∧
      multidegBetti k G μ p = Fintype.card { S : CochainIdx I p // wt S = μ } - dp - dm := by
  intro wt dp dm
  let W (q : ℕ) := { S : CochainIdx I q // wt S = μ }
  let D (q : ℕ) : (W q → k) →ₗ[k] (W (q + 1) → k) :=
    Matrix.mulVecLin ((ceDiffMatrix c q).submatrix Subtype.val Subtype.val)
  let eW (q : ℕ) := multidegCochainEquiv k G e μ q
  have hcomm := multideg_comm_diff k G e c hc μ
  let Z : Submodule k (W p → k) := LinearMap.ker (D p)
  let B : Submodule k (W p → k) := match p with | 0 => ⊥ | q + 1 => LinearMap.range (D q)
  have hBZ : B ≤ Z := by
    cases p with
    | zero => exact bot_le
    | succ q =>
      rintro _ ⟨f, rfl⟩
      let α := (eW q).symm f
      have h0 : ceDifferential k (DaniMainkar k G) (TrivialLieModule k (DaniMainkar k G) k) (q + 1)
          (ceDifferential k (DaniMainkar k G) _ q α.val) = 0 :=
        LinearMap.congr_fun (ceDifferential_comp_ceDifferential k (DaniMainkar k G) _ q) α.val
      change D (q + 1) (D q f) = 0
      rw [← (eW q).apply_symm_apply f, ← hcomm q α,
        ← hcomm (q + 1) ⟨ceDifferential k (DaniMainkar k G) _ q α.val,
          ceDifferential_mem_multidegCochain k G μ q α.property⟩]
      funext T
      change (cochainBasis ((basis k G).reindex e.symm) (q + 2)).repr
        (ceDifferential k (DaniMainkar k G) _ (q + 1)
          (ceDifferential k (DaniMainkar k G) _ q α.val)) T.val = 0
      rw [h0, map_zero, zero_apply]
  have hZ_eq : Submodule.map (eW p).toLinearMap
      ((multidegCocycles k G μ p).comap (multidegCochain k G μ p).subtype) = Z := by
    ext f; constructor
    · rintro ⟨α, hα, rfl⟩
      change D p (eW p α) = 0; rw [← hcomm p α]; funext T
      change (cochainBasis ((basis k G).reindex e.symm) (p + 1)).repr
        (ceDifferential k (DaniMainkar k G) _ p α.val) T.val = 0
      rw [show ceDifferential k (DaniMainkar k G) _ p α.val = 0 from hα.1]; simp
    · intro hf
      refine ⟨(eW p).symm f, ⟨?_, ((eW p).symm f).property⟩, (eW p).apply_symm_apply f⟩
      have h0 : eW (p + 1) ⟨ceDifferential k (DaniMainkar k G) _ p ((eW p).symm f).val,
          ceDifferential_mem_multidegCochain k G μ p ((eW p).symm f).property⟩ = 0 := by
        rw [hcomm, (eW p).apply_symm_apply]; exact hf
      exact congrArg Subtype.val ((eW (p + 1)).injective (h0.trans (map_zero _).symm))
  have hB_eq : Submodule.map (eW p).toLinearMap
      ((multidegCoboundaries k G μ p).comap (multidegCochain k G μ p).subtype) = B := by
    cases p with
    | zero => simp [multidegCoboundaries, B]
    | succ q =>
      ext f; constructor
      · rintro ⟨β, ⟨α, hα, hβ⟩, rfl⟩
        refine ⟨eW q ⟨α, hα⟩, ?_⟩
        rw [← hcomm q ⟨α, hα⟩]
        exact congrArg (eW (q + 1)) (Subtype.ext hβ)
      · rintro ⟨g, rfl⟩
        let α := (eW q).symm g
        refine ⟨⟨ceDifferential k (DaniMainkar k G) _ q α.val,
          ceDifferential_mem_multidegCochain k G μ q α.property⟩, ⟨α.val, α.property, rfl⟩, ?_⟩
        change eW (q + 1) ⟨_, _⟩ = D q g; rw [hcomm q α, (eW q).apply_symm_apply]
  have hcohom_eq : multidegBetti k G μ p = Module.finrank k (Z ⧸ B.comap Z.subtype) :=
    finrank_quot_comap_equiv k (eW p) (show multidegCocycles k G μ p ≤ multidegCochain k G μ p
      from inf_le_right) hZ_eq hB_eq
  have hdim_q := Submodule.finrank_quotient_add_finrank (B.comap Z.subtype)
  have hdim_B : Module.finrank k (B.comap Z.subtype) = dm := by
    have hmap : Module.finrank k (B.comap Z.subtype) = Module.finrank k B :=
      LinearEquiv.finrank_eq
        { toFun := fun x ↦ ⟨x.val.val, x.property⟩
          invFun := fun y ↦ ⟨⟨y.val, hBZ y.property⟩, y.property⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    rw [hmap]; cases p with
    | zero => exact finrank_bot k _
    | succ q => exact Matrix.finrank_range_mulVecLin _
  have hdim_Z : Module.finrank k Z + dp = Fintype.card (W p) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (D p)
    rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi k, add_comm] at hrn; exact hrn
  have hBZ_dim : dm ≤ Module.finrank k Z := hdim_B ▸ Submodule.finrank_le (B.comap Z.subtype)
  refine ⟨by change dp + dm ≤ Fintype.card (W p); omega, ?_⟩
  change multidegBetti k G μ p = Fintype.card (W p) - dp - dm
  rw [hcohom_eq]; omega

private lemma rank_submatrix_subtype_congr
    {α β : Type u} [Finite α] [Finite β] (M : Matrix α β k)
    (p₁ p₂ : α → Prop) (q₁ q₂ : β → Prop)
    (hp : ∀ a, p₁ a ↔ p₂ a) (hq : ∀ b, q₁ b ↔ q₂ b) :
    let := Fintype.ofFinite (Subtype p₁); let := Fintype.ofFinite (Subtype p₂)
    let := Fintype.ofFinite (Subtype q₁); let := Fintype.ofFinite (Subtype q₂)
    (M.submatrix (Subtype.val : Subtype p₁ → α) (Subtype.val : Subtype q₁ → β)).rank =
      (M.submatrix (Subtype.val : Subtype p₂ → α) (Subtype.val : Subtype q₂ → β)).rank := by
  let := Fintype.ofFinite (Subtype p₁); let := Fintype.ofFinite (Subtype p₂)
  let := Fintype.ofFinite (Subtype q₁); let := Fintype.ofFinite (Subtype q₂)
  have heq : M.submatrix (Subtype.val : Subtype p₁ → α) (Subtype.val : Subtype q₁ → β) =
      (M.submatrix (Subtype.val : Subtype p₂ → α) (Subtype.val : Subtype q₂ → β)).submatrix
        (Equiv.subtypeEquivRight hp) (Equiv.subtypeEquivRight hq) := by ext; rfl
  rw [heq]
  exact rank_submatrix_equiv_eq _ _ _

/-- **Hanlon–Moon–Park (2026), multidegree decomposition**: for every finite simple graph `G` and
degree `p`, `b_p(G) = ∑_μ b_p^μ(G)` summed over all multidegrees realized by `p`-subsets of
generators. -/
theorem bettiNumber_eq_sum_multideg [DecidableRel G.Adj] (p : ℕ) :
    bettiNumber k G p =
      ∑ μ ∈ (Finset.univ : Finset (CochainIdx (V ⊕ OrderedEdge G) p)).image
          (fun S ↦ setMultideg G S.val),
        multidegBetti k G μ p := by
  classical
  let I := V ⊕ OrderedEdge G
  let : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  let e : I ≃ V ⊕ OrderedEdge G := Equiv.refl I
  let b := (basis k G).reindex e.symm
  let c : I → I → I → k := fun i j l ↦ b.repr ⁅b i, b j⁆ l
  let wt {q : ℕ} (S : CochainIdx I q) : V →₀ ℕ := setMultideg G (S.val.image e)
  let M := (Finset.univ : Finset (CochainIdx I p)).image wt
  let M' := M ∪ (Finset.univ : Finset (CochainIdx I (p + 1))).image wt ∪
    (match p with | 0 => ∅ | q + 1 => (Finset.univ : Finset (CochainIdx I q)).image wt)
  have hblk_rk : ∀ q : ℕ, (q = p ∨ p = q + 1) → (ceDiffMatrix c q).rank =
      ∑ μ ∈ M', ((ceDiffMatrix c q).submatrix
        (Subtype.val : { T : CochainIdx I (q + 1) // wt T = μ } → _)
        (Subtype.val : { S : CochainIdx I q // wt S = μ } → _)).rank := fun q hqp ↦ by
    let Qset := M' ∪ (Finset.univ : Finset (CochainIdx I (q + 1))).image wt ∪
      (Finset.univ : Finset (CochainIdx I q)).image wt
    let rowP : CochainIdx I (q + 1) → Qset := fun T ↦
      ⟨wt T, Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem wt (Finset.mem_univ T)))⟩
    let colP : CochainIdx I q → Qset := fun S ↦
      ⟨wt S, Finset.mem_union_right _ (Finset.mem_image_of_mem wt (Finset.mem_univ S))⟩
    have h1 := rank_eq_sum_blocks (ceDiffMatrix c q) rowP colP
      (fun T S hne ↦ ceDiffMatrix_eq_zero_of_setMultideg_ne k G e c (fun _ _ _ ↦ rfl) q T S
        (fun h ↦ hne (Subtype.ext h)))
    have hcongr : ∀ x : Qset,
        ((ceDiffMatrix c q).submatrix
          (Subtype.val : { T : CochainIdx I (q + 1) // rowP T = x } → _)
          (Subtype.val : { S : CochainIdx I q // colP S = x } → _)).rank =
        ((ceDiffMatrix c q).submatrix
          (Subtype.val : { T : CochainIdx I (q + 1) // wt T = x.val } → _)
          (Subtype.val : { S : CochainIdx I q // wt S = x.val } → _)).rank :=
      fun _ ↦ rank_submatrix_subtype_congr k (ceDiffMatrix c q) _ _ _ _
        (fun _ ↦ Subtype.ext_iff) (fun _ ↦ Subtype.ext_iff)
    rw [h1, Finset.sum_congr rfl fun x _ ↦ hcongr x,
      Finset.sum_coe_sort Qset (fun μ ↦ ((ceDiffMatrix c q).submatrix
        (Subtype.val : { T : CochainIdx I (q + 1) // wt T = μ } → _)
        (Subtype.val : { S : CochainIdx I q // wt S = μ } → _)).rank),
      ← Finset.sum_subset (Finset.subset_union_left.trans Finset.subset_union_left)]
    intro μ _ hμ
    rcases hqp with rfl | rfl
    · have : IsEmpty { T : CochainIdx I (q + 1) // wt T = μ } := ⟨fun ⟨T, hT⟩ ↦
        hμ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨T, Finset.mem_univ _, hT⟩)))⟩
      rw [show (ceDiffMatrix c q).submatrix
          (Subtype.val : { T : CochainIdx I (q + 1) // wt T = μ } → _)
          (Subtype.val : { S : CochainIdx I q // wt S = μ } → _) = 0 from
          by ext T _; exact isEmptyElim T, Matrix.rank_zero]
    · have : IsEmpty { S : CochainIdx I q // wt S = μ } := ⟨fun ⟨S, hS⟩ ↦
        hμ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨S, Finset.mem_univ _, hS⟩))⟩
      rw [show (ceDiffMatrix c q).submatrix
          (Subtype.val : { T : CochainIdx I (q + 1) // wt T = μ } → _)
          (Subtype.val : { S : CochainIdx I q // wt S = μ } → _) = 0 from
          by ext _ S; exact isEmptyElim S, Matrix.rank_zero]
  have hbetti_eq := finrank_cohomology_eq b c (fun _ _ _ ↦ rfl) p
  have hsum_card : ∑ μ ∈ M, Fintype.card { S : CochainIdx I p // wt S = μ } =
      Nat.choose (Fintype.card I) p := by
    have : Nat.choose (Fintype.card I) p = Fintype.card (CochainIdx I p) := by
      rw [Fintype.card_subtype,
        show (Finset.univ.filter fun s : Finset I ↦ s.card = p) = Finset.univ.powersetCard p by
          ext s; simp [Finset.mem_powersetCard],
        Finset.card_powersetCard, Finset.card_univ]
    rw [this, ← Finset.card_univ, Finset.card_eq_sum_card_image wt Finset.univ]
    exact Finset.sum_congr rfl fun μ _ ↦ by rw [Fintype.card_subtype]
  let dpOf (μ : V →₀ ℕ) := ((ceDiffMatrix c p).submatrix
    (Subtype.val : { T : CochainIdx I (p + 1) // wt T = μ } → _)
    (Subtype.val : { S : CochainIdx I p // wt S = μ } → _)).rank
  let dmOf (μ : V →₀ ℕ) := match p with
    | 0 => 0
    | q + 1 => ((ceDiffMatrix c q).submatrix
        (Subtype.val : { T : CochainIdx I (q + 1) // wt T = μ } → _)
        (Subtype.val : { S : CochainIdx I q // wt S = μ } → _)).rank
  have hM_sub : M ⊆ M' := Finset.subset_union_left.trans Finset.subset_union_left
  have hsum_dp : (ceDiffMatrix c p).rank = ∑ μ ∈ M, dpOf μ := by
    rw [hblk_rk p (Or.inl rfl), ← Finset.sum_subset hM_sub]
    intro μ _ hμ
    have : IsEmpty { S : CochainIdx I p // wt S = μ } := ⟨fun ⟨S, hS⟩ ↦
      hμ (Finset.mem_image.mpr ⟨S, Finset.mem_univ _, hS⟩)⟩
    rw [show (ceDiffMatrix c p).submatrix
        (Subtype.val : { T : CochainIdx I (p + 1) // wt T = μ } → _)
        (Subtype.val : { S : CochainIdx I p // wt S = μ } → _) = 0 from
        by ext _ S; exact isEmptyElim S, Matrix.rank_zero]
  have hM_eq : M = (Finset.univ : Finset (CochainIdx (V ⊕ OrderedEdge G) p)).image
      (fun S ↦ setMultideg G S.val) := by
    ext μ; simp only [M, wt, e, Finset.mem_image, Finset.mem_univ, true_and]
    exact exists_congr fun S ↦ by
      have : S.val.image (Equiv.refl I) = S.val := by ext x; simp
      rw [this]
  have hblk := fun μ ↦ multidegBetti_eq_block_sub_rank k G e c (fun _ _ _ ↦ rfl) μ p
  change Module.finrank k _ = _
  rw [← hM_eq, hbetti_eq, ← hsum_card, hsum_dp]
  have hsum_sub : ∑ μ ∈ M, (Fintype.card { S : CochainIdx I p // wt S = μ } - dpOf μ - dmOf μ) =
      ∑ μ ∈ M, Fintype.card { S : CochainIdx I p // wt S = μ } -
      ∑ μ ∈ M, dpOf μ - ∑ μ ∈ M, dmOf μ := by
    rw [show ∑ μ ∈ M, (Fintype.card { S : CochainIdx I p // wt S = μ } - dpOf μ - dmOf μ) =
        ∑ μ ∈ M, (Fintype.card { S : CochainIdx I p // wt S = μ } - (dpOf μ + dmOf μ)) from
        Finset.sum_congr rfl fun μ _ ↦ Nat.sub_sub _ _ _, Nat.sub_sub]
    have hadd := Finset.sum_tsub_distrib (s := M) (fun μ _ ↦ (hblk μ).1)
    rw [Finset.sum_add_distrib] at hadd; exact hadd
  cases p with
  | zero =>
    simp only [dmOf, Finset.sum_const_zero, Nat.sub_zero] at hsum_sub ⊢
    rw [← hsum_sub]
    exact Finset.sum_congr rfl fun μ _ ↦ (hblk μ).2.symm
  | succ q =>
    have hsum_dm : (ceDiffMatrix c q).rank = ∑ μ ∈ M, dmOf μ := by
      rw [hblk_rk q (Or.inr rfl), ← Finset.sum_subset hM_sub]
      intro μ _ hμ
      have : IsEmpty { T : CochainIdx I (q + 1) // wt T = μ } := ⟨fun ⟨T, hT⟩ ↦
        hμ (Finset.mem_image.mpr ⟨T, Finset.mem_univ _, hT⟩)⟩
      rw [show (ceDiffMatrix c q).submatrix
          (Subtype.val : { T : CochainIdx I (q + 1) // wt T = μ } → _)
          (Subtype.val : { S : CochainIdx I q // wt S = μ } → _) = 0 from
          by ext T _; exact isEmptyElim T, Matrix.rank_zero]
    change _ - _ - (ceDiffMatrix c q).rank = _
    rw [hsum_dm, ← hsum_sub]
    exact Finset.sum_congr rfl fun μ _ ↦ (hblk μ).2.symm

end BlockFormula

end DaniMainkar.Literature
