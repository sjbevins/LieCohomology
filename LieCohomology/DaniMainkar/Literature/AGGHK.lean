/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Literature.AGGHKBase

/-!
# Graph specialization of Lie independence polynomials (AGGHK 2026b)

Connects the general basic cohomology and independence polynomial of `DaniMainkar k G`
(defined in `AGGHKBase`) to the classical independence polynomial of the finite simple graph `G`:

* `DaniMainkar.graphIndepPoly`.
* `DaniMainkar.basicBetti_daniMainkar_eq_card_indepSet`.
* `DaniMainkar.lieIndepPoly_daniMainkar_eq`.
* `DaniMainkar.graphIndepPoly_eval_one_le_poincarePoly`.
-/

@[expose] public section

universe u

namespace DaniMainkar

open LieModule.Cohomology LieCohomology.Compute Literature

section GraphBasicCohomology

/-- Embedding of vertex `p`-subsets into `CochainIdx (V ⊕ₗ OrderedEdge G) p`. -/
private def vertToCochainIdx {V : Type u} [LinearOrder V] (G : SimpleGraph V)
    {p : ℕ} (S : { s : Finset V // s.card = p }) :
    CochainIdx (V ⊕ₗ OrderedEdge G) p :=
  ⟨S.val.map ⟨fun v ↦ toLex (Sum.inl v), fun _ _ h ↦ Sum.inl.inj (congrArg ofLex h)⟩,
    by rw [Finset.card_map, S.property]⟩

/-- Every element of `DaniMainkar k G` with vanishing vertex component is a linear combination
of edge generators. -/
private lemma daniMainkar_eq_sum_edgeGen (k : Type u) [Field k]
    {V : Type u} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : DaniMainkar k G) (hx : x.vert = 0) :
    x = ∑ e : OrderedEdge G, x.edge e • edgeGen k G e := by
  have hvert_sum : ∀ (t : Finset (OrderedEdge G)) (f : OrderedEdge G → DaniMainkar k G),
      (∑ e ∈ t, f e).vert = ∑ e ∈ t, (f e).vert := fun t f ↦ by
    induction t using Finset.induction_on with
    | empty => rfl
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg ((f a).vert + ·) ih
  have hedge_sum : ∀ (t : Finset (OrderedEdge G)) (f : OrderedEdge G → DaniMainkar k G),
      (∑ e ∈ t, f e).edge = ∑ e ∈ t, (f e).edge := fun t f ↦ by
    induction t using Finset.induction_on with
    | empty => rfl
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg ((f a).edge + ·) ih
  ext i
  · rw [hvert_sum]; change x.vert i = (∑ e : OrderedEdge G, x.edge e • (edgeGen k G e).vert) i
    rw [hx]; simp [edgeGen_vert]
  · rw [hedge_sum]; change x.edge i = (∑ e : OrderedEdge G, x.edge e • (edgeGen k G e).edge) i
    simp [edgeGen, Finset.sum_apply, Pi.single_apply]

/-- The derived ideal `[L(G), L(G)]` equals the edge subspace `{x | x.vert = 0}`. -/
private lemma daniMainkar_lcs_one (k : Type u) [Field k]
    {V : Type u} [Finite V] [LinearOrder V] (G : SimpleGraph V) :
    LieModule.lowerCentralSeries k (DaniMainkar k G) (DaniMainkar k G) 1 =
      { carrier := {x : DaniMainkar k G | x.vert = 0}
        add_mem' := fun {a c} ha hc ↦ by change a.vert + c.vert = 0; rw [ha, hc, add_zero]
        zero_mem' := rfl
        smul_mem' := fun r _ hx ↦ by change r • _ = 0; rw [hx, smul_zero]
        lie_mem := fun {_ _} _ ↦ bracket_vert _ _ } := by
  classical
  let _ := Fintype.ofFinite V
  refine le_antisymm ?_ ?_
  · rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
      LieSubmodule.lie_le_iff]
    intro x _ y _; exact bracket_vert x y
  · intro x hx
    rw [daniMainkar_eq_sum_edgeGen k G x hx]
    refine Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ _ ?_
    have hb_e : edgeGen k G e = ⁅vertGen k G e.val.1, vertGen k G e.val.2⁆ := by
      ext i
      · simp [edgeGen, bracket_vert]
      · simp only [edgeGen, bracket_edge, vertGen_vert, Pi.single_apply]
        have hne : e.val.1 ≠ e.val.2 := ne_of_lt e.property.1
        by_cases hi : i = e
        · subst hi; simp [hne, hne.symm]
        · rw [ite_eq_right hi]
          by_cases h1 : i.val.1 = e.val.1
          · have h2 : i.val.2 ≠ e.val.2 := fun h2 ↦ hi (Subtype.ext (Prod.ext h1 h2))
            have h21 : i.val.2 ≠ e.val.1 := fun h21 ↦
              ne_of_lt i.property.1 (h1.trans h21.symm)
            simp [h1, h2, h21]
          · by_cases h2 : i.val.2 = e.val.1
            · have h12 : i.val.1 ≠ e.val.2 := fun h12 ↦
                lt_asymm i.property.1 (by rw [h12, h2]; exact e.property.1)
              simp [h1, h2, h12]
            · simp [h1, h2]
    rw [hb_e, LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
    exact LieSubmodule.lie_mem_lie trivial trivial

/-- `ceDifferential` is identical for any two trivial `LieModule` structures on `k`. -/
private lemma ceDifferential_eq_trivialLieModule (k : Type u) [Field k] (L : Type u)
    [LieRing L] [LieAlgebra k L]
    [LieRingModule L k] [LieModule k L k] [LieModule.IsTrivial L k]
    (p : ℕ) (α : L [⋀^Fin p]→ₗ[k] k) :
    ceDifferential k L k p α =
      (ceDifferential k L (TrivialLieModule k L k) p
        (α : cochain k L (TrivialLieModule k L k) p) : L [⋀^Fin (p + 1)]→ₗ[k] k) := by
  let αT : cochain k L (TrivialLieModule k L k) p := α
  cases p with
  | zero =>
    ext v
    rw [ceDifferential_zero_apply, trivial_lie_zero]
    change (0 : TrivialLieModule k L k) = (ceDifferential k L (TrivialLieModule k L k) 0 αT) v
    rw [ceDifferential_zero_apply, trivial_lie_zero]
  | succ m =>
    ext v
    rw [ceDifferential_succ_apply_of_isTrivial]
    change _ = (ceDifferential k L (TrivialLieModule k L k) (m + 1) αT) v
    rw [ceDifferential_succ_apply_of_isTrivial]
    rfl

/-- Elementary basis `p`-cochain dual to a vertex subset `S ⊆ V`. -/
private noncomputable def vertexBasisCochain (k : Type u) [Field k]
    {V : Type u} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    {p : ℕ} (S : { s : Finset V // s.card = p }) :
    DaniMainkar k G [⋀^Fin p]→ₗ[k] k :=
  basisCochain ((basis k G).reindex toLex) (vertToCochainIdx G S)

/-- Every vertex basis cochain is a Chevalley–Eilenberg cocycle. -/
private lemma vertexBasisCochain_mem_ceCocycles (k : Type u) [Field k]
    {V : Type u} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [LieRingModule (DaniMainkar k G) k] [LieModule k (DaniMainkar k G) k]
    [LieModule.IsTrivial (DaniMainkar k G) k]
    {p : ℕ} (S : { s : Finset V // s.card = p }) :
    vertexBasisCochain k G S ∈ ceCocycles k (DaniMainkar k G) k p := by
  classical
  let L := DaniMainkar k G
  let b := (basis k G).reindex toLex
  change ceDifferential k L k p (vertexBasisCochain k G S) = 0
  cases p with
  | zero => ext v; simp [ceDifferential_zero_apply, trivial_lie_zero]
  | succ m =>
    ext v; rw [ceDifferential_succ_apply_of_isTrivial]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hbr := bracket_mem_edgeSubmodule (v r.val.1) (v r.val.2)
    have hzero : ∀ e : OrderedEdge G,
        vertexBasisCochain k G S (Matrix.vecCons (edgeGen k G e)
          (removeTwo r.val.1 r.val.2 r.property v)) = 0 := fun e ↦ by
      change Matrix.det (fun i j : Fin (m + 1) ↦
        b.repr (Matrix.vecCons (edgeGen k G e) _ i) _) = 0
      refine Matrix.det_eq_zero_of_row_eq_zero 0 fun j ↦ ?_
      have hmem := Finset.orderEmbOfFin_mem (vertToCochainIdx G S).val
        (vertToCochainIdx G S).property j
      obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hmem
      change b.repr (edgeGen k G e) _ = 0
      rw [← hu]
      change (basis k G).repr (edgeGen k G e) (Sum.inl u) = 0
      simp [basis_repr_inl, edgeGen]
    have hexp : ⁅v r.val.1, v r.val.2⁆ =
        ∑ e : OrderedEdge G, ⁅v r.val.1, v r.val.2⁆.edge e • edgeGen k G e :=
      daniMainkar_eq_sum_edgeGen k G _ (bracket_vert _ _)
    have hupd : ∀ u : L,
        Function.update (Matrix.vecCons (0 : L) (removeTwo r.val.1 r.val.2 r.property v))
          0 u = Matrix.vecCons u (removeTwo r.val.1 r.val.2 r.property v) := fun u ↦ by
      funext t; cases t using Fin.cases <;> simp
    rw [hexp, ← hupd, (vertexBasisCochain k G S).map_update_sum]
    have hs0 : ∑ e : OrderedEdge G,
        (vertexBasisCochain k G S) (Function.update
          (Matrix.vecCons 0 (removeTwo r.val.1 r.val.2 r.property v)) 0
          (⁅v r.val.1, v r.val.2⁆.edge e • edgeGen k G e)) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ by
        rw [(vertexBasisCochain k G S).map_update_smul, hupd, hzero e, smul_zero]
    rw [hs0, smul_zero]

/-- The cohomology class of every vertex basis cochain lies in `basicCohomology`. -/
private lemma vertexBasisCochain_mem_basicCohomology (k : Type u) [Field k]
    {V : Type u} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [LieRingModule (DaniMainkar k G) k] [LieModule k (DaniMainkar k G) k]
    [LieModule.IsTrivial (DaniMainkar k G) k]
    {p : ℕ} (S : { s : Finset V // s.card = p }) :
    Submodule.Quotient.mk (p := (ceCoboundaries k (DaniMainkar k G) k p).comap
      (ceCocycles k (DaniMainkar k G) k p).subtype)
      ⟨vertexBasisCochain k G S, vertexBasisCochain_mem_ceCocycles k G S⟩ ∈
      basicCohomology k (DaniMainkar k G) p := by
  classical
  let L := DaniMainkar k G
  let b := (basis k G).reindex toLex
  let qHom := LieIdeal.mkQ (LieModule.lowerCentralSeries k L L 1)
  let sec : (L ⧸ LieModule.lowerCentralSeries k L L 1) →ₗ[k] L :=
    (LieModule.lowerCentralSeries k L L 1).toSubmodule.liftQ
      { toFun := fun x ↦ ⟨x.vert, 0⟩
        map_add' := fun a b ↦ by
          apply DaniMainkar.ext
          · rfl
          · exact (add_zero (0 : OrderedEdge G → k)).symm
        map_smul' := fun r a ↦ by
          apply DaniMainkar.ext
          · rfl
          · exact (smul_zero r : r • (0 : OrderedEdge G → k) = 0).symm }
      fun x hx ↦ by
        rw [daniMainkar_lcs_one] at hx
        change (⟨x.vert, 0⟩ : L) = 0
        ext u
        · exact congrFun hx u
        · rfl
  refine ⟨(vertexBasisCochain k G S).compLinearMap sec, ?_⟩
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1; apply Subtype.ext
  refine cochain_eq_of_eq_on_orderEmbOfFin b fun T ↦ ?_
  change Matrix.det (fun i j : Fin p ↦
    b.repr (sec (qHom (b (T.val.orderEmbOfFin T.property i)))) _) =
    Matrix.det (fun i j : Fin p ↦ b.repr (b (T.val.orderEmbOfFin T.property i)) _)
  congr 1; ext i j
  have hmem := Finset.orderEmbOfFin_mem (vertToCochainIdx G S).val
    (vertToCochainIdx G S).property j
  obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hmem
  rw [← hu]
  change (basis k G).repr ⟨(b (T.val.orderEmbOfFin T.property i)).vert, 0⟩ (Sum.inl u) =
    (basis k G).repr (b (T.val.orderEmbOfFin T.property i)) (Sum.inl u)
  rfl

/-- Vertex basis cochains indexed by independent sets of size `p` are linearly independent in
`H^p(L(G), k)`. -/
private lemma vertexBasisCochain_indep_linearIndep (k : Type u) [Field k]
    {V : Type u} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [LieRingModule (DaniMainkar k G) k] [LieModule k (DaniMainkar k G) k]
    [LieModule.IsTrivial (DaniMainkar k G) k]
    {p : ℕ}
    (g : { S : Finset V // S.card = p ∧ ∀ u ∈ S, ∀ v ∈ S, ¬G.Adj u v } → k)
    (hg : ∑ S, g S • (Submodule.Quotient.mk (p := (ceCoboundaries k (DaniMainkar k G) k p).comap
      (ceCocycles k (DaniMainkar k G) k p).subtype)
      (⟨vertexBasisCochain k G ⟨S.val, S.property.1⟩,
        vertexBasisCochain_mem_ceCocycles k G ⟨S.val, S.property.1⟩⟩ :
        ceCocycles k (DaniMainkar k G) k p)) = 0) :
    g = 0 := by
  let L := DaniMainkar k G
  let b := (basis k G).reindex toLex
  let Indep := { S : Finset V // S.card = p ∧ ∀ u ∈ S, ∀ v ∈ S, ¬G.Adj u v }
  funext S₀
  have hq0 : Submodule.Quotient.mk
      (p := (ceCoboundaries k L k p).comap (ceCocycles k L k p).subtype)
      (∑ S : Indep, (g S • ⟨vertexBasisCochain k G ⟨S.val, S.property.1⟩,
        vertexBasisCochain_mem_ceCocycles k G ⟨S.val, S.property.1⟩⟩ : ceCocycles k L k p)) =
      0 := by
    let Q := ((ceCoboundaries k L k p).comap (ceCocycles k L k p).subtype)
    have hmap : Q.mkQ
        (∑ S : Indep, g S • (⟨vertexBasisCochain k G ⟨S.val, S.property.1⟩,
          vertexBasisCochain_mem_ceCocycles k G ⟨S.val, S.property.1⟩⟩ : ceCocycles k L k p)) =
        0 := by
      rw [map_sum]
      simp_rw [map_smul]
      exact hg
    exact hmap
  have hcob := (Submodule.Quotient.mk_eq_zero _).mp hq0
  let T₀ := vertToCochainIdx G ⟨S₀.val, S₀.property.1⟩
  have hlhs : (∑ S : Indep, g S • vertexBasisCochain k G ⟨S.val, S.property.1⟩)
      (b ∘ T₀.val.orderEmbOfFin T₀.property) = g S₀ := by
    change (∑ S : Indep, g S •
        basisCochain b (vertToCochainIdx G ⟨S.val, S.property.1⟩))
        (b ∘ T₀.val.orderEmbOfFin T₀.property) = g S₀
    rw [eval_sum_basisCochain b _ g T₀, Finset.sum_eq_single S₀]
    · simp [T₀]; rfl
    · intro S _ hne
      have hne' : vertToCochainIdx G ⟨S.val, S.property.1⟩ ≠ T₀ := by
        intro hEq; apply hne; apply Subtype.ext; ext v
        have := Finset.ext_iff.mp (congrArg Subtype.val hEq) (toLex (Sum.inl v))
        simp only [T₀, vertToCochainIdx, Finset.mem_map] at this
        constructor
        · intro hv; obtain ⟨a, ha, hEq'⟩ := this.mp ⟨v, hv, rfl⟩
          exact Sum.inl.inj (congrArg ofLex hEq') ▸ ha
        · intro hv; obtain ⟨a, ha, hEq'⟩ := this.mpr ⟨v, hv, rfl⟩
          exact Sum.inl.inj (congrArg ofLex hEq') ▸ ha
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ S₀) h
  have hrhs : ∀ α ∈ ceCoboundaries k L k p,
      α (b ∘ T₀.val.orderEmbOfFin T₀.property) = 0 := fun α hα ↦ by
    cases p with
    | zero => change α = 0 at hα; rw [hα]; rfl
    | succ m =>
      obtain ⟨γ, rfl⟩ := hα
      cases m with
      | zero => simp [ceDifferential_zero_apply, trivial_lie_zero]
      | succ r =>
        rw [ceDifferential_succ_apply_of_isTrivial]
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        obtain ⟨u₁, hu₁, heq₁⟩ := Finset.mem_map.mp
          (Finset.orderEmbOfFin_mem T₀.val T₀.property q.val.1)
        obtain ⟨u₂, hu₂, heq₂⟩ := Finset.mem_map.mp
          (Finset.orderEmbOfFin_mem T₀.val T₀.property q.val.2)
        have hnad : ¬G.Adj u₁ u₂ := S₀.property.2 u₁ hu₁ u₂ hu₂
        have hbr0 : ⁅b (T₀.val.orderEmbOfFin T₀.property q.val.1),
            b (T₀.val.orderEmbOfFin T₀.property q.val.2)⁆ = 0 := by
          rw [← heq₁, ← heq₂]
          have hbv : ∀ u : V, b (toLex (Sum.inl u)) = vertGen k G u := fun u ↦ by
            change (basis k G) (Sum.inl u) = vertGen k G u
            exact basis_inl k G u
          change ⁅b (toLex (Sum.inl u₁)), b (toLex (Sum.inl u₂))⁆ = 0
          rw [hbv, hbv]
          ext i
          · exact congrFun (bracket_vert _ _) i
          · simp only [bracket_edge, vertGen_vert, Pi.single_apply]
            by_cases hA : i.val.1 = u₁ ∧ i.val.2 = u₂
            · exact (hnad (hA.1 ▸ hA.2 ▸ i.property.2)).elim
            · by_cases hB : i.val.1 = u₂ ∧ i.val.2 = u₁
              · exact (hnad (hB.1 ▸ hB.2 ▸ i.property.2.symm)).elim
              · have hne : i.val.1 ≠ i.val.2 := ne_of_lt i.property.1
                by_cases hi1 : i.val.1 = u₁
                · have hi2 : i.val.2 ≠ u₂ := fun h ↦ hA ⟨hi1, h⟩
                  have hi2' : i.val.2 ≠ u₁ := fun h ↦ hne (hi1.trans h.symm)
                  simp [hi1, hi2, hi2']
                · by_cases hi2 : i.val.2 = u₁
                  · have hi1' : i.val.1 ≠ u₂ := fun h ↦ hB ⟨h, hi2⟩
                    simp [hi1, hi2, hi1']
                  · simp [hi1, hi2]
        simp only [Function.comp_apply]
        rw [hbr0, γ.map_coord_zero 0 rfl, smul_zero]
  have hsum_val : (∑ S : Indep, g S • (⟨vertexBasisCochain k G ⟨S.val, S.property.1⟩,
      vertexBasisCochain_mem_ceCocycles k G ⟨S.val, S.property.1⟩⟩ :
      ceCocycles k L k p)).val =
      ∑ S : Indep, g S • vertexBasisCochain k G ⟨S.val, S.property.1⟩ := by
    rw [Submodule.coe_sum]; rfl
  exact hlhs.symm.trans (hrhs _ (by rw [← hsum_val]; exact hcob))

/-- Any vertex basis cochain whose vertex set contains an edge of `G` is a coboundary. -/
private lemma vertexBasisCochain_nonIndep_mem_ceCoboundaries (k : Type u) [Field k]
    {V : Type u} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [LieRingModule (DaniMainkar k G) k] [LieModule k (DaniMainkar k G) k]
    [LieModule.IsTrivial (DaniMainkar k G) k]
    {p : ℕ} (S : { s : Finset V // s.card = p })
    (hni : ¬∀ u ∈ S.val, ∀ v ∈ S.val, ¬G.Adj u v) :
    vertexBasisCochain k G S ∈ ceCoboundaries k (DaniMainkar k G) k p := by
  classical
  let L := DaniMainkar k G
  let b := (basis k G).reindex toLex
  push Not at hni
  obtain ⟨u, hu, v, hv, hadj⟩ := hni
  let e : OrderedEdge G :=
    if hlt : u < v then ⟨(u, v), hlt, hadj⟩
    else ⟨(v, u), lt_of_le_of_ne (not_lt.mp hlt)
      (fun heq ↦ G.loopless.irrefl v (by
        change v = u at heq; rwa [← heq] at hadj)), hadj.symm⟩
  have he1 : e.val.1 ∈ S.val := by dsimp only [e]; split_ifs <;> assumption
  have he2 : e.val.2 ∈ S.val := by dsimp only [e]; split_ifs <;> assumption
  have he12 : e.val.1 ≠ e.val.2 := ne_of_lt e.property.1
  let a : V ⊕ₗ OrderedEdge G := toLex (Sum.inl e.val.1)
  let c1 : V ⊕ₗ OrderedEdge G := toLex (Sum.inl e.val.2)
  let le : V ⊕ₗ OrderedEdge G := toLex (Sum.inr e)
  let T := vertToCochainIdx G S
  have haT : a ∈ T.val := Finset.mem_map.mpr ⟨e.val.1, he1, rfl⟩
  have hcT : c1 ∈ T.val := Finset.mem_map.mpr ⟨e.val.2, he2, rfl⟩
  have hac : a ≠ c1 := fun h ↦ he12 (Sum.inl.inj (congrArg ofLex h))
  have hp2 : 2 ≤ p := by
    have := Finset.card_le_card (Finset.insert_subset_iff.mpr
      ⟨haT, Finset.singleton_subset_iff.mpr hcT⟩ : {a, c1} ⊆ T.val)
    rw [Finset.card_pair hac, T.property] at this; exact this
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  subst hq
  let rest : Finset (V ⊕ₗ OrderedEdge G) := (T.val.erase a).erase c1
  have hle_not : le ∉ rest := fun h ↦ by
    have h1 : le ∈ T.val := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)
    obtain ⟨w, _, hw⟩ := Finset.mem_map.mp h1; cases congrArg ofLex hw
  let U : CochainIdx (V ⊕ₗ OrderedEdge G) q :=
    ⟨insert le rest, by
      rw [Finset.card_insert_of_notMem hle_not,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hac.symm, hcT⟩),
        Finset.card_erase_of_mem haT, T.property]; omega⟩
  have hrest : ∀ x, (x ∈ T.val ∧ x ≠ a ∧ x ≠ c1) ↔ (x ∈ U.val ∧ x ≠ le) := fun x ↦ by
    simp only [U, rest, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hxT, hxa, hxc⟩
      have hxl : x ≠ le := by
        rintro rfl; obtain ⟨w, _, hw⟩ := Finset.mem_map.mp hxT; cases congrArg ofLex hw
      exact ⟨Or.inr ⟨hxc, hxa, hxT⟩, hxl⟩
    · rintro ⟨rfl | ⟨hxc, hxa, hxT⟩, hxl⟩
      · exact (hxl rfl).elim
      · exact ⟨hxT, hxa, hxc⟩
  let sgn : k := (-1 : k) ^ (dmLtCount T.val a + dmLtCount T.val c1 + dmLtCount U.val le)
  have hsgn_ne : sgn ≠ 0 := pow_ne_zero _ (by norm_num)
  refine ⟨(sgn⁻¹ • basisCochain b U : L [⋀^Fin q]→ₗ[k] k), ?_⟩
  have htriv := ceDifferential_eq_trivialLieModule k L q
    (sgn⁻¹ • basisCochain b U : L [⋀^Fin q]→ₗ[k] k)
  rw [htriv]
  refine cochain_eq_of_eq_on_orderEmbOfFin b fun W ↦ ?_
  change (ceDifferential k L (TrivialLieModule k L k) q (sgn⁻¹ • basisCochain b U))
      (b ∘ W.val.orderEmbOfFin W.property) =
    (basisCochain b T) (b ∘ W.val.orderEmbOfFin W.property)
  rw [map_smul, smul_apply]
  let _ : DecidableEq (V ⊕ₗ OrderedEdge G) := fun a b ↦ LinearOrder.toDecidableEq a b
  have hentry := LinearMap.congr_fun
    (ceDiffMatrix_toLin_eq b (dmStructConst k G) (dmStructConst_spec k G) q)
    (cochainBasis b q U)
  have hW := congrArg (fun x ↦ (cochainBasis b (q + 1)).repr x W) hentry
  rw [Matrix.toLin_self] at hW
  have hsum_apply : ∀ (t : Finset (CochainIdx (V ⊕ₗ OrderedEdge G) (q + 1)))
      (f : CochainIdx (V ⊕ₗ OrderedEdge G) (q + 1) →
        CochainIdx (V ⊕ₗ OrderedEdge G) (q + 1) →₀ k),
      (∑ x ∈ t, f x) W = ∑ x ∈ t, f x W := fun t f ↦ by
    induction t using Finset.cons_induction <;> simp [*]
  rw [map_sum, hsum_apply, Finset.sum_eq_single_of_mem W (Finset.mem_univ W)
    (fun x _ hxW ↦ by simp [hxW])] at hW
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
    mul_one, Finsupp.single_eq_same] at hW
  rw [cochainBasis_repr b (q + 1) _ W] at hW
  have hd_eq : ceDifferential k L (TrivialLieModule k L k) q (basisCochain b U)
      (b ∘ W.val.orderEmbOfFin W.property) =
      ceDiffMatrix (dmStructConst k G) q W U := by
    rw [← cochainBasis_apply b q U]; exact hW.symm
  rw [hd_eq, basisCochain_apply_orderEmbOfFin]
  change sgn⁻¹ * ceDiffMatrix (dmStructConst k G) q W U = if T = W then 1 else 0
  by_cases hWT : W = T
  · subst hWT; rw [ite_eq_left rfl]
    have hval := dmDiffMatrix_apply_eq (k := k) G q T U e haT hcT
      (by simp only [U, le, Finset.mem_insert, true_or]) hrest
    rw [hval]; exact inv_mul_cancel₀ hsgn_ne
  · rw [ite_eq_right (Ne.symm hWT)]
    have hmat0 : ceDiffMatrix (dmStructConst k G) q W U = 0 := by
      by_contra hne
      obtain ⟨e', h1', h2', he', hrest'⟩ := (dmDiffMatrix_ne_zero_iff G q W U).mp hne
      have he_eq : e' = e := by
        have : toLex (Sum.inr e') ∈ U.val := he'
        simp only [U, rest, Finset.mem_insert, Finset.mem_erase] at this
        rcases this with h | ⟨_, _, hxT⟩
        · exact Sum.inr.inj (congrArg ofLex h)
        · obtain ⟨w, _, hw⟩ := Finset.mem_map.mp hxT; cases congrArg ofLex hw
      subst he_eq
      apply hWT; apply Subtype.ext; ext x
      by_cases hxa : x = a; · subst hxa; exact ⟨fun _ ↦ haT, fun _ ↦ h1'⟩
      by_cases hxc : x = c1; · subst hxc; exact ⟨fun _ ↦ hcT, fun _ ↦ h2'⟩
      have h1 := hrest x; have h2 := hrest' x
      simp only [a, c1, hxa, hxc, ne_eq, not_false_eq_true, and_true] at h1 h2
      exact h2.trans h1.symm
    rw [hmat0, mul_zero]

/-- The graph independence polynomial `∑_{p=0}^{|V|} s_p(G) x^p`. -/
noncomputable def graphIndepPoly {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Polynomial ℕ :=
  ∑ p ∈ Finset.range (Fintype.card V + 1),
    Polynomial.monomial p
      (Finset.univ.filter fun S : Finset V ↦ S.card = p ∧ ∀ u ∈ S, ∀ v ∈ S, ¬G.Adj u v).card

/-- For every finite simple graph `G` and every field `k`, the `p`-th basic Betti number of
`DaniMainkar k G` equals the number of independent sets of size `p` in `G`
(AGGHK 2026b, `arXiv:2504.19836`). -/
theorem basicBetti_daniMainkar_eq_card_indepSet (k : Type u) [Field k]
    {V : Type u} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [LieRingModule (DaniMainkar k G) k] [LieModule k (DaniMainkar k G) k]
    [LieModule.IsTrivial (DaniMainkar k G) k] (p : ℕ) :
    basicBetti k (DaniMainkar k G) p =
      (Finset.univ.filter fun S : Finset V ↦ S.card = p ∧ ∀ u ∈ S, ∀ v ∈ S, ¬G.Adj u v).card := by
  classical
  let L := DaniMainkar k G
  let b := (basis k G).reindex toLex
  let B := { S : Finset V // S.card = p }
  let Indep := { S : Finset V // S.card = p ∧ ∀ u ∈ S, ∀ v ∈ S, ¬G.Adj u v }
  let qHom := LieIdeal.mkQ (LieModule.lowerCentralSeries k L L 1)
  have hq_edge : ∀ e : OrderedEdge G, qHom (edgeGen k G e) = 0 := fun e ↦
    (Submodule.Quotient.mk_eq_zero _).mpr (by rw [daniMainkar_lcs_one]; exact edgeGen_vert k G e)
  let mkCls (S : B) : ceCohomologyQuot k L k p :=
    Submodule.Quotient.mk ⟨vertexBasisCochain k G S, vertexBasisCochain_mem_ceCocycles k G S⟩
  let embIndep : (Indep → k) →ₗ[k] basicCohomology k L p :=
    { toFun := fun g ↦
        ⟨∑ S : Indep, g S • mkCls ⟨S.val, S.property.1⟩,
          Submodule.sum_mem _ fun S _ ↦
            Submodule.smul_mem _ _ (vertexBasisCochain_mem_basicCohomology k G
              ⟨S.val, S.property.1⟩)⟩
      map_add' := fun _ _ ↦ Subtype.ext (by
        simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]; rfl)
      map_smul' := fun r g ↦ Subtype.ext (by
        change ∑ S : Indep, (r * g S) • mkCls ⟨S.val, S.property.1⟩ =
          r • ∑ S : Indep, g S • mkCls ⟨S.val, S.property.1⟩
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun S _ ↦ mul_smul r (g S) _) }
  have hinj : Function.Injective embIndep := by
    rw [injective_iff_map_eq_zero]; intro g hg
    exact vertexBasisCochain_indep_linearIndep k G g (congrArg Subtype.val hg)
  have hsurj : Function.Surjective embIndep := by
    rintro ⟨_, ⟨β, rfl⟩⟩
    let c (S : B) : k :=
      (β.compLinearMap qHom.toLinearMap)
        (b ∘ (vertToCochainIdx G S).val.orderEmbOfFin (vertToCochainIdx G S).property)
    have hdecomp : β.compLinearMap qHom.toLinearMap =
        ∑ S : B, c S • vertexBasisCochain k G S := by
      refine cochain_eq_of_eq_on_orderEmbOfFin b fun T ↦ ?_
      change ((β.compLinearMap qHom.toLinearMap : L [⋀^Fin p]→ₗ[k]
          TrivialLieModule k L k) (b ∘ T.val.orderEmbOfFin T.property)) =
        (∑ S : B, c S • basisCochain b (vertToCochainIdx G S))
          (b ∘ T.val.orderEmbOfFin T.property)
      rw [eval_sum_basisCochain b _ c T]
      by_cases hE : ∃ j : Fin p, ∃ e : OrderedEdge G,
          T.val.orderEmbOfFin T.property j = toLex (Sum.inr e)
      · obtain ⟨j, e, hj⟩ := hE
        have hq0 : qHom.toLinearMap (b (T.val.orderEmbOfFin T.property j)) = 0 := by
          rw [hj]
          have hb_e : b (toLex (Sum.inr e)) = edgeGen k G e := by
            change (basis k G) (Sum.inr e) = edgeGen k G e
            exact basis_inr k G e
          rw [hb_e]; exact hq_edge e
        have hz : (β.compLinearMap qHom.toLinearMap) (b ∘ T.val.orderEmbOfFin T.property) = 0 :=
          β.map_coord_zero j (by simp only [Function.comp_apply]; exact hq0)
        rw [hz, Finset.sum_eq_zero]; intro S _
        have hne' : vertToCochainIdx G S ≠ T := by
          intro hEq
          have hmem : toLex (Sum.inr e) ∈ T.val :=
            hj ▸ Finset.orderEmbOfFin_mem T.val T.property j
          rw [← congrArg Subtype.val hEq] at hmem
          obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hmem; cases congrArg ofLex hv
        simp [hne']
      · push Not at hE
        let S₀V : Finset V := T.val.biUnion fun x ↦
          match ofLex x with | Sum.inl v => {v} | Sum.inr _ => ∅
        have hEq : T.val = S₀V.map ⟨fun v ↦ toLex (Sum.inl v), fun _ _ h ↦
            Sum.inl.inj (congrArg ofLex h)⟩ := by
          ext x; simp only [S₀V, Finset.mem_map, Finset.mem_biUnion]
          constructor
          · intro hx
            cases hox : ofLex x with
            | inl v => exact ⟨v, ⟨x, hx, by simp [hox]⟩, by
                change toLex (Sum.inl v) = x; rw [← hox, toLex_ofLex]⟩
            | inr e =>
              exfalso
              obtain ⟨j, hj⟩ := (Finset.range_orderEmbOfFin T.val T.property ▸ hx :
                x ∈ Set.range (T.val.orderEmbOfFin T.property))
              exact hE j e (hj.trans (by rw [← hox, toLex_ofLex]))
          · rintro ⟨v, ⟨y, hy, hvy⟩, rfl⟩
            cases hoy : ofLex y with
            | inl _ =>
              simp only [hoy, Finset.mem_singleton] at hvy
              change toLex (Sum.inl v) ∈ T.val
              rwa [hvy, ← hoy, toLex_ofLex]
            | inr _ => simp [hoy] at hvy
        let S₀ : B := ⟨S₀V, by
          have := congrArg Finset.card hEq; rw [Finset.card_map, T.property] at this
          exact this.symm⟩
        have hT₀ : vertToCochainIdx G S₀ = T := Subtype.ext hEq.symm
        rw [Finset.sum_eq_single S₀]
        · rw [ite_eq_left hT₀, mul_one]; dsimp only [c]
          congr 1; funext t
          exact congrArg (fun X : CochainIdx _ p ↦ b (X.val.orderEmbOfFin X.property t)) hT₀.symm
        · intro S _ hne
          have hne' : vertToCochainIdx G S ≠ T := by
            intro hE'; apply hne; apply Subtype.ext; ext v
            have := Finset.ext_iff.mp (congrArg Subtype.val (hE'.trans hT₀.symm))
              (toLex (Sum.inl v))
            simp only [vertToCochainIdx, Finset.mem_map] at this
            constructor
            · intro hv
              obtain ⟨a, ha, hEq'⟩ := this.mp ⟨v, hv, rfl⟩
              exact Sum.inl.inj (congrArg ofLex hEq') ▸ ha
            · intro hv
              obtain ⟨a, ha, hEq'⟩ := this.mpr ⟨v, hv, rfl⟩
              exact Sum.inl.inj (congrArg ofLex hEq') ▸ ha
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ S₀) h
    refine ⟨fun S ↦ c ⟨S.val, S.property.1⟩, Subtype.ext ?_⟩
    change ∑ S : Indep, c ⟨S.val, S.property.1⟩ • mkCls ⟨S.val, S.property.1⟩ =
      abPullbackMap k L p β
    have hsplit : abPullbackMap k L p β = ∑ S : B, c S • mkCls S := by
      let Q := (ceCoboundaries k L k p).comap (ceCocycles k L k p).subtype
      have hms : ∑ S : B, c S • mkCls S =
          Q.mkQ (∑ S : B, c S •
            (⟨vertexBasisCochain k G S, vertexBasisCochain_mem_ceCocycles k G S⟩ :
              ceCocycles k L k p)) := by
        rw [map_sum]
        simp_rw [map_smul]
        rfl
      rw [hms]
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; apply Subtype.ext
      rw [Submodule.coe_sum]; exact hdecomp
    rw [hsplit]
    have hfilt : ∑ S : B, c S • mkCls S =
        ∑ S ∈ Finset.univ.filter (fun S : B ↦ ∀ u ∈ S.val, ∀ v ∈ S.val, ¬G.Adj u v),
          c S • mkCls S := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS ↦ ?_
      have hni : ¬∀ u ∈ S.val, ∀ v ∈ S.val, ¬G.Adj u v := by simpa [Finset.mem_filter] using hS
      have hq0 : mkCls S = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr
          (vertexBasisCochain_nonIndep_mem_ceCoboundaries k G S hni)
      rw [hq0, smul_zero]
    rw [hfilt]
    exact Finset.sum_bij
      (fun S _ ↦ (⟨S.val, S.property.1⟩ : B))
      (fun S _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.property.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun X : B ↦ X.val) h))
      (fun S hS ↦ ⟨⟨S.val, S.property, (Finset.mem_filter.mp hS).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  unfold basicBetti
  rw [← (LinearEquiv.ofBijective embIndep ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_pi k,
    Fintype.card_subtype]

/-- For every finite simple graph `G` and every field `k`, the Lie independence polynomial of
`DaniMainkar k G` coincides with the graph independence polynomial `graphIndepPoly G`. -/
theorem lieIndepPoly_daniMainkar_eq (k : Type u) [Field k]
    {V : Type u} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [LieRingModule (DaniMainkar k G) k] [LieModule k (DaniMainkar k G) k]
    [LieModule.IsTrivial (DaniMainkar k G) k] :
    lieIndepPoly k (DaniMainkar k G) = graphIndepPoly G := by
  unfold lieIndepPoly graphIndepPoly
  have hle : Fintype.card V ≤ Module.finrank k (DaniMainkar k G) := by
    rw [Module.finrank_eq_card_basis (basis k G), Fintype.card_sum]; omega
  rw [Finset.sum_subset (Finset.range_mono (by omega : Fintype.card V + 1 ≤
      Module.finrank k (DaniMainkar k G) + 1))]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [basicBetti_daniMainkar_eq_card_indepSet]
    exact congrArg (Polynomial.monomial p) (congrArg Finset.card (by convert rfl))
  · intro p _ hp
    rw [Finset.mem_range] at hp
    have hemp : ∀ (d : DecidablePred fun S : Finset V ↦
        S.card = p ∧ ∀ u ∈ S, ∀ v ∈ S, ¬G.Adj u v),
        @Finset.filter _ _ d Finset.univ = ∅ := fun d ↦
      @Finset.filter_eq_empty_iff _ _ d Finset.univ |>.mpr fun S _ h ↦ by
        have := Finset.card_le_univ S; omega
    simp only [hemp, Finset.card_empty, Polynomial.monomial_zero_right]

/-- Evaluating the graph independence polynomial at `1` lower-bounds the total Betti number of
`DaniMainkar k G`. -/
theorem graphIndepPoly_eval_one_le_poincarePoly (k : Type u) [Field k]
    {V : Type u} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [LieRingModule (DaniMainkar k G) k] [LieModule k (DaniMainkar k G) k]
    [LieModule.IsTrivial (DaniMainkar k G) k] :
    (graphIndepPoly G).eval 1 ≤ (poincarePoly k G).eval 1 := by
  have : Module.Finite k (DaniMainkar k G) := Module.Finite.of_basis (basis k G)
  rw [← lieIndepPoly_daniMainkar_eq k G]
  have h := lieIndepPoly_eval_one_le_totalBetti k (DaniMainkar k G)
  have hd : Module.finrank k (DaniMainkar k G) =
      Fintype.card V + Fintype.card (OrderedEdge G) := by
    rw [Module.finrank_eq_card_basis (basis k G), Fintype.card_sum]
  refine h.trans (le_of_eq ?_)
  unfold poincarePoly
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, one_pow, mul_one, hd]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [(ceCohomologyEquivQuotient k (DaniMainkar k G) k p).finrank_eq]
  change Module.finrank k (ceCohomologyQuot k (DaniMainkar k G) k p) = bettiNumber k G p
  unfold bettiNumber
  rw [(ceCohomologyEquivQuotient k (DaniMainkar k G)
    (TrivialLieModule k (DaniMainkar k G) k) p).finrank_eq]
  let L := DaniMainkar k G
  let hCyc := fun α : L [⋀^Fin p]→ₗ[k] k ↦
    Iff.of_eq (congrArg (· = 0) (ceDifferential_eq_trivialLieModule k L p α))
  let hCob : ∀ α : L [⋀^Fin p]→ₗ[k] k,
      α ∈ ceCoboundaries k L k p ↔ α ∈ ceCoboundaries k L (TrivialLieModule k L k) p := fun α ↦ by
    cases p with
    | zero => exact Iff.rfl
    | succ q =>
      simp only [ceCoboundaries, LinearMap.mem_range]
      exact exists_congr fun β ↦ Iff.of_eq
        (congrArg (· = α) (ceDifferential_eq_trivialLieModule k L q β))
  let eC : ceCocycles k L k p ≃ₗ[k] ceCocycles k L (TrivialLieModule k L k) p :=
    { toFun := fun ⟨α, hα⟩ ↦ ⟨α, (hCyc α).mp hα⟩
      invFun := fun ⟨α, hα⟩ ↦ ⟨α, (hCyc α).mpr hα⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (Submodule.Quotient.equiv _ _ eC (by
    ext ⟨α, hα⟩
    exact ⟨fun ⟨⟨β, _⟩, hmem, heq⟩ ↦ (hCob α).mp (by
        have hba : β = α := congrArg Subtype.val heq
        exact hba ▸ hmem),
      fun h ↦ ⟨⟨α, (hCyc α).mpr hα⟩, (hCob α).mpr h, rfl⟩⟩)).finrank_eq

end GraphBasicCohomology

end DaniMainkar
