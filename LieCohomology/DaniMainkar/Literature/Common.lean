/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Essential
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Shared definitions and helpers for classical Dani–Mainkar literature results

Provides the shared public definitions (`starGraph`, `HasSystemOfDistinctReps`,
`HasSymplecticForm`) and internal linear-algebraic and cochain-matrix helpers in
`DaniMainkar.Literature` used across the submodules under `DaniMainkar/Literature/`.
-/

@[expose] public section

universe u v

namespace DaniMainkar

open LieCohomology.Compute

/-- The star graph `S_n = K_{1,n}` on `Fin (n + 1)` with hub `0` adjacent to all leaves `i ≠ 0`.
Matches Armstrong–Cairns–Jessup (1997) and ABGGLP (2025) indexing (`|V| = n + 1`, `|E| = n`). -/
def starGraph (n : ℕ) : SimpleGraph (Fin (n + 1)) where
  Adj a b := (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ h2 h1) (fun ⟨h1, h2⟩ ↦ h2 h1)⟩

instance (n : ℕ) : DecidableRel (starGraph n).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable ((_ = 0 ∧ _ ≠ 0) ∨ (_ = 0 ∧ _ ≠ 0)))

/-- A system of distinct representatives (SDR) for the edge set of `G`: an injection choosing one
incident endpoint from each edge (Aldi–Bevins 2024, §3; equivalent to `|E(C)| ≤ |V(C)|` on each
connected component `C` for simple graphs). -/
def HasSystemOfDistinctReps {V : Type u} [LinearOrder V] (G : SimpleGraph V) : Prop :=
  ∃ f : OrderedEdge G → V, Function.Injective f ∧ ∀ e, f e = e.val.1 ∨ f e = e.val.2

/-- Existence of a symplectic form (closed non-degenerate 2-cochain) on `DaniMainkar k G`. -/
def HasSymplecticForm (k : Type u) [Field k] {V : Type u} [LinearOrder V]
    (G : SimpleGraph V) : Prop :=
  ∃ ω : LieModule.Cohomology.cochain k (DaniMainkar k G)
      (TrivialLieModule k (DaniMainkar k G) k) 2,
    LieModule.Cohomology.ceDifferential k (DaniMainkar k G)
      (TrivialLieModule k (DaniMainkar k G) k) 2 ω = 0 ∧
    ∀ x : DaniMainkar k G, (∀ y : DaniMainkar k G, ω ![x, y] = 0) → x = 0

namespace Literature

/-- Block-diagonal matrix rank equals the sum of the ranks of its diagonal blocks. -/
lemma rank_eq_sum_blocks {k : Type u} [Field k] {R C ι : Type v}
    [Finite R] [Finite C] [Fintype ι]
    (M : Matrix R C k) (f : R → ι) (g : C → ι)
    (hblock : ∀ r c, f r ≠ g c → M r c = 0) :
    M.rank = ∑ i : ι,
      (M.submatrix (Subtype.val : { r // f r = i } → R)
        (Subtype.val : { c // g c = i } → C)).rank := by
  let _ := Fintype.ofFinite R
  let _ := Fintype.ofFinite C
  classical
  let eC : (C → k) ≃ₗ[k] ∀ i : ι, ({ c // g c = i } → k) :=
    { toFun := fun v i c ↦ v c.val
      invFun := fun w c ↦ w (g c) ⟨c, rfl⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun w ↦ funext fun i ↦ funext fun ⟨c, hc⟩ ↦ by subst hc; rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eR : (R → k) ≃ₗ[k] ∀ i : ι, ({ r // f r = i } → k) :=
    { toFun := fun v i r ↦ v r.val
      invFun := fun w r ↦ w (f r) ⟨r, rfl⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun w ↦ funext fun i ↦ funext fun ⟨r, hr⟩ ↦ by subst hr; rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let blk (i : ι) :=
    M.submatrix (Subtype.val : { r // f r = i } → R) (Subtype.val : { c // g c = i } → C)
  let Φ : (∀ i : ι, ({ c // g c = i } → k)) →ₗ[k] ∀ i : ι, ({ r // f r = i } → k) :=
    LinearMap.pi fun i ↦ (blk i).mulVecLin.comp (LinearMap.proj i)
  have hcomm : eR.toLinearMap.comp M.mulVecLin = Φ.comp eC.toLinearMap := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ funext fun ⟨r, hr⟩ ↦ ?_
    change (∑ c : C, M r c * v c) = ∑ c : { c // g c = i }, M r c.val * v c.val
    symm
    have hbij : ∑ c : { c // g c = i }, M r c.val * v c.val =
        ∑ c ∈ Finset.univ.filter (fun c : C ↦ g c = i), M r c * v c :=
      Finset.sum_bij (fun c _ ↦ c.val)
        (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ c.val, c.property⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun c hc ↦ ⟨⟨c, (Finset.mem_filter.mp hc).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]
    exact Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ by
      have hne : f r ≠ g c := by
        rw [hr]; intro h; exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h.symm⟩)
      rw [hblock r c hne, zero_mul]
  have hrange : LinearMap.range Φ =
      Submodule.pi Set.univ fun i : ι ↦ LinearMap.range (blk i).mulVecLin := by
    ext w
    simp only [LinearMap.mem_range, Submodule.mem_pi, Set.mem_univ, forall_const]
    constructor
    · rintro ⟨v, rfl⟩ i; exact ⟨v i, rfl⟩
    · intro h; choose v hv using h; exact ⟨v, funext hv⟩
  rw [← Matrix.finrank_range_mulVecLin M]
  have hfin : Module.finrank k (LinearMap.range M.mulVecLin) =
      Module.finrank k (LinearMap.range Φ) := by
    have h1 : LinearMap.range (eR.toLinearMap.comp M.mulVecLin) =
        (LinearMap.range M.mulVecLin).map eR.toLinearMap := LinearMap.range_comp _ _
    have h2 : LinearMap.range (Φ.comp eC.toLinearMap) = LinearMap.range Φ :=
      LinearMap.range_comp_of_range_eq_top Φ eC.range
    rw [← h2, ← hcomm, h1]
    exact (Submodule.equivMapOfInjective eR.toLinearMap eR.injective _).finrank_eq
  rw [hfin, hrange]
  let ePi : (Submodule.pi Set.univ fun i : ι ↦ LinearMap.range (blk i).mulVecLin) ≃ₗ[k]
      ∀ i : ι, LinearMap.range (blk i).mulVecLin :=
    { toFun := fun ⟨w, hw⟩ i ↦ ⟨w i, hw i (Set.mem_univ i)⟩
      invFun := fun u ↦ ⟨fun i ↦ (u i).val, fun i _ ↦ (u i).property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [ePi.finrank_eq, Module.finrank_pi_fintype k]
  exact Finset.sum_congr rfl fun i _ ↦ Matrix.finrank_range_mulVecLin (blk i)

/-- Left multiplication by an involutive matrix preserves rank. -/
lemma rank_mul_of_sq_eq_one_left {k : Type u} [Field k] {m n : Type v}
    [Fintype m] [DecidableEq m] [Finite n]
    (D : Matrix m m k) (hD : D * D = 1) (A : Matrix m n k) :
    (D * A).rank = A.rank := by
  refine le_antisymm (Matrix.rank_mul_le_right D A) ?_
  calc A.rank = (D * (D * A)).rank := by rw [← Matrix.mul_assoc, hD, Matrix.one_mul]
    _ ≤ (D * A).rank := Matrix.rank_mul_le_right D (D * A)

/-- Right multiplication by an involutive matrix preserves rank. -/
lemma rank_mul_of_sq_eq_one_right {k : Type u} [Field k] {m n : Type v}
    [Fintype n] [DecidableEq n] (A : Matrix m n k) (D : Matrix n n k) (hD : D * D = 1) :
    (A * D).rank = A.rank := by
  refine le_antisymm (Matrix.rank_mul_le_left A D) ?_
  calc A.rank = ((A * D) * D).rank := by rw [Matrix.mul_assoc, hD, Matrix.mul_one]
    _ ≤ (A * D).rank := Matrix.rank_mul_le_left (A * D) D

/-- Reindexing rows and columns by equivalences preserves matrix rank. -/
lemma rank_submatrix_equiv_eq {k : Type u} [Field k] {m m' n n' : Type v}
    [Finite n] [Finite n'] (M : Matrix m n k) (em : m' ≃ m) (en : n' ≃ n) :
    (M.submatrix em en).rank = M.rank := by
  let _ := Fintype.ofFinite n
  let _ := Fintype.ofFinite n'
  rw [← Matrix.finrank_range_mulVecLin (M.submatrix em en), ← Matrix.finrank_range_mulVecLin M]
  let eC : (n' → k) ≃ₗ[k] (n → k) := LinearEquiv.funCongrLeft k k en.symm
  let eR : (m → k) ≃ₗ[k] (m' → k) := LinearEquiv.funCongrLeft k k em
  have hcomm : (M.submatrix em en).mulVecLin =
      eR.toLinearMap.comp (M.mulVecLin.comp eC.toLinearMap) := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    change ∑ j : n', M (em i) (en j) * v j = ∑ j : n, M (em i) j * v (en.symm j)
    refine Finset.sum_bij (fun j _ ↦ en j) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ en.injective h)
      (fun j _ ↦ ⟨en.symm j, Finset.mem_univ _, en.apply_symm_apply j⟩)
      (fun j _ ↦ by simp)
  rw [hcomm, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ eC.range]
  exact (Submodule.equivMapOfInjective eR.toLinearMap eR.injective _).finrank_eq.symm

/-- Structure constants of `DaniMainkar R G` with respect to `(basis R G).reindex toLex`. -/
def dmStructConst (R : Type u) [CommRing R] {V : Type u} [LinearOrder V]
    (G : SimpleGraph V) (i j l : V ⊕ₗ OrderedEdge G) : R :=
  match ofLex i, ofLex j, ofLex l with
  | Sum.inl a, Sum.inl b, Sum.inr e =>
    if a = e.val.1 ∧ b = e.val.2 then 1
    else if a = e.val.2 ∧ b = e.val.1 then -1
    else 0
  | _, _, _ => 0

/-- `dmStructConst` computes the bracket coordinates of `(basis R G).reindex toLex`. -/
lemma dmStructConst_spec (R : Type u) [CommRing R] {V : Type u} [Fintype V]
    [LinearOrder V] (G : SimpleGraph V) (i j l : V ⊕ₗ OrderedEdge G) :
    let b := (basis R G).reindex toLex
    b.repr ⁅b i, b j⁆ l = dmStructConst R G i j l := by
  intro b
  change (basis R G).repr ⁅basis R G (ofLex i), basis R G (ofLex j)⁆ (ofLex l) =
    dmStructConst R G i j l
  cases hi : ofLex i with
  | inr e₁ => simp [dmStructConst, basis_inr, hi]
  | inl a =>
    cases hj : ofLex j with
    | inr e₂ => simp [dmStructConst, basis_inr, hj]
    | inl c =>
      cases hl : ofLex l with
      | inl v => simp [dmStructConst, basis_inl, bracket_vert, hi, hj, hl]
      | inr e =>
        simp only [basis_inl, basis_repr_inr, bracket_edge, vertGen_vert, Pi.single_apply,
          dmStructConst, hi, hj, hl]
        have hne : e.val.1 ≠ e.val.2 := ne_of_lt e.property.1
        by_cases h1 : a = e.val.1 ∧ c = e.val.2
        · simp [h1.1, h1.2, hne, hne.symm]
        · rw [ite_eq_right h1]
          by_cases h2 : a = e.val.2 ∧ c = e.val.1
          · simp [h2.1, h2.2, hne, hne.symm]
          · rw [ite_eq_right h2]
            by_cases ha1 : e.val.1 = a
            · have hc2 : e.val.2 ≠ c := fun h ↦ h1 ⟨ha1.symm, h.symm⟩
              have h2a : e.val.2 ≠ a := fun h ↦ hne (ha1.trans h.symm)
              simp only [ha1, hc2, h2a, ↓reduceIte, mul_ite, mul_one, mul_zero, ite_self, sub_self]
            · by_cases ha2 : e.val.2 = a
              · have hc1 : e.val.1 ≠ c := fun h ↦ h2 ⟨ha2.symm, h.symm⟩
                have h1a : e.val.1 ≠ a := fun h ↦ hne (h.trans ha2.symm)
                simp only [ha2, hc1, h1a, ↓reduceIte, mul_ite, mul_one, mul_zero, ite_self,
                  sub_self]
              · simp [ha1, ha2]

/-- Every nonzero entry of `ceDiffMatrix (dmStructConst k G)` preserves `subsetWeightLex`. -/
lemma dmDiffMatrix_wt_eq {k : Type u} [CommRing k] {V : Type u} [Finite V]
    [LinearOrder V] (G : SimpleGraph V) (p : ℕ)
    (T : CochainIdx (V ⊕ₗ OrderedEdge G) (p + 1))
    (S : CochainIdx (V ⊕ₗ OrderedEdge G) p)
    (hne : ceDiffMatrix (dmStructConst k G) p T S ≠ 0) :
    subsetWeightLex G T.val = subsetWeightLex G S.val := by
  let _ := Fintype.ofFinite V
  let _ : DecidableEq (V ⊕ₗ OrderedEdge G) := LinearOrder.toDecidableEq
  rw [ceDiffMatrix_eq_sum] at hne
  obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  dsimp only at hq
  split_ifs at hq with hsub
  · obtain ⟨l, hl, hlnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    let tOrd := T.val.orderEmbOfFin T.property
    let a0 := tOrd q.val.1
    let b0 := tOrd q.val.2
    have hc : dmStructConst k G a0 b0 l ≠ 0 := fun hz ↦ hlnz (by rw [hz, mul_zero])
    have hwt_ab : genWeight G (ofLex a0) + genWeight G (ofLex b0) = genWeight G (ofLex l) := by
      dsimp only [dmStructConst] at hc
      cases ha : ofLex a0 <;> cases hb : ofLex b0 <;> cases hl' : ofLex l <;>
        simp [ha, hb, hl', genWeight] at hc ⊢
    have haT : a0 ∈ T.val := Finset.orderEmbOfFin_mem T.val T.property q.val.1
    have hbT : b0 ∈ T.val := Finset.orderEmbOfFin_mem T.val T.property q.val.2
    have hab : a0 ≠ b0 := fun h ↦ ne_of_lt q.property (tOrd.injective h)
    have hT_wt : subsetWeightLex G T.val =
        genWeight G (ofLex a0) + genWeight G (ofLex b0) +
          subsetWeightLex G ((T.val.erase a0).erase b0) := by
      unfold subsetWeightLex
      rw [← Finset.sum_erase_add T.val _ haT,
        ← Finset.sum_erase_add (T.val.erase a0) _ (Finset.mem_erase.mpr ⟨hab.symm, hbT⟩)]
      omega
    have hrest_sub : (T.val.erase a0).erase b0 ⊆ S.val := by
      intro x hx; exact hsub (by convert hx)
    have hlS : l ∈ S.val := (Finset.mem_sdiff.mp hl).1
    have hl_not : l ∉ (T.val.erase a0).erase b0 := fun hx ↦
      (Finset.mem_sdiff.mp hl).2 (by convert hx)
    have hS_eq : S.val = insert l ((T.val.erase a0).erase b0) := by
      symm
      refine Finset.eq_of_subset_of_card_le (Finset.insert_subset hlS hrest_sub) ?_
      rw [Finset.card_insert_of_notMem hl_not,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hbT⟩),
        Finset.card_erase_of_mem haT, T.property, S.property]
      have hp : 1 ≤ p := by have := q.val.2.isLt; have := q.property; omega
      omega
    have hS_wt : subsetWeightLex G S.val =
        genWeight G (ofLex l) + subsetWeightLex G ((T.val.erase a0).erase b0) := by
      unfold subsetWeightLex; rw [hS_eq, Finset.sum_insert hl_not]
    omega
  · simp at hq

/-- `OrderedEdge G` has the same cardinality as `G.edgeFinset`. -/
lemma card_orderedEdge_eq_card_edgeFinset {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card (OrderedEdge G) = G.edgeFinset.card := by
  rw [← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun e ↦ ⟨s(e.val.1, e.val.2), SimpleGraph.mem_edgeFinset.mpr e.property.2⟩
      invFun := fun s ↦
        let p := s.val.out
        if h : p.1 < p.2 then
          ⟨p, h, by
            have hmem := s.property
            have hout : s(p.1, p.2) = s.val := s.val.out_eq
            rw [SimpleGraph.mem_edgeFinset, ← hout] at hmem
            exact hmem⟩
        else
          ⟨(p.2, p.1), lt_of_le_of_ne (not_lt.mp h) (fun heq ↦ by
            have hmem := s.property
            have hout : s(p.1, p.2) = s.val := s.val.out_eq
            rw [SimpleGraph.mem_edgeFinset, ← hout] at hmem
            have hp : p.2 = p.1 := heq
            exact G.loopless.irrefl p.1 (by simp [hp] at hmem)), by
            have hmem := s.property
            have hout : s(p.1, p.2) = s.val := s.val.out_eq
            rw [SimpleGraph.mem_edgeFinset, ← hout] at hmem
            exact hmem.symm⟩
      left_inv := fun e ↦ by
        have hout : s(s(e.val.1, e.val.2).out.1, s(e.val.1, e.val.2).out.2) =
            s(e.val.1, e.val.2) := s(e.val.1, e.val.2).out_eq
        rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hp : s(e.val.1, e.val.2).out = e.val := Prod.ext h1 h2
          apply Subtype.ext; dsimp only
          split_ifs with hlt
          · exact hp
          · exfalso; apply hlt
            rw [h1, h2]; exact e.property.1
        · have hp : s(e.val.1, e.val.2).out = (e.val.2, e.val.1) := Prod.ext h1 h2
          apply Subtype.ext; dsimp only
          split_ifs with hlt
          · exfalso
            have hlt' : e.val.2 < e.val.1 := by simpa [h1, h2] using hlt
            exact not_lt_of_ge e.property.1.le hlt'
          · exact Prod.ext h2 h1
      right_inv := fun s ↦ by
        apply Subtype.ext; dsimp only
        have hout : s(s.val.out.1, s.val.out.2) = s.val := s.val.out_eq
        split_ifs
        · exact hout
        · exact Sym2.eq_swap.trans hout }

/-- Complement equivalence `S ↦ Sᶜ` between `CochainIdx I m` and `CochainIdx I (|I| - m)`. -/
def complIdx {I : Type u} [Fintype I] [DecidableEq I] {m : ℕ}
    (hm : m ≤ Fintype.card I) : CochainIdx I m ≃ CochainIdx I (Fintype.card I - m) where
  toFun S := ⟨S.valᶜ, by rw [Finset.card_compl, S.property]⟩
  invFun T := ⟨T.valᶜ, by rw [Finset.card_compl, T.property]; omega⟩
  left_inv S := Subtype.ext (compl_compl S.val)
  right_inv T := Subtype.ext (compl_compl T.val)

/-- Image submodule entering degree `p` of a cochain complex (`⊥` at `p = 0`). -/
def essHomologyPrevImage {k : Type u} [Field k]
    (K : CochainComplex (ModuleCat.{u} k) ℕ) : (p : ℕ) → Submodule k (K.X p)
  | 0 => ⊥
  | q + 1 => LinearMap.range (K.d q (q + 1)).hom

/-- Reindexing of `K.homology p` to `ker d_p ⧸ im d_{p-1}`. -/
noncomputable def essHomologyEquivQuotient {k : Type u} [Field k]
    (K : CochainComplex (ModuleCat.{u} k) ℕ) (p : ℕ) :
    K.homology p ≃ₗ[k]
      (LinearMap.ker (K.d p (p + 1)).hom ⧸
        (essHomologyPrevImage K p).comap (LinearMap.ker (K.d p (p + 1)).hom).subtype) := by
  cases p with
  | zero =>
    let Sc := K.sc' ((ComplexShape.up ℕ).prev 0) 0 1
    let e1 : K.homology 0 ≃ₗ[k]
        (LinearMap.ker Sc.g.hom ⧸ LinearMap.range Sc.moduleCatToCycles) :=
      (CategoryTheory.ShortComplex.homologyMapIso
        (K.isoSc' ((ComplexShape.up ℕ).prev 0) 0 1 rfl ((ComplexShape.up ℕ).next_eq' rfl)) ≪≫
        Sc.moduleCatHomologyIso).toLinearEquiv
    have hsub : LinearMap.range Sc.moduleCatToCycles =
        (essHomologyPrevImage K 0).comap (LinearMap.ker (K.d 0 1).hom).subtype := by
      have hprev : ¬(ComplexShape.up ℕ).Rel ((ComplexShape.up ℕ).prev 0) 0 := by
        intro h; have : (ComplexShape.up ℕ).prev 0 + 1 = 0 := h; omega
      have hcomp : (LinearMap.ker Sc.g.hom).subtype.comp Sc.moduleCatToCycles = Sc.f.hom := rfl
      ext ⟨z, _⟩
      constructor
      · rintro ⟨x, hx⟩
        have hx' : Sc.f.hom x = z := by rw [← hcomp]; exact congrArg Subtype.val hx
        change (K.d ((ComplexShape.up ℕ).prev 0) 0).hom x = z at hx'
        rw [K.shape _ _ hprev] at hx'; exact hx'.symm
      · intro hz0; exact ⟨0, Subtype.ext (by rw [map_zero]; exact hz0.symm)⟩
    exact e1.trans (Submodule.quotEquivOfEq _ _ hsub)
  | succ q =>
    let Sc := K.sc' q (q + 1) (q + 2)
    let e1 : K.homology (q + 1) ≃ₗ[k]
        (LinearMap.ker Sc.g.hom ⧸ LinearMap.range Sc.moduleCatToCycles) :=
      (CategoryTheory.ShortComplex.homologyMapIso
        (K.isoSc' q (q + 1) (q + 2) ((ComplexShape.up ℕ).prev_eq' rfl)
          ((ComplexShape.up ℕ).next_eq' rfl)) ≪≫ Sc.moduleCatHomologyIso).toLinearEquiv
    have hsub : LinearMap.range Sc.moduleCatToCycles =
        (essHomologyPrevImage K (q + 1)).comap
          (LinearMap.ker (K.d (q + 1) (q + 2)).hom).subtype := by
      have hcomp : (LinearMap.ker Sc.g.hom).subtype.comp Sc.moduleCatToCycles = Sc.f.hom := rfl
      ext ⟨z, _⟩
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨x, by
          have := congrArg Subtype.val hx
          exact (LinearMap.congr_fun hcomp x).symm.trans this⟩
      · rintro ⟨x, hx⟩
        exact ⟨x, Subtype.ext (by
          change ((LinearMap.ker Sc.g.hom).subtype.comp Sc.moduleCatToCycles) x = z
          rw [hcomp]; exact hx)⟩
    exact e1.trans (Submodule.quotEquivOfEq _ _ hsub)

/-- Index set of essential `p`-cochain basis elements of `H` with respect to `e`. -/
abbrev EssIdxOf {W I : Type u} [Fintype W] [LinearOrder W]
    (H : SimpleGraph W) (e : I ≃ W ⊕ OrderedEdge H) (p : ℕ) :=
  { S : CochainIdx I p // S.val.biUnion (fun x ↦ genSupport H (e x)) = Finset.univ }

/-- Essential differential matrix obtained by restricting `ceDiffMatrix c p` to `EssIdxOf`. -/
def essDiffMatrixOf {k : Type u} [CommRing k] {W I : Type u} [Fintype W] [LinearOrder W]
    [LinearOrder I] (H : SimpleGraph W) (e : I ≃ W ⊕ OrderedEdge H)
    (c : I → I → I → k) (p : ℕ) :
    Matrix (EssIdxOf H e (p + 1)) (EssIdxOf H e p) k :=
  (ceDiffMatrix c p).submatrix Subtype.val Subtype.val

/-- Helper proving `basisCochain b S.val ∈ supportCochain k H Finset.univ p`. -/
lemma basisCochain_mem_support {k : Type u} [Field k] {W I : Type u} [Fintype W]
    [LinearOrder W] [Finite I] [LinearOrder I]
    (H : SimpleGraph W) (e : I ≃ W ⊕ OrderedEdge H)
    (b : Module.Basis I k (DaniMainkar k H)) (hb : ∀ i, b i = genElem k H (e i))
    (p : ℕ) (S : EssIdxOf H e p) :
    basisCochain b S.val ∈ supportCochain k H Finset.univ p := by
  let _ := Fintype.ofFinite I
  intro f hf
  have hbf : b ∘ e.symm ∘ f = genElem k H ∘ f := funext fun i ↦ by
    change b (e.symm (f i)) = genElem k H (f i); rw [hb, e.apply_symm_apply]
  rw [← hbf]
  have hne : Finset.univ.image (e.symm ∘ f) ≠ S.val.val := by
    intro heq; apply hf; rw [← S.property, ← heq]
    ext v
    simp only [tupleSupport, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Function.comp_apply]
    constructor
    · rintro ⟨i, hv⟩; exact ⟨e.symm (f i), ⟨i, rfl⟩, by rwa [e.apply_symm_apply]⟩
    · rintro ⟨_, ⟨i, rfl⟩, hv⟩; exact ⟨i, by rwa [e.apply_symm_apply] at hv⟩
  by_cases hinj : Function.Injective f
  · let T : CochainIdx I p :=
      ⟨Finset.univ.image (e.symm ∘ f), by
        rw [Finset.card_image_of_injective _ (e.symm.injective.comp hinj), Finset.card_fin]⟩
    have hTS : S.val ≠ T := fun h ↦ hne (congrArg Subtype.val h).symm
    have hrange : ∀ i, e.symm (f i) ∈ Set.range (T.val.orderEmbOfFin T.property) := fun i ↦ by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    let g : Fin p → Fin p := fun i ↦ Classical.choose (hrange i)
    have hg : ∀ i, T.val.orderEmbOfFin T.property (g i) = e.symm (f i) :=
      fun i ↦ Classical.choose_spec (hrange i)
    let σ : Equiv.Perm (Fin p) := Equiv.ofBijective g
      (Finite.injective_iff_bijective.mp fun i j hij ↦
        e.symm.injective.comp hinj (by dsimp only [Function.comp_apply]; rw [← hg i, ← hg j, hij]))
    have hcomp : b ∘ e.symm ∘ f = (b ∘ T.val.orderEmbOfFin T.property) ∘ σ := by
      funext i; simp [σ, hg]
    rw [hcomp, (basisCochain b S.val).map_perm, basisCochain_apply_orderEmbOfFin,
      ite_eq_right hTS]
    exact smul_zero (A := TrivialLieModule k (DaniMainkar k H) k) _
  · unfold Function.Injective at hinj; push Not at hinj
    obtain ⟨i, j, hij, hne'⟩ := hinj
    exact (basisCochain b S.val).map_eq_zero_of_eq _ (i := i) (j := j) (by simp [hij]) hne'

/-- Evaluation of a finite linear combination of `basisCochain`s on an ordered basis tuple. -/
lemma eval_sum_basisCochain {k : Type u} [Field k] {L I : Type u}
    [LieRing L] [LieAlgebra k L] [Finite I] [LinearOrder I]
    {ι : Type u} [Fintype ι] (b : Module.Basis I k L) {p : ℕ}
    (idx : ι → CochainIdx I p) (g : ι → k) (T : CochainIdx I p) :
    (∑ i : ι, g i • basisCochain b (idx i)) (b ∘ T.val.orderEmbOfFin T.property) =
      ∑ i : ι, g i * (if idx i = T then (1 : k) else 0) := by
  let _ := Fintype.ofFinite I
  classical
  have hsum : ∀ (s : Finset ι),
      (∑ i ∈ s, g i • basisCochain b (idx i)) (b ∘ T.val.orderEmbOfFin T.property) =
        ∑ i ∈ s, g i * (if idx i = T then (1 : k) else 0) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp; rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih,
        smul_apply, basisCochain_apply_orderEmbOfFin]
      rfl
  exact hsum Finset.univ

/-- Equivalence identifying `supportCochain k H Finset.univ p` with `EssIdxOf H e p → k`. -/
noncomputable def essEquivFunOf {k : Type u} [Field k] {W I : Type u} [Fintype W]
    [LinearOrder W] [Fintype I] [LinearOrder I]
    (H : SimpleGraph W) (e : I ≃ W ⊕ OrderedEdge H)
    (b : Module.Basis I k (DaniMainkar k H)) (hb : ∀ i, b i = genElem k H (e i)) (p : ℕ) :
    supportCochain k H Finset.univ p ≃ₗ[k] (EssIdxOf H e p → k) := by
  classical
  let toK : TrivialLieModule k (DaniMainkar k H) k →ₗ[k] k :=
    { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine
    { toFun := fun α S ↦ toK (α.val (b ∘ S.val.val.orderEmbOfFin S.val.property))
      invFun := fun g ↦
        ⟨∑ S : EssIdxOf H e p, g S • basisCochain b S.val,
          Submodule.sum_mem _ fun S _ ↦
            Submodule.smul_mem _ _ (basisCochain_mem_support H e b hb p S)⟩
      left_inv := fun α ↦ Subtype.ext <| cochain_eq_of_eq_on_orderEmbOfFin b fun T ↦ by
        dsimp only
        rw [eval_sum_basisCochain b Subtype.val
          (fun S ↦ toK (α.val (b ∘ S.val.val.orderEmbOfFin S.val.property))) T]
        by_cases hT : T.val.biUnion (fun x ↦ genSupport H (e x)) = Finset.univ
        · rw [Finset.sum_eq_single ⟨T, hT⟩
            (fun S _ hST ↦ by simp [show S.val ≠ T from fun h ↦ hST (Subtype.ext h)])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp only [↓reduceIte, mul_one]; rfl
        · rw [Finset.sum_eq_zero fun S _ ↦ by
            simp [show S.val ≠ T from fun h ↦ hT (h ▸ S.property)]]
          have hsupp : tupleSupport H (e ∘ T.val.orderEmbOfFin T.property) ≠ Finset.univ := by
            intro hEq; apply hT; rw [← hEq]; ext v
            simp only [tupleSupport, Finset.mem_biUnion, Finset.mem_univ, true_and,
              Function.comp_apply]
            constructor
            · rintro ⟨x, hx, hv⟩
              have hx' : x ∈ Set.range (T.val.orderEmbOfFin T.property) := by
                rw [Finset.range_orderEmbOfFin]; exact hx
              obtain ⟨i, rfl⟩ := hx'; exact ⟨i, hv⟩
            · rintro ⟨i, hv⟩
              exact ⟨T.val.orderEmbOfFin T.property i,
                Finset.orderEmbOfFin_mem T.val T.property i, hv⟩
          have hbf : b ∘ T.val.orderEmbOfFin T.property =
              genElem k H ∘ (e ∘ T.val.orderEmbOfFin T.property) :=
            funext fun i ↦ hb (T.val.orderEmbOfFin T.property i)
          rw [hbf, α.property _ hsupp]; rfl
      right_inv := fun g ↦ funext fun T ↦ by
        change toK ((∑ S : EssIdxOf H e p, g S • basisCochain b S.val)
          (b ∘ T.val.val.orderEmbOfFin T.val.property)) = g T
        rw [eval_sum_basisCochain b Subtype.val g T.val]
        rw [Finset.sum_eq_single T
          (fun S _ hST ↦ by simp [show S.val ≠ T.val from fun h ↦ hST (Subtype.ext h)])
          (fun h ↦ absurd (Finset.mem_univ T) h)]
        simp only [↓reduceIte, mul_one]; rfl
      map_add' := fun _ _ ↦ funext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ funext fun _ ↦ rfl }

/-- Matrix-rank formula for essential Betti numbers `β_p(H)` in any linearly ordered basis
compatible with `genElem` via `e : I ≃ W ⊕ OrderedEdge H`. -/
lemma essentialBetti_eq_rank_formula_of_equiv {k : Type u} [Field k] {W I : Type u}
    [Fintype W] [LinearOrder W] [Fintype I] [LinearOrder I]
    (H : SimpleGraph W) (e : I ≃ W ⊕ OrderedEdge H)
    (b : Module.Basis I k (DaniMainkar k H)) (hb : ∀ i, b i = genElem k H (e i))
    (c : I → I → I → k) (hc : ∀ i j l, b.repr ⁅b i, b j⁆ l = c i j l) (p : ℕ) :
    essentialBetti k H p =
      Fintype.card (EssIdxOf H e p) - (essDiffMatrixOf H e c p).rank -
        match p with | 0 => 0 | q + 1 => (essDiffMatrixOf H e c q).rank := by
  classical
  let K := supportCochainComplex k H Finset.univ
  let eF (q : ℕ) := essEquivFunOf H e b hb q
  have hcomm : ∀ q : ℕ,
      (eF (q + 1)).toLinearMap.comp (supportDifferential k H Finset.univ q) =
        (essDiffMatrixOf H e c q).mulVecLin.comp (eF q).toLinearMap := fun q ↦ by
    refine LinearMap.ext fun α ↦ funext fun T ↦ ?_
    have hα : α.val = ∑ S : EssIdxOf H e q, eF q α S • basisCochain b S.val :=
      congrArg Subtype.val ((eF q).left_inv α).symm
    have hmul : ∀ v : EssIdxOf H e q → k,
        (essDiffMatrixOf H e c q).mulVec v T =
          ∑ S : EssIdxOf H e q, ceDiffMatrix c q T.val S.val * v S := fun _ ↦ rfl
    change (LieModule.Cohomology.ceDifferential k (DaniMainkar k H)
        (TrivialLieModule k (DaniMainkar k H) k) q α.val)
        (b ∘ T.val.val.orderEmbOfFin T.val.property) =
      (essDiffMatrixOf H e c q).mulVec (eF q α) T
    rw [hmul, hα, map_sum]
    have hsum_eval : ∀ s : Finset (EssIdxOf H e q),
        (∑ S ∈ s, LieModule.Cohomology.ceDifferential k (DaniMainkar k H)
            (TrivialLieModule k (DaniMainkar k H) k) q (eF q α S • basisCochain b S.val))
          (b ∘ T.val.val.orderEmbOfFin T.val.property) =
        ∑ S ∈ s, ceDiffMatrix c q T.val S.val * eF q α S := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp; rfl
      | insert S s hS ih =>
        rw [Finset.sum_insert hS, Finset.sum_insert hS, add_apply, ih,
          map_smul, smul_apply]
        have hS_repr := LinearMap.congr_fun (ceDiffMatrix_toLin_eq b c hc q)
          (cochainBasis b q S.val)
        have h1 := congrArg (fun x ↦ (cochainBasis b (q + 1)).repr x T.val) hS_repr
        rw [Matrix.toLin_self] at h1
        have hsum_apply : ∀ (t : Finset (CochainIdx I (q + 1)))
            (g : CochainIdx I (q + 1) → CochainIdx I (q + 1) →₀ k),
            (∑ x ∈ t, g x) T.val = ∑ x ∈ t, g x T.val := fun t g ↦ by
          induction t using Finset.cons_induction <;> simp [*]
        rw [map_sum, hsum_apply, Finset.sum_eq_single_of_mem T.val (Finset.mem_univ T.val)
          (fun x _ hxT ↦ by simp [hxT])] at h1
        simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
          mul_one, Finsupp.single_eq_same] at h1
        rw [cochainBasis_repr b (q + 1) _ T.val] at h1
        have hentry : (LieModule.Cohomology.ceDifferential k (DaniMainkar k H)
            (TrivialLieModule k (DaniMainkar k H) k) q (basisCochain b S.val))
            (b ∘ T.val.val.orderEmbOfFin T.val.property) = ceDiffMatrix c q T.val S.val := by
          rw [← cochainBasis_apply b q S.val]; exact h1.symm
        rw [hentry]; change eF q α S * _ + _ = _ * eF q α S + _; ring
    exact hsum_eval Finset.univ
  have hrank_d : ∀ q : ℕ,
      Module.finrank k (LinearMap.range (supportDifferential k H Finset.univ q)) =
        (essDiffMatrixOf H e c q).rank := fun q ↦ by
    have h1 : LinearMap.range
        ((eF (q + 1)).toLinearMap.comp (supportDifferential k H Finset.univ q)) =
        (LinearMap.range (supportDifferential k H Finset.univ q)).map (eF (q + 1)).toLinearMap :=
      LinearMap.range_comp _ _
    have h2 : LinearMap.range ((essDiffMatrixOf H e c q).mulVecLin.comp (eF q).toLinearMap) =
        LinearMap.range (essDiffMatrixOf H e c q).mulVecLin :=
      LinearMap.range_comp_of_range_eq_top _ (eF q).range
    rw [← Matrix.finrank_range_mulVecLin, ← h2, ← hcomm q, h1]
    exact (Submodule.equivMapOfInjective (eF (q + 1)).toLinearMap
      (eF (q + 1)).injective _).finrank_eq
  have _ : ∀ q, Module.Finite k (supportCochain k H Finset.univ q) :=
    fun q ↦ Module.Finite.equiv (eF q).symm
  have _ : ∀ q, Module.Finite k (K.X q) := fun q ↦ Module.Finite.equiv (eF q).symm
  have hdim : Module.finrank k (supportCochain k H Finset.univ p) =
      Fintype.card (EssIdxOf H e p) := by
    rw [(eF p).finrank_eq, Module.finrank_pi k]
  have hrn := LinearMap.finrank_range_add_finrank_ker (supportDifferential k H Finset.univ p)
  have hd_eq : ∀ q, (K.d q (q + 1)).hom = supportDifferential k H Finset.univ q := fun q ↦ by
    dsimp only [K]; rw [supportCochainComplex_d]; rfl
  change Module.finrank k (K.homology p) = _
  rw [(essHomologyEquivQuotient K p).finrank_eq]
  cases p with
  | zero =>
    have hbot : (essHomologyPrevImage K 0).comap (LinearMap.ker (K.d 0 1).hom).subtype = ⊥ := by
      ext ⟨x, _⟩; simp [essHomologyPrevImage]
    rw [hbot, (Submodule.quotEquivOfEqBot _ rfl).finrank_eq, hd_eq 0]
    have h0 := hrank_d 0
    have hrn0 : Module.finrank k (LinearMap.range (supportDifferential k H Finset.univ 0)) +
        Module.finrank k (LinearMap.ker (supportDifferential k H Finset.univ 0)) =
        Module.finrank k (supportCochain k H Finset.univ 0) := hrn
    rw [h0, hdim] at hrn0
    change Module.finrank k (LinearMap.ker (supportDifferential k H Finset.univ 0)) =
      Fintype.card (EssIdxOf H e 0) - (essDiffMatrixOf H e c 0).rank - 0
    omega
  | succ q =>
    have hsub : LinearMap.range (K.d q (q + 1)).hom ≤ LinearMap.ker (K.d (q + 1) (q + 2)).hom := by
      rintro _ ⟨x, rfl⟩
      exact LinearMap.congr_fun
        (congrArg ModuleCat.Hom.hom (K.d_comp_d q (q + 1) (q + 2))) x
    have hfin_q := Submodule.finrank_quotient_add_finrank
      ((essHomologyPrevImage K (q + 1)).comap
        (LinearMap.ker (K.d (q + 1) (q + 2)).hom).subtype)
    have hcomap : Module.finrank k
        ((essHomologyPrevImage K (q + 1)).comap
          (LinearMap.ker (K.d (q + 1) (q + 2)).hom).subtype) =
        Module.finrank k (LinearMap.range (K.d q (q + 1)).hom) := by
      have hmap : ((essHomologyPrevImage K (q + 1)).comap
            (LinearMap.ker (K.d (q + 1) (q + 2)).hom).subtype).map
          (LinearMap.ker (K.d (q + 1) (q + 2)).hom).subtype =
          LinearMap.range (K.d q (q + 1)).hom := by
        rw [Submodule.map_comap_eq, Submodule.range_subtype, essHomologyPrevImage,
          inf_eq_right.mpr hsub]
      rw [← hmap]
      exact (Submodule.equivMapOfInjective _ Subtype.val_injective _).finrank_eq
    rw [hcomap] at hfin_q
    have hrn1 : Module.finrank k (LinearMap.range (K.d (q + 1) (q + 2)).hom) +
        Module.finrank k (LinearMap.ker (K.d (q + 1) (q + 2)).hom) =
        Fintype.card (EssIdxOf H e (q + 1)) := by
      rw [hd_eq (q + 1)]; exact hrn.trans hdim
    have h1 : Module.finrank k (LinearMap.range (K.d q (q + 1)).hom) =
        (essDiffMatrixOf H e c q).rank := by rw [hd_eq q]; exact hrank_d q
    have h2 : Module.finrank k (LinearMap.range (K.d (q + 1) (q + 2)).hom) =
        (essDiffMatrixOf H e c (q + 1)).rank := by rw [hd_eq (q + 1)]; exact hrank_d (q + 1)
    change Module.finrank k (LinearMap.ker (K.d (q + 1) (q + 2)).hom ⧸
        (essHomologyPrevImage K (q + 1)).comap
          (LinearMap.ker (K.d (q + 1) (q + 2)).hom).subtype) =
      Fintype.card (EssIdxOf H e (q + 1)) - (essDiffMatrixOf H e c (q + 1)).rank -
        (essDiffMatrixOf H e c q).rank
    omega

/-- Position of `A.orderEmbOfFin hA i` inside `A` equals `i.val`. -/
lemma card_filter_lt_orderEmbOfFin {I : Type*} [LinearOrder I] {m : ℕ}
    (A : Finset I) (hA : A.card = m) (i : Fin m) :
    (A.filter (· < A.orderEmbOfFin hA i)).card = i.val := by
  have heq : A.filter (· < A.orderEmbOfFin hA i) =
      (Finset.univ.filter (fun j : Fin m ↦ j < i)).image (A.orderEmbOfFin hA) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxA, hlt⟩
      obtain ⟨j, rfl⟩ := (Finset.range_orderEmbOfFin A hA ▸ hxA :
        x ∈ Set.range (A.orderEmbOfFin hA))
      exact ⟨j, (A.orderEmbOfFin hA).lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨j, hji, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem A hA j, (A.orderEmbOfFin hA).strictMono hji⟩
  rw [heq, Finset.card_image_of_injective _ (A.orderEmbOfFin hA).injective]
  have hfin : (Finset.univ.filter fun j : Fin m ↦ j < i) = Finset.Iio i := by ext j; simp
  rw [hfin, Fin.card_Iio]

/-- Abstract support characterization for nonzero entries of `ceDiffMatrix` over any linear
order (avoids `DecidableEq`/`LT` diamonds on concrete index types). -/
lemma ceDiffMatrix_ne_zero_elim {k : Type u} [CommRing k] {I : Type u} [LinearOrder I]
    (c : I → I → I → k) (p : ℕ) (T : CochainIdx I (p + 1)) (S : CochainIdx I p)
    (hne : ceDiffMatrix c p T S ≠ 0) :
    ∃ a b l : I, a ∈ T.val ∧ b ∈ T.val ∧ a < b ∧ l ∈ S.val ∧ c a b l ≠ 0 ∧
      ∀ x, (x ∈ T.val ∧ x ≠ a ∧ x ≠ b) ↔ (x ∈ S.val ∧ x ≠ l) := by
  rw [ceDiffMatrix_eq_sum] at hne
  obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  dsimp only at hq
  split_ifs at hq with hsub
  · obtain ⟨l, hl, hlnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    let a := T.val.orderEmbOfFin T.property q.val.1
    let b := T.val.orderEmbOfFin T.property q.val.2
    have haT : a ∈ T.val := Finset.orderEmbOfFin_mem T.val T.property q.val.1
    have hbT : b ∈ T.val := Finset.orderEmbOfFin_mem T.val T.property q.val.2
    have hab : a < b := (T.val.orderEmbOfFin T.property).strictMono q.property
    have hlS : l ∈ S.val := (Finset.mem_sdiff.mp hl).1
    have hl_not : l ∉ (T.val.erase a).erase b := (Finset.mem_sdiff.mp hl).2
    have hrest : (T.val.erase a).erase b = S.val.erase l := by
      refine Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨hsub, hl_not⟩) ?_
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne_of_gt hab, hbT⟩),
        Finset.card_erase_of_mem haT, Finset.card_erase_of_mem hlS, T.property, S.property]
      omega
    refine ⟨a, b, l, haT, hbT, hab, hlS, fun hz ↦ hlnz (by rw [hz, mul_zero]), fun x ↦ ?_⟩
    have hx := Finset.ext_iff.mp hrest x
    simp only [Finset.mem_erase] at hx
    tauto
  · simp at hq

/-- Abstract exact formula for `ceDiffMatrix c p T S` when a unique triple `(a, b, l)` matches
the deletion/insertion pattern (avoids `DecidableEq`/`LT` diamonds on concrete index types). -/
lemma ceDiffMatrix_apply_of_unique_triple {k : Type u} [CommRing k] {I : Type u} [LinearOrder I]
    (c : I → I → I → k) (p : ℕ) (T : CochainIdx I (p + 1)) (S : CochainIdx I p)
    (a b l : I) (haT : a ∈ T.val) (hbT : b ∈ T.val) (hab : a < b) (hlS : l ∈ S.val)
    (hrest : ∀ x, (x ∈ T.val ∧ x ≠ a ∧ x ≠ b) ↔ (x ∈ S.val ∧ x ≠ l))
    (huniq : ∀ u w x, u ∈ T.val → w ∈ T.val → u < w → x ∈ S.val →
      (∀ y, (y ∈ T.val ∧ y ≠ u ∧ y ≠ w) ↔ (y ∈ S.val ∧ y ≠ x)) →
      c u w x ≠ 0 → u = a ∧ w = b ∧ x = l) :
    ceDiffMatrix c p T S =
      (-1 : k) ^ ((T.val.filter (· < a)).card + (T.val.filter (· < b)).card +
        (S.val.filter (· < l)).card) * c a b l := by
  have ha_r : a ∈ Set.range (T.val.orderEmbOfFin T.property) := by
    rw [Finset.range_orderEmbOfFin]; exact haT
  have hb_r : b ∈ Set.range (T.val.orderEmbOfFin T.property) := by
    rw [Finset.range_orderEmbOfFin]; exact hbT
  obtain ⟨ia, hia⟩ := ha_r; obtain ⟨ib, hib⟩ := hb_r
  have hiab : ia < ib :=
    (T.val.orderEmbOfFin T.property).lt_iff_lt.mp (by rw [hia, hib]; exact hab)
  let q₀ : { q : Fin (p + 1) × Fin (p + 1) // q.1 < q.2 } := ⟨(ia, ib), hiab⟩
  rw [ceDiffMatrix_eq_sum, Finset.sum_eq_single q₀]
  · dsimp only [q₀]; rw [hia, hib]
    have hreq : (T.val.erase a).erase b = S.val.erase l := by
      ext x; simp only [Finset.mem_erase]; have := hrest x; tauto
    rw [hreq, ite_eq_left (Finset.erase_subset l S.val)]
    have hsd : S.val \ S.val.erase l = {l} := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
      exact ⟨fun ⟨hxS, h⟩ ↦ by by_contra hne; exact h ⟨hne, hxS⟩,
        fun hx ↦ by subst hx; exact ⟨hlS, fun ⟨hne, _⟩ ↦ hne rfl⟩⟩
    rw [hsd, Finset.sum_singleton, ← hia, ← hib,
      ← card_filter_lt_orderEmbOfFin T.val T.property ia,
      ← card_filter_lt_orderEmbOfFin T.val T.property ib, hia, hib, ← pow_add]
  · intro q _ hqne; dsimp only; split_ifs with hsub
    · refine Finset.sum_eq_zero fun x hx ↦ ?_
      by_cases hcx : c (T.val.orderEmbOfFin T.property q.val.1)
          (T.val.orderEmbOfFin T.property q.val.2) x = 0
      · rw [hcx, mul_zero]
      · exfalso
        let u := T.val.orderEmbOfFin T.property q.val.1
        let w := T.val.orderEmbOfFin T.property q.val.2
        have huT : u ∈ T.val := Finset.orderEmbOfFin_mem T.val T.property q.val.1
        have hwT : w ∈ T.val := Finset.orderEmbOfFin_mem T.val T.property q.val.2
        have huw : u < w := (T.val.orderEmbOfFin T.property).strictMono q.property
        have hxS : x ∈ S.val := (Finset.mem_sdiff.mp hx).1
        have hx_not : x ∉ (T.val.erase u).erase w := (Finset.mem_sdiff.mp hx).2
        have hreq' : (T.val.erase u).erase w = S.val.erase x := by
          refine Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨hsub, hx_not⟩) ?_
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne_of_gt huw, hwT⟩),
            Finset.card_erase_of_mem huT, Finset.card_erase_of_mem hxS, T.property, S.property]
          omega
        have ⟨hu, hw, _⟩ := huniq u w x huT hwT huw hxS (fun y ↦ by
          have hy := Finset.ext_iff.mp hreq' y; simp only [Finset.mem_erase] at hy; tauto) hcx
        exact hqne (Subtype.ext (Prod.ext
          ((T.val.orderEmbOfFin T.property).injective (hu.trans hia.symm))
          ((T.val.orderEmbOfFin T.property).injective (hw.trans hib.symm))))
    · rfl
  · intro h; exact absurd (Finset.mem_univ q₀) h

/-- Number of elements of `A` strictly less than `x` in the canonical linear order on
`V ⊕ₗ OrderedEdge G` (avoids `LT`/`DecidablePred` diamonds with `Subtype.instLT`). -/
noncomputable def dmLtCount {V : Type u} [LinearOrder V] {G : SimpleGraph V}
    (A : Finset (V ⊕ₗ OrderedEdge G)) (x : V ⊕ₗ OrderedEdge G) : ℕ :=
  let lo : LinearOrder (V ⊕ₗ OrderedEdge G) := inferInstance
  @Finset.card _ (@Finset.filter _ (fun y ↦ @LT.lt _ lo.toLT y x)
    (Classical.decPred _) A)

/-- Exact entry formula for `ceDiffMatrix (dmStructConst k G)` at a matching edge triple. -/
lemma dmDiffMatrix_apply_eq {k : Type u} [Field k] {V : Type u} [LinearOrder V]
    (G : SimpleGraph V) (p : ℕ)
    (T : CochainIdx (V ⊕ₗ OrderedEdge G) (p + 1))
    (S : CochainIdx (V ⊕ₗ OrderedEdge G) p) (e : OrderedEdge G)
    (h1 : toLex (Sum.inl e.val.1) ∈ T.val) (h2 : toLex (Sum.inl e.val.2) ∈ T.val)
    (he : toLex (Sum.inr e) ∈ S.val)
    (hrest : ∀ x,
      (x ∈ T.val ∧ x ≠ toLex (Sum.inl e.val.1) ∧ x ≠ toLex (Sum.inl e.val.2)) ↔
      (x ∈ S.val ∧ x ≠ toLex (Sum.inr e))) :
    ceDiffMatrix (dmStructConst k G) p T S =
      (-1 : k) ^ (dmLtCount T.val (toLex (Sum.inl e.val.1)) +
        dmLtCount T.val (toLex (Sum.inl e.val.2)) +
        dmLtCount S.val (toLex (Sum.inr e))) := by
  let lo : LinearOrder (V ⊕ₗ OrderedEdge G) := inferInstance
  let a : V ⊕ₗ OrderedEdge G := toLex (Sum.inl e.val.1)
  let b : V ⊕ₗ OrderedEdge G := toLex (Sum.inl e.val.2)
  let l : V ⊕ₗ OrderedEdge G := toLex (Sum.inr e)
  have hab : @LT.lt (V ⊕ₗ OrderedEdge G) lo.toLT a b := Sum.Lex.inl e.property.1
  have hval := @ceDiffMatrix_apply_of_unique_triple k _ (V ⊕ₗ OrderedEdge G) lo
    (dmStructConst k G) p T S a b l h1 h2 hab he hrest fun u w x _ _ huw _ hrest' hcx ↦ by
      have hl_notT : l ∉ T.val := fun hlT ↦
        ((hrest l).mp ⟨hlT, (fun h ↦ by cases congrArg ofLex h),
          (fun h ↦ by cases congrArg ofLex h)⟩).2 rfl
      have hx_eq : x = l := by
        by_contra hne
        exact hl_notT ((hrest' l).mpr ⟨he, Ne.symm hne⟩).1
      subst hx_eq
      dsimp only [dmStructConst] at hcx
      cases hu : ofLex u with
      | inr _ => simp [hu] at hcx
      | inl vu =>
        cases hw : ofLex w with
        | inr _ => simp [hu, hw] at hcx
        | inl vw =>
          simp only [hu, hw, l, ofLex_toLex] at hcx
          have hvuw : vu < vw := by
            let loE : LinearOrder (OrderedEdge G) := inferInstance
            have hlt : Sum.Lex (· < ·) (fun x y : OrderedEdge G ↦ loE.toLT.lt x y)
                (Sum.inl vu) (Sum.inl vw) := by
              change @LT.lt (V ⊕ₗ OrderedEdge G) lo.toLT (toLex (Sum.inl vu)) (toLex (Sum.inl vw))
              rwa [← hu, ← hw, toLex_ofLex, toLex_ofLex]
            cases hlt with | inl h => exact h
          by_cases hp1 : vu = e.val.1 ∧ vw = e.val.2
          · exact ⟨by rw [← toLex_ofLex u, hu, hp1.1], by rw [← toLex_ofLex w, hw, hp1.2], rfl⟩
          · rw [ite_eq_right hp1] at hcx
            by_cases hp2 : vu = e.val.2 ∧ vw = e.val.1
            · exfalso; exact lt_asymm hvuw (by rw [hp2.1, hp2.2]; exact e.property.1)
            · simp [hp2] at hcx
  have hc1 : dmStructConst k G a b l = 1 := by simp [dmStructConst, a, b, l]
  rw [hval, hc1, mul_one]
  congr 1; dsimp only [dmLtCount]
  congr 1
  · congr 1 <;> (congr 1; ext x; simp only [Finset.mem_filter, a, b])
  · congr 1; ext x; simp only [Finset.mem_filter, l]

/-- Exact characterization of nonzero entries of `ceDiffMatrix (dmStructConst k G)`. -/
lemma dmDiffMatrix_ne_zero_iff {k : Type u} [Field k] {V : Type u} [LinearOrder V]
    (G : SimpleGraph V) (p : ℕ)
    (T : CochainIdx (V ⊕ₗ OrderedEdge G) (p + 1))
    (S : CochainIdx (V ⊕ₗ OrderedEdge G) p) :
    ceDiffMatrix (dmStructConst k G) p T S ≠ 0 ↔
      ∃ e : OrderedEdge G,
        toLex (Sum.inl e.val.1) ∈ T.val ∧ toLex (Sum.inl e.val.2) ∈ T.val ∧
        toLex (Sum.inr e) ∈ S.val ∧
        ∀ x, (x ∈ T.val ∧ x ≠ toLex (Sum.inl e.val.1) ∧ x ≠ toLex (Sum.inl e.val.2)) ↔
          (x ∈ S.val ∧ x ≠ toLex (Sum.inr e)) := by
  constructor
  · intro hne
    obtain ⟨a, b, l, haT, hbT, hab, hlS, hc, hrest⟩ :=
      @ceDiffMatrix_ne_zero_elim k _ (V ⊕ₗ OrderedEdge G) inferInstance
        (dmStructConst k G) p T S hne
    dsimp only [dmStructConst] at hc
    cases ha : ofLex a with
    | inr _ => simp [ha] at hc
    | inl va =>
      cases hb : ofLex b with
      | inr _ => simp [ha, hb] at hc
      | inl vb =>
        cases hl : ofLex l with
        | inl _ => simp [ha, hb, hl] at hc
        | inr e =>
          simp only [ha, hb, hl] at hc
          have hvab : va < vb := by
            let lo : LinearOrder (V ⊕ₗ OrderedEdge G) := inferInstance
            let loE : LinearOrder (OrderedEdge G) := inferInstance
            have hlt : Sum.Lex (· < ·) (fun x y : OrderedEdge G ↦ loE.toLT.lt x y)
                (Sum.inl va) (Sum.inl vb) := by
              change @LT.lt (V ⊕ₗ OrderedEdge G) lo.toLT (toLex (Sum.inl va)) (toLex (Sum.inl vb))
              rwa [← ha, ← hb, toLex_ofLex, toLex_ofLex]
            cases hlt with | inl h => exact h
          have hpair : va = e.val.1 ∧ vb = e.val.2 := by
            by_cases h1 : va = e.val.1 ∧ vb = e.val.2
            · exact h1
            · rw [ite_eq_right h1] at hc
              by_cases h2 : va = e.val.2 ∧ vb = e.val.1
              · exfalso; exact lt_asymm hvab (by rw [h2.1, h2.2]; exact e.property.1)
              · simp [h2] at hc
          have ha_eq : a = toLex (Sum.inl e.val.1) := by rw [← toLex_ofLex a, ha, hpair.1]
          have hb_eq : b = toLex (Sum.inl e.val.2) := by rw [← toLex_ofLex b, hb, hpair.2]
          have hl_eq : l = toLex (Sum.inr e) := by rw [← toLex_ofLex l, hl]
          exact ⟨e, ha_eq ▸ haT, hb_eq ▸ hbT, hl_eq ▸ hlS,
            fun x ↦ ha_eq ▸ hb_eq ▸ hl_eq ▸ hrest x⟩
  · rintro ⟨e, h1, h2, he, hrest⟩
    rw [dmDiffMatrix_apply_eq G p T S e h1 h2 he hrest]
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

/-- Matrix form of `d² = 0` for `ceDiffMatrix (dmStructConst k G)`. -/
lemma dmDiffMatrix_mul_eq_zero {k : Type u} [Field k] {V : Type u} [Fintype V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ) :
    ceDiffMatrix (dmStructConst k G) (p + 1) * ceDiffMatrix (dmStructConst k G) p = 0 := by
  classical
  let b := (basis k G).reindex toLex
  have h1 := ceDiffMatrix_toLin_eq b (dmStructConst k G) (dmStructConst_spec k G) p
  have h2 := ceDiffMatrix_toLin_eq b (dmStructConst k G) (dmStructConst_spec k G) (p + 1)
  have hd2 := LieModule.Cohomology.ceDifferential_comp_ceDifferential k (DaniMainkar k G)
    (TrivialLieModule k (DaniMainkar k G) k) p
  apply (Matrix.toLin (cochainBasis b p) (cochainBasis b (p + 2))).injective
  rw [map_zero, Matrix.toLin_mul (cochainBasis b p) (cochainBasis b (p + 1))
    (cochainBasis b (p + 2))]
  refine (congrArg₂ LinearMap.comp ?_ ?_).trans hd2
  · convert h2
  · convert h1

/-- Rank inequality `rank d_{p+1} + rank d_p ≤ choose (|V| + |E|) (p + 1)`. -/
lemma rank_dmDiffMatrix_add_le {k : Type u} [Field k] {V : Type u} [Fintype V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ) :
    (ceDiffMatrix (dmStructConst k G) (p + 1)).rank +
      (ceDiffMatrix (dmStructConst k G) p).rank ≤
      Nat.choose (Fintype.card V + Fintype.card (OrderedEdge G)) (p + 1) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (ceDiffMatrix (dmStructConst k G) (p + 1)).mulVecLin
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi k] at hrn
  have hsub : LinearMap.range (ceDiffMatrix (dmStructConst k G) p).mulVecLin ≤
      LinearMap.ker (ceDiffMatrix (dmStructConst k G) (p + 1)).mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker]
    change (ceDiffMatrix (dmStructConst k G) (p + 1)).mulVec
      ((ceDiffMatrix (dmStructConst k G) p).mulVec v) = 0
    rw [Matrix.mulVec_mulVec, dmDiffMatrix_mul_eq_zero G p, Matrix.zero_mulVec]
  have hle := Submodule.finrank_mono hsub
  rw [Matrix.finrank_range_mulVecLin] at hle
  have hcard : Fintype.card (CochainIdx (V ⊕ₗ OrderedEdge G) (p + 1)) =
      Nat.choose (Fintype.card V + Fintype.card (OrderedEdge G)) (p + 1) := by
    rw [Fintype.card_subtype]
    have : Finset.univ.filter (fun s : Finset (V ⊕ₗ OrderedEdge G) ↦ s.card = p + 1) =
        Finset.univ.powersetCard (p + 1) := by ext s; simp [Finset.mem_powersetCard]
    rw [this, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_congr toLex.symm, Fintype.card_sum]
  omega

end Literature

end DaniMainkar
