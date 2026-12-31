/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.Compute.GraphCertSoundness
public import LieCohomology.DaniMainkar.Literature.LowDegree
public import LieCohomology.DaniMainkar.Literature.PoincareDuality

/-!
# Shared helpers for verified Dani–Mainkar graph Atlas certificates

Provides reusable bridges from `rank_dmDiffMatrix_eq_of_natCerts` and
`rank_essDiffMatrix_eq_of_natCerts` to `bettiNumber`, `essentialBetti`, and `poincarePoly`
for concrete graphs `graphOfEdges n edges : SimpleGraph (Fin n)`.
-/

@[expose] public section

namespace LieCohomology.Compute.AtlasCerts

open DaniMainkar DaniMainkar.Literature LieCohomology.Compute

/-- Concrete graph on `Fin n` defined by an explicit list of pairs of vertex indices. -/
def graphOfEdges (n : ℕ) (edges : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u.val, v.val) ∈ edges ∨ (v.val, u.val) ∈ edges)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

instance (n : ℕ) (edges : List (ℕ × ℕ)) : DecidableRel (graphOfEdges n edges).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ((u.val, v.val) ∈ edges ∨ (v.val, u.val) ∈ edges)))

/-- Verify `EdgesMatchGraph (graphOfEdges n edges) edges` from `checkEdges n edges = true`. -/
lemma edgesMatchGraph_of_check {n : ℕ} {edges : List (ℕ × ℕ)} (h : checkEdges n edges = true) :
    EdgesMatchGraph (graphOfEdges n edges) edges := by
  refine ⟨h, fun u v huv ↦ ⟨?_, fun hm ↦ ⟨ne_of_lt huv, Or.inl hm⟩⟩⟩
  rintro ⟨_, hm | hm⟩
  · exact hm
  · have hb := checkEdges_bounds h hm
    have : v.val < u.val := hb.1
    omega

/-- Dimension of `DaniMainkar k (graphOfEdges n edges)` equals `n + edges.length`. -/
lemma card_gen_graphOfEdges {n : ℕ} {edges : List (ℕ × ℕ)} (h : checkEdges n edges = true) :
    Fintype.card (Fin n ⊕ₗ OrderedEdge (graphOfEdges n edges)) = n + edges.length := by
  rw [Fintype.card_congr (genOrderIso (graphOfEdges n edges) edges
    (edgesMatchGraph_of_check h)).symm, Fintype.card_fin]

/-- Rank formula for `bettiNumber k (graphOfEdges n edges) p` in terms of `ceDiffMatrix` ranks. -/
lemma bettiNumber_eq_dm_ranks (k : Type) [Field k] {n : ℕ} {edges : List (ℕ × ℕ)}
    (h : checkEdges n edges = true) (p : ℕ) :
    bettiNumber k (graphOfEdges n edges) p =
      (n + edges.length).choose p -
        (ceDiffMatrix (dmStructConst k (graphOfEdges n edges)) p).rank -
        match p with
        | 0 => 0
        | q + 1 => (ceDiffMatrix (dmStructConst k (graphOfEdges n edges)) q).rank := by
  classical
  have h1 := finrank_cohomology_eq ((basis k (graphOfEdges n edges)).reindex toLex)
    (dmStructConst k (graphOfEdges n edges))
    (dmStructConst_spec k (graphOfEdges n edges)) p
  rw [card_gen_graphOfEdges h] at h1
  exact h1

private lemma dm_zero_eq_zero (k : Type) [Field k] {n : ℕ} (G : SimpleGraph (Fin n)) :
    ceDiffMatrix (dmStructConst k G) 0 = 0 := by
  classical
  ext T S; by_contra hne
  obtain ⟨e, h1, h2, _, _⟩ := (dmDiffMatrix_ne_zero_iff G 0 T S).mp hne
  have hge := Finset.card_le_card (Finset.insert_subset h1 (Finset.singleton_subset_iff.mpr h2))
  rw [Finset.card_pair (show (toLex (Sum.inl e.val.1) : Fin n ⊕ₗ OrderedEdge G) ≠
    toLex (Sum.inl e.val.2) from
    fun heq ↦ ne_of_lt e.property.1 (Sum.inl.inj (congrArg ofLex heq))), T.property] at hge
  omega

/-- Rank of `D_1` equals `edges.length` for any checked graph. -/
lemma rank_dm_one_eq_length (k : Type) [Field k] {n : ℕ} {edges : List (ℕ × ℕ)}
    (h : checkEdges n edges = true) :
    (ceDiffMatrix (dmStructConst k (graphOfEdges n edges)) 1).rank = edges.length := by
  have hb := bettiNumber_one k (graphOfEdges n edges)
  rw [bettiNumber_eq_dm_ranks k h 1, Nat.choose_one_right] at hb
  dsimp only at hb
  rw [dm_zero_eq_zero k (graphOfEdges n edges), Matrix.rank_zero,
    Nat.sub_zero, Fintype.card_fin] at hb
  have hle : (ceDiffMatrix (dmStructConst k (graphOfEdges n edges)) 1).rank ≤
      n + edges.length := by
    have := rank_dmDiffMatrix_add_le (k := k) (graphOfEdges n edges) 0
    rw [dm_zero_eq_zero, Matrix.rank_zero, add_zero, Nat.choose_one_right,
      Fintype.card_fin] at this
    have hc : Fintype.card (OrderedEdge (graphOfEdges n edges)) = edges.length := by
      rw [Fintype.card_congr (edgeOrderIso (graphOfEdges n edges) edges
        (edgesMatchGraph_of_check h)).symm, Fintype.card_fin]
    rw [show (0 + 1 : ℕ) = 1 from rfl] at this
    omega
  omega

/-- Rank of `D_2` derived directly from `bettiNumber_two` and `rank_dm_one_eq_length`. -/
lemma rank_dm_two_eq (k : Type) [Field k] {n : ℕ} {edges : List (ℕ × ℕ)}
    (h : checkEdges n edges = true) (b2 : ℕ)
    (hb2 : bettiNumber k (graphOfEdges n edges) 2 = b2) :
    (ceDiffMatrix (dmStructConst k (graphOfEdges n edges)) 2).rank =
      (n + edges.length).choose 2 - b2 - edges.length := by
  have hr1 := rank_dm_one_eq_length k h
  have hle := rank_dmDiffMatrix_add_le (k := k) (graphOfEdges n edges) 1
  have hc : Fintype.card (OrderedEdge (graphOfEdges n edges)) = edges.length := by
    rw [Fintype.card_congr (edgeOrderIso (graphOfEdges n edges) edges
      (edgesMatchGraph_of_check h)).symm, Fintype.card_fin]
  rw [Fintype.card_fin, hc, hr1] at hle
  rw [show (1 + 1 : ℕ) = 2 from rfl] at hle
  rw [bettiNumber_eq_dm_ranks k h 2] at hb2
  dsimp only at hb2
  rw [hr1] at hb2
  omega

/-- Exact count of essential `p`-cochain basis elements computed in pure `ℕ`. -/
lemma card_essIdxOf_eq_nat {n : ℕ} {edges : List (ℕ × ℕ)} (h : checkEdges n edges = true)
    (p : ℕ) :
    Fintype.card (EssIdxOf (graphOfEdges n edges)
      (Equiv.refl (Fin n ⊕ₗ OrderedEdge (graphOfEdges n edges))) p) =
      ((natSublistsLen p (List.range (n + edges.length))).filter
        (fun s ↦ (natMdeg n edges s).all (· ≥ 1))).length := by
  classical
  let G := graphOfEdges n edges
  let hm := edgesMatchGraph_of_check h
  let l := (natSublistsLen p (List.range (n + edges.length))).filter
    (fun s ↦ (natMdeg n edges s).all (· ≥ 1))
  have hlnd : l.Nodup := (natSublistsLen_nodup p _ List.pairwise_lt_range).filter _
  rw [← Fintype.card_fin l.length]
  refine Fintype.card_congr ?_
  symm
  exact
    { toFun := fun i ↦
        let s := l[i.val]
        let hf := List.mem_filter.mp (List.getElem_mem i.isLt)
        let hsp := (mem_natSublistsLen List.pairwise_lt_range).mp hf.1
        let hsb := fun x hx ↦ List.mem_range.mp (hsp.2.2 x hx)
        let hsnd := hsp.2.1.imp fun hlt ↦ ne_of_lt hlt
        ⟨listSubEquivCochainIdx G edges hm p ⟨s, hf.1⟩,
          (ess_iff_natMdeg_pos G edges hm s hsnd hsb).mp hf.2⟩
      invFun := fun S ↦
        let s := (listSubEquivCochainIdx G edges hm p).symm S.val
        let hsp := (mem_natSublistsLen List.pairwise_lt_range).mp s.property
        let hsb := fun x hx ↦ List.mem_range.mp (hsp.2.2 x hx)
        let hsnd := hsp.2.1.imp fun hlt ↦ ne_of_lt hlt
        have heqS : listToGenFinset G edges hm s.val hsb = S.val.val :=
          congrArg Subtype.val ((listSubEquivCochainIdx G edges hm p).apply_symm_apply S.val)
        have hmem : s.val ∈ l := List.mem_filter.mpr
          ⟨s.property, (ess_iff_natMdeg_pos G edges hm s.val hsnd hsb).mpr
            (by rw [heqS]; exact S.property)⟩
        ⟨l.idxOf s.val, List.idxOf_lt_length_iff.mpr hmem⟩
      left_inv := fun i ↦ Fin.ext (by
        dsimp only
        have hsub : (listSubEquivCochainIdx G edges hm p).symm
            (listSubEquivCochainIdx G edges hm p
              ⟨l[i.val], (List.mem_filter.mp (List.getElem_mem i.isLt)).1⟩) =
            ⟨l[i.val], (List.mem_filter.mp (List.getElem_mem i.isLt)).1⟩ :=
          (listSubEquivCochainIdx G edges hm p).symm_apply_apply _
        rw [hsub]
        exact hlnd.idxOf_getElem i.val i.isLt)
      right_inv := fun S ↦ Subtype.ext (by
        dsimp only
        have hmem_s : ((listSubEquivCochainIdx G edges hm p).symm S.val).val ∈ l := by
          let s := (listSubEquivCochainIdx G edges hm p).symm S.val
          have hsp := (mem_natSublistsLen List.pairwise_lt_range).mp s.property
          have hsb := fun x hx ↦ List.mem_range.mp (hsp.2.2 x hx)
          have hsnd := hsp.2.1.imp fun hlt ↦ ne_of_lt hlt
          have heqS : listToGenFinset G edges hm s.val hsb = S.val.val :=
            congrArg Subtype.val
              ((listSubEquivCochainIdx G edges hm p).apply_symm_apply S.val)
          exact List.mem_filter.mpr
            ⟨s.property, (ess_iff_natMdeg_pos G edges hm s.val hsnd hsb).mpr
              (by rw [heqS]; exact S.property)⟩
        have hlt_i : l.idxOf ((listSubEquivCochainIdx G edges hm p).symm S.val).val < l.length :=
          List.idxOf_lt_length_iff.mpr hmem_s
        have hidx : l[l.idxOf ((listSubEquivCochainIdx G edges hm p).symm S.val).val]'hlt_i =
            ((listSubEquivCochainIdx G edges hm p).symm S.val).val := List.getElem_idxOf hlt_i
        have hsub : (⟨l[l.idxOf ((listSubEquivCochainIdx G edges hm p).symm S.val).val]'hlt_i,
            (List.mem_filter.mp (List.getElem_mem hlt_i)).1⟩ :
            { s // s ∈ natSublistsLen p (List.range (n + edges.length)) }) =
            (listSubEquivCochainIdx G edges hm p).symm S.val := Subtype.ext hidx
        rw [hsub, (listSubEquivCochainIdx G edges hm p).apply_symm_apply]) }

/-- Essential Betti rank formula for `graphOfEdges n edges`. -/
lemma essentialBetti_eq_ess_ranks (k : Type) [Field k] {n : ℕ} {edges : List (ℕ × ℕ)}
    (h : checkEdges n edges = true) (p : ℕ) :
    essentialBetti k (graphOfEdges n edges) p =
      ((natSublistsLen p (List.range (n + edges.length))).filter
        (fun s ↦ (natMdeg n edges s).all (· ≥ 1))).length -
        (essDiffMatrixOf (graphOfEdges n edges)
          (Equiv.refl (Fin n ⊕ₗ OrderedEdge (graphOfEdges n edges)))
          (dmStructConst k (graphOfEdges n edges)) p).rank -
        match p with
        | 0 => 0
        | q + 1 => (essDiffMatrixOf (graphOfEdges n edges)
            (Equiv.refl (Fin n ⊕ₗ OrderedEdge (graphOfEdges n edges)))
            (dmStructConst k (graphOfEdges n edges)) q).rank := by
  classical
  let G := graphOfEdges n edges
  let b := (basis k G).reindex toLex
  have hb : ∀ i, b i = genElem k G (Equiv.refl _ (ofLex i)) := fun i ↦ by
    simp only [b, Module.Basis.reindex_apply, Equiv.refl_apply]
    cases hi : ofLex i <;> simp [basis_inl, basis_inr, genElem, hi]
  have h1 : ∀ i, b i = genElem k G ((Equiv.refl (Fin n ⊕ₗ OrderedEdge G)) i) := fun i ↦ by
    simp only [b, Module.Basis.reindex_apply, Equiv.refl_apply]
    change (basis k G) (ofLex i) = genElem k G (ofLex i)
    cases ofLex i <;> simp [basis_inl, basis_inr, genElem]
  rw [essentialBetti_eq_rank_formula_of_equiv G (Equiv.refl (Fin n ⊕ₗ OrderedEdge G)) b h1
    (dmStructConst k G) (dmStructConst_spec k G) p, card_essIdxOf_eq_nat h p]
  cases p <;> congr 2

/-- Alternating sum of Betti numbers vanishes for any nonempty `graphOfEdges n edges`. -/
lemma betti_euler_zero (k : Type) [Field k] {n : ℕ} [NeZero n] {edges : List (ℕ × ℕ)}
    (h : checkEdges n edges = true) :
    ∑ p ∈ Finset.range (n + edges.length + 1),
      ((-1 : ℤ) ^ p * (bettiNumber k (graphOfEdges n edges) p : ℤ)) = 0 := by
  classical
  have hev := poincarePoly_eval_neg_one k (graphOfEdges n edges)
  have hc : Fintype.card (Fin n) + Fintype.card (OrderedEdge (graphOfEdges n edges)) =
      n + edges.length := by
    rw [Fintype.card_fin, Fintype.card_congr (edgeOrderIso (graphOfEdges n edges) edges
      (edgesMatchGraph_of_check h)).symm, Fintype.card_fin]
  unfold poincarePoly at hev
  rw [Polynomial.map_sum, hc] at hev
  have hev' : ∑ p ∈ Finset.range (n + edges.length + 1),
      Polynomial.eval (-1 : ℤ)
        (Polynomial.map (Nat.castRingHom ℤ)
          (Polynomial.monomial p (bettiNumber k (graphOfEdges n edges) p))) = 0 := by
    change Polynomial.evalRingHom (-1 : ℤ) _ = 0 at hev
    rw [map_sum] at hev
    exact hev
  refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans hev'
  rw [Polynomial.map_monomial, Polynomial.eval_monomial, mul_comm]; rfl

/-- Construct `poincarePoly k G` by checking coefficients up to `n + edges.length`. -/
lemma poincarePoly_eq_of_betti (k : Type) [Field k] {n : ℕ} {edges : List (ℕ × ℕ)}
    (h : checkEdges n edges = true) (coeffs : List ℕ)
    (hb : ∀ p : ℕ, p < n + edges.length + 1 →
      bettiNumber k (graphOfEdges n edges) p = coeffs.getD p 0) :
    poincarePoly k (graphOfEdges n edges) =
      ∑ p ∈ Finset.range (n + edges.length + 1),
        Polynomial.monomial p (coeffs.getD p 0) := by
  have hc : Fintype.card (Fin n) + Fintype.card (OrderedEdge (graphOfEdges n edges)) =
      n + edges.length := by
    rw [Fintype.card_fin, Fintype.card_congr (edgeOrderIso (graphOfEdges n edges) edges
      (edgesMatchGraph_of_check h)).symm, Fintype.card_fin]
  unfold poincarePoly; rw [hc]
  exact Finset.sum_congr rfl fun p hp ↦ by rw [hb p (Finset.mem_range.mp hp)]

/-- Poincaré duality specialized to `graphOfEdges n edges`. -/
lemma bettiNumber_dual_graphOfEdges (k : Type) [Field k] {n : ℕ} {edges : List (ℕ × ℕ)}
    (h : checkEdges n edges = true) {p : ℕ} (hp : p ≤ n + edges.length) :
    bettiNumber k (graphOfEdges n edges) (n + edges.length - p) =
      bettiNumber k (graphOfEdges n edges) p := by
  have hd := bettiNumber_poincare_duality k (graphOfEdges n edges) (p := p)
  have hc : Fintype.card (Fin n) + Fintype.card (OrderedEdge (graphOfEdges n edges)) =
      n + edges.length := by
    rw [Fintype.card_fin, Fintype.card_congr (edgeOrderIso (graphOfEdges n edges) edges
      (edgesMatchGraph_of_check h)).symm, Fintype.card_fin]
  have hd' := hd (by rw [hc]; exact hp)
  rw [hc] at hd'
  exact hd'.symm

end LieCohomology.Compute.AtlasCerts
