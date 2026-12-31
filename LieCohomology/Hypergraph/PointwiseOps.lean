/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.Hypergraph.Cohomology

/-!
# Pointwise formulas for the Maurer–Cartan operators

Coefficient-level descriptions of the Maurer–Cartan differential `mcDiff`, the vertex-deletion
projection `proj = θ_v ∘ Δ_v`, and the contraction `θ_v`, used in the vertex-deletion arguments of
Aldi–Bevins (2024), §4 (`arXiv:2212.13608`).

* `mcDiff_apply`: `(d x)(m') = ∑_m x(m) · (d m)(m')`.
* `mcDiffBasis_apply_ne_zero`: if `(d m)(m') ≠ 0` then `m'` is obtained from `m` by replacing one
  edge `e` of `m` (disjoint from the vertices of `m`) by its vertices.
* `mcDiffBasis_apply_of_eq`: the corresponding coefficient is `m(e) · (-1)^{diffSignExp m e}`.
* `hyperProj_apply`: `proj` keeps exactly the coefficients of monomials avoiding `v`.
* `mcContractVert_apply`: `(θ_v y)(m) = ± y(x_v ∧ m)` for `v ∉ m`, and `0` otherwise.
-/

@[expose] public section

universe u

namespace Hypergraph

open DaniMainkarHypergraph

section Pointwise

variable (k : Type u) [Field k] {V : Type u} [LinearOrder V] (G : SimpleHypergraph V)

/-- Coefficient formula for the Maurer–Cartan differential. -/
lemma mcDiff_apply {p : ℕ} (x : MCCochain k G p) (m' : MCCochainIdx G (p + 1)) :
    mcDiff k G p x m' = x.sum fun m c ↦ c * mcDiffBasis k G m m' := by
  simp only [mcDiff, Finsupp.lsum_apply, LinearMap.toSpanSingleton_apply, Finsupp.sum_apply,
    smul_apply, smul_eq_mul]

omit [LinearOrder V] in
/-- Removing one copy of an edge determines the edge, among edges in the support. -/
lemma edgeDec_injOn {μ : G.Edge →₀ ℕ} {e e' : G.Edge} (he : e ∈ μ.support)
    (h : edgeDec μ e = edgeDec μ e') : e = e' := by
  by_contra hne
  have h1 := congrArg (fun f : G.Edge →₀ ℕ ↦ f e) h
  simp only [edgeDec_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at h1
  have := Finsupp.mem_support_iff.mp he
  omega

/-- If `(d m)(m') ≠ 0`, then `m'` arises from `m` by replacing an edge `e ∈ m` (disjoint from the
vertices of `m`) by its vertices. -/
lemma mcDiffBasis_apply_ne_zero {p : ℕ} {m : MCCochainIdx G p} {m' : MCCochainIdx G (p + 1)}
    (h : mcDiffBasis k G m m' ≠ 0) :
    ∃ e ∈ m.val.edges.support, Disjoint m.val.verts e.val ∧
      m'.val.verts = m.val.verts ∪ e.val ∧ m'.val.edges = edgeDec m.val.edges e := by
  classical
  rw [mcDiffBasis, sum_apply] at h
  obtain ⟨⟨e, he⟩, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  dsimp only at hne
  by_cases hd : Disjoint m.val.verts e.val
  · rw [dite_eq_left hd, smul_apply, smul_eq_mul] at hne
    refine ⟨e, he, hd, ?_⟩
    by_cases heq : m' = ⟨⟨m.val.verts ∪ e.val, edgeDec m.val.edges e, fun e' he' ↦
        le_trans (Nat.sub_le _ _) (m.val.even_le_one e' he')⟩,
        (deg_diff_step m.val e he hd).trans (congrArg (· + 1) m.property)⟩
    · rw [heq]; exact ⟨rfl, rfl⟩
    · rw [Finsupp.single_eq_of_ne heq, mul_zero] at hne
      exact absurd rfl hne
  · rw [dite_eq_right hd] at hne
    exact absurd rfl hne

/-- The coefficient of `mcDiffBasis k G m` at the monomial obtained by replacing `e` by its
vertices. -/
lemma mcDiffBasis_apply_of_eq {p : ℕ} (m : MCCochainIdx G p) (m' : MCCochainIdx G (p + 1))
    {e : G.Edge} (he : e ∈ m.val.edges.support) (hdisj : Disjoint m.val.verts e.val)
    (hv : m'.val.verts = m.val.verts ∪ e.val) (hed : m'.val.edges = edgeDec m.val.edges e) :
    mcDiffBasis k G m m' = (m.val.edges e : k) * (-1 : k) ^ diffSignExp m.val e := by
  classical
  rw [mcDiffBasis, sum_apply, Finset.sum_eq_single ⟨e, he⟩]
  · dsimp only
    rw [dite_eq_left hdisj, smul_apply, smul_eq_mul]
    have hm' : (⟨⟨m.val.verts ∪ e.val, edgeDec m.val.edges e, fun e' he' ↦
        le_trans (Nat.sub_le _ _) (m.val.even_le_one e' he')⟩,
        (deg_diff_step m.val e he hdisj).trans (congrArg (· + 1) m.property)⟩ :
          MCCochainIdx G (p + 1)) = m' := Subtype.ext (MCMonomial.ext hv.symm hed.symm)
    rw [hm', Finsupp.single_eq_same, mul_one]
  · rintro ⟨e', he'⟩ _ hne
    dsimp only
    split_ifs with hd'
    · rw [smul_apply, Finsupp.single_eq_of_ne, smul_zero]
      intro hEq
      have h1 := congrArg (fun z : MCCochainIdx G (p + 1) ↦ z.val.edges) hEq
      dsimp only at h1
      exact hne (Subtype.ext (edgeDec_injOn G he' (h1.symm.trans hed)))
    · rfl
  · intro h; exact absurd (Finset.mem_attach _ _) h

variable (v : V)

/-- Insert the vertex `v ∉ m` into a monomial `m`, raising its degree by one. -/
noncomputable def insertVertIdx {p : ℕ} (m : MCCochainIdx G p) (hv : v ∉ m.val.verts) :
    MCCochainIdx G (p + 1) :=
  ⟨⟨insert v m.val.verts, m.val.edges, m.val.even_le_one⟩, by
    dsimp only [MCMonomial.deg]
    rw [Finset.card_insert_of_notMem hv]
    have := m.property; dsimp only [MCMonomial.deg] at this; omega⟩

@[simp] lemma insertVertIdx_verts {p : ℕ} (m : MCCochainIdx G p) (hv : v ∉ m.val.verts) :
    (insertVertIdx G v m hv).val.verts = insert v m.val.verts := rfl

@[simp] lemma insertVertIdx_edges {p : ℕ} (m : MCCochainIdx G p) (hv : v ∉ m.val.verts) :
    (insertVertIdx G v m hv).val.edges = m.val.edges := rfl

/-- Remove the vertex `v ∈ m` from a monomial `m`, lowering its degree by one. -/
noncomputable def eraseVertIdx {p : ℕ} (m : MCCochainIdx G (p + 1)) (hv : v ∈ m.val.verts) :
    MCCochainIdx G p :=
  ⟨⟨m.val.verts.erase v, m.val.edges, m.val.even_le_one⟩, by
    dsimp only [MCMonomial.deg]
    have hpos : 1 ≤ m.val.verts.card := Finset.card_pos.mpr ⟨v, hv⟩
    rw [Finset.card_erase_of_mem hv]
    have := m.property; dsimp only [MCMonomial.deg] at this; omega⟩

/-- `eraseVertIdx` undoes `insertVertIdx`. -/
lemma eraseVertIdx_insertVertIdx {p : ℕ} (m : MCCochainIdx G p) (hv : v ∉ m.val.verts) :
    eraseVertIdx G v (insertVertIdx G v m hv) (Finset.mem_insert_self v _) = m :=
  Subtype.ext (MCMonomial.ext (Finset.erase_insert hv) rfl)

/-- `insertVertIdx` undoes `eraseVertIdx`. -/
lemma insertVertIdx_eraseVertIdx {p : ℕ} (m : MCCochainIdx G (p + 1))
    (hv : v ∈ m.val.verts) :
    insertVertIdx G v (eraseVertIdx G v m hv) (Finset.notMem_erase v _) = m :=
  Subtype.ext (MCMonomial.ext (Finset.insert_erase hv) rfl)

/-- `mcMulVert` on a basis monomial, via `insertVertIdx`. -/
lemma mcMulVert_single' {p : ℕ} (m : MCCochainIdx G p) (c : k) :
    mcMulVert k G v p (Finsupp.single m c) = if hv : v ∉ m.val.verts then
      Finsupp.single (insertVertIdx G v m hv) (c * (-1 : k) ^ ltCount m.val.verts v)
    else 0 := by
  rw [mcMulVert_single]
  split_ifs
  · rfl
  · rw [Finsupp.smul_single_one]; rfl

/-- `mcContractVert` on a basis monomial, via `eraseVertIdx`. -/
lemma mcContractVert_single' {p : ℕ} (m : MCCochainIdx G (p + 1)) (c : k) :
    mcContractVert k G v p (Finsupp.single m c) = if hv : v ∈ m.val.verts then
      Finsupp.single (eraseVertIdx G v m hv)
        (c * (-1 : k) ^ ltCount (m.val.verts.erase v) v)
    else 0 := by
  rw [mcContractVert_single]
  split_ifs
  · rw [Finsupp.smul_single_one]; rfl
  · rfl

/-- `proj = θ_v ∘ Δ_v` fixes basis monomials avoiding `v` and kills the others. -/
lemma hyperProj_single {p : ℕ} (m : MCCochainIdx G p) (c : k) :
    (hyperDeletedData k G v).proj p (Finsupp.single m c) =
      if v ∈ m.val.verts then 0 else Finsupp.single m c := by
  change mcContractVert k G v p (mcMulVert k G v p (Finsupp.single m c)) = _
  rw [mcMulVert_single']
  by_cases hv : v ∈ m.val.verts
  · rw [dite_eq_right (not_not.mpr hv), ite_eq_left hv, map_zero]
  · have hmem : v ∈ (insertVertIdx G v m hv).val.verts := Finset.mem_insert_self v _
    rw [dite_eq_left hv, ite_eq_right hv, mcContractVert_single', dite_eq_left hmem,
      eraseVertIdx_insertVertIdx, insertVertIdx_verts, Finset.erase_insert hv, mul_assoc,
      ← pow_add, ← two_mul, pow_mul]
    simp

/-- Coefficient formula for `proj = θ_v ∘ Δ_v`. -/
lemma hyperProj_apply {p : ℕ} (y : MCCochain k G p) (m : MCCochainIdx G p) :
    (hyperDeletedData k G v).proj p y m = if v ∈ m.val.verts then 0 else y m := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, add_apply, ha, hb, add_apply]; split_ifs <;> simp
  | single m₀ c =>
    rw [hyperProj_single]
    by_cases hv₀ : v ∈ m₀.val.verts
    · rw [ite_eq_left hv₀, zero_apply]
      split_ifs with hv
      · rfl
      · rw [Finsupp.single_eq_of_ne]
        rintro rfl; exact hv hv₀
    · rw [ite_eq_right hv₀]
      split_ifs with hv
      · rw [Finsupp.single_eq_of_ne]
        rintro rfl; exact hv₀ hv
      · rfl

/-- Coefficient formula for the contraction `θ_v`. -/
lemma mcContractVert_apply {p : ℕ} (y : MCCochain k G (p + 1)) (m : MCCochainIdx G p) :
    mcContractVert k G v p y m = if hv : v ∈ m.val.verts then 0 else
      (-1 : k) ^ ltCount m.val.verts v * y (insertVertIdx G v m hv) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, add_apply, ha, hb]; split_ifs <;> simp [mul_add]
  | single m₀ c =>
    rw [mcContractVert_single']
    by_cases hv : v ∈ m.val.verts
    · rw [dite_eq_left hv]
      split_ifs with hv₀
      · rw [Finsupp.single_eq_of_ne]
        rintro rfl
        exact Finset.notMem_erase v m₀.val.verts hv
      · rfl
    · rw [dite_eq_right hv]
      by_cases hm : m₀ = insertVertIdx G v m hv
      · subst hm
        have hmem : v ∈ (insertVertIdx G v m hv).val.verts := Finset.mem_insert_self v _
        rw [dite_eq_left hmem, eraseVertIdx_insertVertIdx, Finsupp.single_eq_same,
          Finsupp.single_eq_same, insertVertIdx_verts, Finset.erase_insert hv, mul_comm]
      · rw [Finsupp.single_eq_of_ne (Ne.symm hm), mul_zero]
        split_ifs with hv₀
        · rw [Finsupp.single_eq_of_ne]
          rintro rfl
          exact hm (insertVertIdx_eraseVertIdx G v m₀ hv₀).symm
        · rfl

end Pointwise

end Hypergraph
