/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.Hypergraph.PointwiseOps
public import LieCohomology.Hypergraph.GradedCohom
public import Mathlib.LinearAlgebra.Quotient.Pi

/-!
# Constant-term subcomplex and slice decomposition for vertex deletion

For a finite simple hypergraph `G` with a vertex `v : V`, the constant-term subcomplex
`constSubHyper k G v` consists of cochains in `(hyperDeletedData k G v).deletedSub` whose support
monomials have zero multiplicity on the singleton edge `{v}` (`monomialSing G v m = 0`).

Main results:
1. `constSubHyper` and `constDiffHyper`: the deleted differential `D = P ∘ d` restricts to
   `constSubHyper`.
2. `mcCochainCast` and `incIdxLift`: degree-casting linear equivalence commuting with `mcDiff`,
   and the canonical inclusion `IncIdx G v p → IncIdx G v (p + 1)`.
3. `deletedDiff_embedSlice`: each crossing-signed slice embedding `embedSlice` (with singleton
   multiplicity `r = 0`) is a chain map from `C^{• - deg μ'}(L(G \ v))` to `deletedSub`.
4. `constCohomEquivProd`: the cohomology of `constDiffHyper` decomposes as the finite product
   `∏ μ' : IncIdx G v p, H^{p - deg μ'}(L(G \ v))`.
-/

@[expose] public section

universe u

namespace Hypergraph

open DaniMainkarHypergraph

section ConstSub

variable (k : Type u) [Field k] {V : Type u} [LinearOrder V] (G : SimpleHypergraph V) (v : V)

/-- The constant-term subcomplex of `(hyperDeletedData k G v).deletedSub n`: elements whose
support monomials all have singleton multiplicity `0` at `v`. -/
def constSubHyper (n : ℕ) : Submodule k ((hyperDeletedData k G v).deletedSub n) where
  carrier := { x | ∀ m ∈ x.val.support, monomialSing G v m = 0 }
  add_mem' {x y} hx hy m hm := by
    by_cases hmx : m ∈ x.val.support
    · exact hx m hmx
    · refine hy m (Finsupp.mem_support_iff.mpr ?_)
      have hne := Finsupp.mem_support_iff.mp hm
      rw [Submodule.coe_add, add_apply, Finsupp.notMem_support_iff.mp hmx, zero_add] at hne
      exact hne
  zero_mem' m hm := by simp at hm
  smul_mem' c {x} hx m hm :=
    hx m (Finsupp.mem_support_iff.mpr fun h0 ↦
      Finsupp.mem_support_iff.mp hm (by rw [Submodule.coe_smul, smul_apply, h0, smul_zero]))

/-- Membership characterization for `constSubHyper`. -/
lemma mem_constSubHyper_iff {n : ℕ} {x : (hyperDeletedData k G v).deletedSub n} :
    x ∈ constSubHyper k G v n ↔ ∀ m ∈ x.val.support, monomialSing G v m = 0 :=
  Iff.rfl

/-- The deleted differential `D = P ∘ d` preserves `constSubHyper`. -/
lemma deletedDiff_mem_constSubHyper {n : ℕ} {x : (hyperDeletedData k G v).deletedSub n}
    (hx : x ∈ constSubHyper k G v n) :
    (hyperDeletedData k G v).deletedDiff n x ∈ constSubHyper k G v (n + 1) := by
  rw [mem_constSubHyper_iff]
  intro m' hm'
  have hne : (hyperDeletedData k G v).proj (n + 1) (mcDiff k G n x.val) m' ≠ 0 :=
    Finsupp.mem_support_iff.mp hm'
  rw [hyperProj_apply] at hne
  split_ifs at hne with hv
  · exact absurd rfl hne
  · rw [mcDiff_apply, Finsupp.sum] at hne
    obtain ⟨m, hm, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hb : mcDiffBasis k G m m' ≠ 0 := fun h0 ↦ hterm (by rw [h0, mul_zero])
    obtain ⟨e, _, _, _, hedge⟩ := mcDiffBasis_apply_ne_zero k G hb
    have hsing := hx m hm
    unfold monomialSing at hsing ⊢
    by_cases hvs : ({v} : Finset V) ∈ G.edges
    · rw [dite_eq_left hvs] at hsing ⊢
      rw [hedge, edgeDec_apply, hsing, Nat.zero_sub]
    · rw [dite_eq_right hvs]

/-- Restriction of the deleted differential `D = P ∘ d` to `constSubHyper`. -/
noncomputable def constDiffHyper (n : ℕ) :
    constSubHyper k G v n →ₗ[k] constSubHyper k G v (n + 1) :=
  ((hyperDeletedData k G v).deletedDiff n).restrict fun _ hx ↦
    deletedDiff_mem_constSubHyper k G v hx

/-- Underlying value of `constDiffHyper`. -/
@[simp]
lemma coe_constDiffHyper (n : ℕ) (x : constSubHyper k G v n) :
    ((constDiffHyper k G v n x : constSubHyper k G v (n + 1)) :
      (hyperDeletedData k G v).deletedSub (n + 1)) =
      (hyperDeletedData k G v).deletedDiff n x.val := rfl

/-- Variant of `glueMonomial_decompose` when `monomialSing G v m = 0`, needing no singleton edge
hypothesis. -/
lemma glueMonomial_decompose_zero {p : ℕ} (m : MCCochainIdx G p) (hv : v ∉ m.val.verts)
    (hr : monomialSing G v m = 0) :
    (glueMonomial G v 0 (Or.inl rfl) (monomialInc G v m) (monomialDel G v m hv)).val = m := by
  have h := glueMonomial_decompose G v m hv
  generalize_proofs hvOpt at h
  have hEq : (glueMonomial G v 0 (Or.inl rfl) (monomialInc G v m) (monomialDel G v m hv)).val =
      (glueMonomial G v (monomialSing G v m) hvOpt
        (monomialInc G v m) (monomialDel G v m hv)).val := by
    generalize hr' : monomialSing G v m = r at hr hvOpt ⊢
    subst hr
    rfl
  exact hEq.trans h

/-- Every slice embedded with `r = 0` lies in `constSubHyper`. -/
lemma embedSlice_mem_constSubHyper {p : ℕ} (μ' : IncIdx G v p)
    (y : MCCochain k (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val)) :
    embedSlice k G v 0 (Or.inl rfl) μ' y ∈ constSubHyper k G v p := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | single mDel c =>
    rw [mem_constSubHyper_iff]
    intro m hm
    rw [embedSlice, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply] at hm
    have hEq : m = (glueMonomial G v 0 (Or.inl rfl) μ' mDel).val := by
      by_contra hne
      refine Finsupp.mem_support_iff.mp hm ?_
      rw [Submodule.coe_smul_of_tower, smul_apply, smul_apply,
        Finsupp.single_eq_of_ne hne, smul_zero, smul_zero]
    rw [hEq]
    exact glueMonomial_monomialSing G v 0 (Or.inl rfl) μ' mDel

/-- Every element of `constSubHyper` is the sum of its `r = 0` slices over `IncIdx G v p`. -/
lemma constSubHyper_eq_sum_embedSlice [Fintype V] {p : ℕ}
    {x : (hyperDeletedData k G v).deletedSub p} (hx : x ∈ constSubHyper k G v p) :
    x = ∑ μ' : IncIdx G v p,
      embedSlice k G v 0 (Or.inl rfl) μ' (extractSlice k G v 0 (Or.inl rfl) μ' x) := by
  classical
  let s := ∑ μ' : IncIdx G v p,
    embedSlice k G v 0 (Or.inl rfl) μ' (extractSlice k G v 0 (Or.inl rfl) μ' x)
  have hs : s ∈ constSubHyper k G v p :=
    Submodule.sum_mem _ fun μ' _ ↦ embedSlice_mem_constSubHyper k G v μ' _
  have hdiff : ∀ μ' : IncIdx G v p, extractSlice k G v 0 (Or.inl rfl) μ' (x - s) = 0 :=
    fun μ' ↦ by
      rw [map_sub, map_sum, Finset.sum_eq_single μ']
      · rw [extractSlice_embedSlice_self, sub_self]
      · intro μ₂ _ hne
        exact extractSlice_embedSlice_ne k G v (Or.inr hne.symm) _
      · intro h; exact absurd (Finset.mem_univ μ') h
  apply sub_eq_zero.mp; apply Subtype.ext; ext m
  by_cases hm : m ∈ (x - s).val.support
  · have hv : v ∉ m.val.verts := (mem_hyperDeletedSub_iff k G v).mp (x - s).property m hm
    have hsub : x - s ∈ constSubHyper k G v p := Submodule.sub_mem _ hx hs
    have hr : monomialSing G v m = 0 := hsub m hm
    let μ₀ := monomialInc G v m
    let m₀ := monomialDel G v m hv
    have h0 := congrArg (fun z ↦ z m₀) (hdiff μ₀)
    rw [extractSlice_apply, glueMonomial_decompose_zero G v m hv hr] at h0
    have hne : (-1 : k) ^ crossCount G v m₀.val.edges μ₀.val.val ≠ 0 :=
      pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    exact (mul_eq_zero.mp h0).resolve_left hne
  · exact Finsupp.notMem_support_iff.mp hm

end ConstSub

section CastAndLift

variable (k : Type u) [Field k] {V : Type u} [LinearOrder V]

/-- Degree-casting linear equivalence `MCCochain k G q ≃ₗ[k] MCCochain k G q'` for `q = q'`. -/
noncomputable def mcCochainCast (G : SimpleHypergraph V) {q q' : ℕ} (h : q = q') :
    MCCochain k G q ≃ₗ[k] MCCochain k G q' := by
  subst h; exact LinearEquiv.refl k _

omit [LinearOrder V] in
/-- Pointwise evaluation of `mcCochainCast`. -/
@[simp]
lemma mcCochainCast_apply (G : SimpleHypergraph V) {q q' : ℕ} (h : q = q')
    (y : MCCochain k G q) (m : MCCochainIdx G q') :
    mcCochainCast k G h y m = y ⟨m.val, m.property.trans h.symm⟩ := by
  subst h; rfl

omit [LinearOrder V] in
/-- Action of `mcCochainCast` on a basis element. -/
@[simp]
lemma mcCochainCast_single (G : SimpleHypergraph V) {q q' : ℕ} (h : q = q')
    (m : MCCochainIdx G q) (c : k) :
    mcCochainCast k G h (Finsupp.single m c) = Finsupp.single ⟨m.val, m.property.trans h⟩ c := by
  subst h; rfl

omit [LinearOrder V] in
/-- Composing `mcCochainCast` with its inverse cast is the identity. -/
@[simp]
lemma mcCochainCast_symm_apply (G : SimpleHypergraph V) {q q' : ℕ} (h : q = q')
    (y : MCCochain k G q') :
    mcCochainCast k G h (mcCochainCast k G h.symm y) = y := by
  subst h; rfl

/-- `mcCochainCast` commutes with `mcDiff`. -/
lemma mcCochainCast_mcDiff (G : SimpleHypergraph V) {q q' : ℕ} (h : q = q')
    (y : MCCochain k G q) :
    mcCochainCast k G (congrArg (· + 1) h) (mcDiff k G q y) =
      mcDiff k G q' (mcCochainCast k G h y) := by
  subst h; rfl

/-- `mcCochainCast` preserves membership in `mcCocycles`. -/
@[simp]
lemma mcCochainCast_mem_mcCocycles (G : SimpleHypergraph V) {q q' : ℕ} (h : q = q')
    (y : MCCochain k G q) :
    mcCochainCast k G h y ∈ mcCocycles k G q' ↔ y ∈ mcCocycles k G q := by
  subst h; rfl

/-- `mcCochainCast` preserves membership in `mcCoboundaries`. -/
@[simp]
lemma mcCochainCast_mem_mcCoboundaries (G : SimpleHypergraph V) {q q' : ℕ} (h : q = q')
    (y : MCCochain k G q) :
    mcCochainCast k G h y ∈ mcCoboundaries k G q' ↔ y ∈ mcCoboundaries k G q := by
  subst h; rfl

/-- In degree `q = 0`, membership in `mcCoboundaries` means equality to `0`. -/
lemma mem_mcCoboundaries_iff_eq_zero (G : SimpleHypergraph V) {q : ℕ} (hq : q = 0)
    (y : MCCochain k G q) :
    y ∈ mcCoboundaries k G q ↔ y = 0 := by
  subst hq; exact Submodule.mem_bot k

variable (G : SimpleHypergraph V) (v : V)

/-- Canonical inclusion `IncIdx G v p → IncIdx G v (p + 1)`. -/
def incIdxLift {p : ℕ} (μ' : IncIdx G v p) : IncIdx G v (p + 1) :=
  ⟨μ'.val, Nat.le_succ_of_le μ'.property⟩

omit [LinearOrder V] in
/-- Underlying multiset of `incIdxLift μ'`. -/
@[simp]
lemma incIdxLift_val {p : ℕ} (μ' : IncIdx G v p) :
    (incIdxLift G v μ').val = μ'.val := rfl

omit [LinearOrder V] in
/-- `incIdxLift` is injective. -/
lemma incIdxLift_injective {p : ℕ} : Function.Injective (incIdxLift G v (p := p)) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun z : IncIdx G v (p + 1) ↦ z.val) h)

omit [LinearOrder V] in
/-- Degree arithmetic for `incIdxLift`. -/
lemma incIdxLift_deg_eq {p : ℕ} (μ' : IncIdx G v p) :
    (p - incDegGe2 G v μ'.val.val) + 1 = (p + 1) - incDegGe2 G v (incIdxLift G v μ').val.val := by
  have := μ'.property
  dsimp only [incIdxLift]
  omega

omit [LinearOrder V] in
/-- Degree arithmetic for lifting a multiset of degree `≤ p` to degree `p + 1`. -/
lemma incIdx_sub_add_one {p : ℕ} (μ' : IncIdx G v (p + 1)) (h : incDegGe2 G v μ'.val.val ≤ p) :
    (p - incDegGe2 G v μ'.val.val) + 1 = (p + 1) - incDegGe2 G v μ'.val.val := by
  omega

end CastAndLift

section SignAndChainMap

variable {V : Type u} [LinearOrder V] (v : V)

/-- `invCount` is preserved by mapping both vertex sets along `Subtype.val`. -/
private lemma invCount_map_val (S T : Finset { u : V // u ≠ v }) :
    invCount (S.map ⟨Subtype.val, Subtype.val_injective⟩)
      (T.map ⟨Subtype.val, Subtype.val_injective⟩) = invCount S T := by
  unfold invCount
  symm
  refine Finset.card_bij (fun p _ ↦ (p.1.val, p.2.val)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map,
      Function.Embedding.coeFn_mk] at hp ⊢
    exact ⟨⟨⟨a, hp.1.1, rfl⟩, ⟨b, hp.1.2, rfl⟩⟩, hp.2⟩
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map,
      Function.Embedding.coeFn_mk] at hp
    obtain ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, hlt⟩ := hp
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hlt⟩, rfl⟩

/-- `edgeLt` is preserved by mapping vertex sets along `Subtype.val`. -/
private lemma edgeLt_map_val_iff (A B : Finset { u : V // u ≠ v }) :
    edgeLt (A.map ⟨Subtype.val, Subtype.val_injective⟩)
      (B.map ⟨Subtype.val, Subtype.val_injective⟩) ↔ edgeLt A B := by
  unfold edgeLt
  have hA : (A.map ⟨Subtype.val, Subtype.val_injective⟩).sort (· ≤ ·) =
      (A.sort (· ≤ ·)).map Subtype.val :=
    (Finset.map_sort (r := (· ≤ ·)) (r' := (· ≤ ·)) (f := ⟨Subtype.val, Subtype.val_injective⟩)
      (s := A) (fun _ _ _ _ ↦ Iff.rfl)).symm
  have hB : (B.map ⟨Subtype.val, Subtype.val_injective⟩).sort (· ≤ ·) =
      (B.sort (· ≤ ·)).map Subtype.val :=
    (Finset.map_sort (r := (· ≤ ·)) (r' := (· ≤ ·)) (f := ⟨Subtype.val, Subtype.val_injective⟩)
      (s := B) (fun _ _ _ _ ↦ Iff.rfl)).symm
  rw [hA, hB]
  generalize A.sort (· ≤ ·) = l₁
  generalize B.sort (· ≤ ·) = l₂
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp
    | cons b l₂ =>
      simp only [List.map_cons]
      constructor
      · intro h
        rw [List.cons_lt_cons_iff] at h ⊢
        rcases h with hlt | ⟨heq, htail⟩
        · exact Or.inl hlt
        · exact Or.inr ⟨Subtype.ext heq, (ih l₂).mp htail⟩
      · intro h
        rw [List.cons_lt_cons_iff] at h ⊢
        rcases h with hlt | ⟨heq, htail⟩
        · exact Or.inl hlt
        · exact Or.inr ⟨congrArg Subtype.val heq, (ih l₂).mpr htail⟩

variable (G : SimpleHypergraph V)

/-- Decomposition of `evenLtCount` on a glued monomial (with `r = 0`) at a deleted edge. -/
private lemma evenLtCount_glue_del {p : ℕ} (μ' : IncIdx G v p)
    (mDel : MCCochainIdx (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val))
    (eD : (G.deleteVertex v).Edge) :
    evenLtCount (glueMonomial G v 0 (Or.inl rfl) μ' mDel).val.val.edges (embedDelEdge G v eD) =
      evenLtCount mDel.val.edges eD + crossLt G v μ'.val.val eD := by
  classical
  let m := (glueMonomial G v 0 (Or.inl rfl) μ' mDel).val.val
  let S := m.edges.support.filter fun e' ↦
    Even e'.val.card ∧ edgeLt e'.val (embedDelEdge G v eD).val
  let A := (mDel.val.edges.support.filter fun e' ↦ Even e'.val.card ∧ edgeLt e'.val eD.val).map
    ⟨embedDelEdge G v, embedDelEdge_injective G v⟩
  let B := (μ'.val.val.support.filter fun eV ↦
    Even eV.val.val.card ∧
      edgeLt eV.val.val (eD.val.map ⟨Subtype.val, Subtype.val_injective⟩)).map
    ⟨Subtype.val, Subtype.val_injective⟩
  have hEq : S = A ∪ B := by
    ext e'
    simp only [S, A, B, Finset.mem_filter, Finset.mem_union, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hsupp, hev, hlt⟩
      by_cases hvin : v ∈ e'.val
      · have h2 : 2 ≤ e'.val.card := by
          have hpos := (G.nonempty_of_mem e'.val e'.property).card_pos
          have hne1 : e'.val.card ≠ 1 := fun h1 ↦ Nat.not_even_one (h1 ▸ hev)
          omega
        right
        refine ⟨⟨e', hvin, h2⟩, ⟨?_, hev, hlt⟩, rfl⟩
        rw [Finsupp.mem_support_iff] at hsupp ⊢
        rwa [← glueMonomial_edges_inc G v 0 (Or.inl rfl) μ' mDel ⟨e', hvin, h2⟩]
      · left
        let eD' := preimageDelEdge G v e' hvin
        have hEmb := embedDelEdge_preimageDelEdge G v e' hvin
        refine ⟨eD', ⟨?_, ?_, ?_⟩, hEmb⟩
        · rw [Finsupp.mem_support_iff] at hsupp ⊢
          rwa [← glueMonomial_edges_del G v 0 (Or.inl rfl) μ' mDel eD', hEmb]
        · rwa [preimageDelEdge_card]
        · have : edgeLt (embedDelEdge G v eD').val (embedDelEdge G v eD).val := by
            rwa [hEmb]
          exact (edgeLt_map_val_iff v eD'.val eD.val).mp this
    · rintro (⟨eD', ⟨hsupp, hev, hlt⟩, rfl⟩ | ⟨eV, ⟨hsupp, hev, hlt⟩, rfl⟩)
      · refine ⟨?_, ?_, (edgeLt_map_val_iff v eD'.val eD.val).mpr hlt⟩
        · rw [Finsupp.mem_support_iff] at hsupp ⊢
          rwa [glueMonomial_edges_del G v 0 (Or.inl rfl) μ' mDel eD']
        · simpa [embedDelEdge] using hev
      · refine ⟨?_, hev, hlt⟩
        · rw [Finsupp.mem_support_iff] at hsupp ⊢
          rwa [glueMonomial_edges_inc G v 0 (Or.inl rfl) μ' mDel eV]
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun e' hA hB ↦ by
    obtain ⟨eD', _, rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨eV, _, hEq⟩ := Finset.mem_map.mp hB
    exact edge_ne_embedDelEdge G v eV eD' hEq
  have hcard := congrArg Finset.card hEq
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map] at hcard
  exact hcard

/-- Removing one copy of an odd-sized edge does not change `crossCount`. -/
private lemma crossCount_edgeDec_odd (μDel : (G.deleteVertex v).Edge →₀ ℕ)
    (μV : IncEdgeGe2 G v →₀ ℕ) (eD : (G.deleteVertex v).Edge)
    (hodd : ¬Even eD.val.card) :
    crossCount G v (edgeDec μDel eD) μV = crossCount G v μDel μV := by
  classical
  unfold crossCount
  congr 1; ext ⟨e₁, e₂⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finsupp.mem_support_iff, edgeDec_apply]
  constructor
  · rintro ⟨⟨h1, h2⟩, hev1, hev2, hlt⟩
    refine ⟨⟨?_, h2⟩, hev1, hev2, hlt⟩
    intro h0; apply h1; simp [h0]
  · rintro ⟨⟨h1, h2⟩, hev1, hev2, hlt⟩
    have hne : e₁ ≠ eD := fun h ↦ hodd (h ▸ hev1)
    exact ⟨⟨by simp [Finsupp.single_eq_of_ne hne, h1], h2⟩, hev1, hev2, hlt⟩

variable (k : Type u) [Field k]

/-- Sign identity comparing `mcDiff` on a glued monomial with `mcDiff` on its deleted slice. -/
private lemma diffSign_glue_eq {p : ℕ} (μ' : IncIdx G v p)
    (mDel : MCCochainIdx (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val))
    (eD : (G.deleteVertex v).Edge) (heD : eD ∈ mDel.val.edges.support) :
    (-1 : k) ^ (crossCount G v (edgeDec mDel.val.edges eD) μ'.val.val +
        crossCount G v mDel.val.edges μ'.val.val +
        diffSignExp (glueMonomial G v 0 (Or.inl rfl) μ' mDel).val.val (embedDelEdge G v eD)) =
      (-1 : k) ^ diffSignExp mDel.val eD := by
  have hcardV : (glueMonomial G v 0 (Or.inl rfl) μ' mDel).val.val.verts.card =
      mDel.val.verts.card := Finset.card_map _
  have hinv : invCount (glueMonomial G v 0 (Or.inl rfl) μ' mDel).val.val.verts
      (embedDelEdge G v eD).val = invCount mDel.val.verts eD.val :=
    invCount_map_val v mDel.val.verts eD.val
  have hcardE : (embedDelEdge G v eD).val.card = eD.val.card := Finset.card_map _
  have hev_iff : Even (embedDelEdge G v eD).val.card ↔ Even eD.val.card := by rw [hcardE]
  unfold diffSignExp
  rw [hcardV, hinv]
  by_cases hev : Even eD.val.card
  · have h1 : mDel.val.edges eD = 1 := by
      have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp heD)
      have hle := mDel.val.even_le_one eD hev
      omega
    have hcc := crossCount_eq_erase_add_crossLt G v mDel.val.edges μ'.val.val eD heD hev h1
    have hevlt := evenLtCount_glue_del v G μ' mDel eD
    rw [ite_eq_left (hev_iff.mpr hev), ite_eq_left hev, hevlt, hcc]
    have hpar : crossCount G v (edgeDec mDel.val.edges eD) μ'.val.val +
        (crossCount G v (edgeDec mDel.val.edges eD) μ'.val.val + crossLt G v μ'.val.val eD) +
        (mDel.val.verts.card + invCount mDel.val.verts eD.val +
          (evenLtCount mDel.val.edges eD + crossLt G v μ'.val.val eD)) =
        (mDel.val.verts.card + invCount mDel.val.verts eD.val + evenLtCount mDel.val.edges eD) +
        2 * (crossCount G v (edgeDec mDel.val.edges eD) μ'.val.val +
          crossLt G v μ'.val.val eD) := by omega
    rw [hpar, pow_add, pow_mul]; norm_num
  · have hcc := crossCount_edgeDec_odd v G mDel.val.edges μ'.val.val eD hev
    rw [ite_eq_right (mt hev_iff.mp hev), ite_eq_right hev, hcc]
    have hpar : crossCount G v mDel.val.edges μ'.val.val +
        crossCount G v mDel.val.edges μ'.val.val +
        (mDel.val.verts.card + invCount mDel.val.verts eD.val + 0) =
        (mDel.val.verts.card + invCount mDel.val.verts eD.val + 0) +
        2 * crossCount G v mDel.val.edges μ'.val.val := by omega
    rw [hpar, pow_add, pow_mul]; norm_num

/-- Helper evaluating `(deletedDiff p (embedSlice 0 μ' (single mDel 1)))` at a glued monomial. -/
private lemma deletedDiff_embedSlice_single_apply {p : ℕ}
    (μ' : IncIdx G v p) (μ'' : IncIdx G v (p + 1))
    (mDel : MCCochainIdx (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val))
    (mDel' : MCCochainIdx (G.deleteVertex v) (p + 1 - incDegGe2 G v μ''.val.val)) :
    ((hyperDeletedData k G v).deletedDiff p
      (embedSlice k G v 0 (Or.inl rfl) μ' (Finsupp.single mDel 1))).val
      (glueMonomial G v 0 (Or.inl rfl) μ'' mDel').val =
      (-1 : k) ^ crossCount G v mDel.val.edges μ'.val.val *
        mcDiffBasis k G (glueMonomial G v 0 (Or.inl rfl) μ' mDel).val
          (glueMonomial G v 0 (Or.inl rfl) μ'' mDel').val := by
  change (hyperDeletedData k G v).proj (p + 1)
    (mcDiff k G p (embedSlice k G v 0 (Or.inl rfl) μ' (Finsupp.single mDel 1)).val)
    (glueMonomial G v 0 (Or.inl rfl) μ'' mDel').val = _
  rw [hyperProj_apply, ite_eq_right (glueMonomial G v 0 (Or.inl rfl) μ'' mDel').property,
    embedSlice, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]
  rw [show ((⟨(-1 : k) ^ crossCount G v mDel.val.edges μ'.val.val •
      Finsupp.single (glueMonomial G v 0 (Or.inl rfl) μ' mDel).val 1, _⟩ :
      (hyperDeletedData k G v).deletedSub p) : MCCochain k G p) =
    (-1 : k) ^ crossCount G v mDel.val.edges μ'.val.val •
      Finsupp.single (glueMonomial G v 0 (Or.inl rfl) μ' mDel).val 1 from rfl,
    map_smul, mcDiff_single, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, one_mul]

/-- On a single glued basis element with `r = 0`, `extractSlice` of `deletedDiff` vanishes
for any `μ'' ≠ incIdxLift μ'`. -/
private lemma extractSlice_deletedDiff_embedSlice_single_ne {p : ℕ}
    (μ' : IncIdx G v p) (μ'' : IncIdx G v (p + 1)) (hne : μ'' ≠ incIdxLift G v μ')
    (mDel : MCCochainIdx (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val)) :
    extractSlice k G v 0 (Or.inl rfl) μ''
      ((hyperDeletedData k G v).deletedDiff p
        (embedSlice k G v 0 (Or.inl rfl) μ' (Finsupp.single mDel 1))) = 0 := by
  ext mDel'
  rw [extractSlice_apply, zero_apply, deletedDiff_embedSlice_single_apply]
  have hb0 : mcDiffBasis k G (glueMonomial G v 0 (Or.inl rfl) μ' mDel).val
      (glueMonomial G v 0 (Or.inl rfl) μ'' mDel').val = 0 := by
    by_contra hnb
    obtain ⟨e, _, _, hvEq, hedgeEq⟩ := mcDiffBasis_apply_ne_zero k G hnb
    have hve : v ∉ e.val := fun hv ↦
      (glueMonomial G v 0 (Or.inl rfl) μ'' mDel').property
        (by rw [hvEq]; exact Finset.mem_union_right _ hv)
    apply hne; apply Subtype.ext; apply Subtype.ext; ext eV
    have hne_e : eV.val ≠ e := fun h ↦ hve (h ▸ eV.property.1)
    have h1 := congrArg (fun f : G.Edge →₀ ℕ ↦ f eV.val) hedgeEq
    rw [glueMonomial_edges_inc, edgeDec_apply, Finsupp.single_eq_of_ne hne_e, Nat.sub_zero,
      glueMonomial_edges_inc] at h1
    exact h1
  simp [hb0]

/-- On a single glued basis element with `r = 0`, `extractSlice` at `incIdxLift μ'` of `deletedDiff`
equals `mcCochainCast (mcDiff (single mDel 1))`. -/
private lemma extractSlice_deletedDiff_embedSlice_single_self {p : ℕ}
    (μ' : IncIdx G v p)
    (mDel : MCCochainIdx (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val)) :
    extractSlice k G v 0 (Or.inl rfl) (incIdxLift G v μ')
      ((hyperDeletedData k G v).deletedDiff p
        (embedSlice k G v 0 (Or.inl rfl) μ' (Finsupp.single mDel 1))) =
      mcCochainCast k (G.deleteVertex v) (incIdxLift_deg_eq G v μ')
        (mcDiff k (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val) (Finsupp.single mDel 1)) := by
  ext mDel'
  let m := (glueMonomial G v 0 (Or.inl rfl) μ' mDel).val
  let m' := (glueMonomial G v 0 (Or.inl rfl) (incIdxLift G v μ') mDel').val
  let mDel₀ : MCCochainIdx (G.deleteVertex v) ((p - incDegGe2 G v μ'.val.val) + 1) :=
    ⟨mDel'.val, mDel'.property.trans (incIdxLift_deg_eq G v μ').symm⟩
  rw [extractSlice_apply, mcCochainCast_apply, mcDiff_single, one_smul,
    deletedDiff_embedSlice_single_apply]
  have hcc_eq : crossCount G v mDel'.val.edges (incIdxLift G v μ').val.val =
      crossCount G v mDel'.val.edges μ'.val.val := rfl
  rw [hcc_eq]
  by_cases hex : ∃ eD ∈ mDel.val.edges.support, Disjoint mDel.val.verts eD.val ∧
      mDel₀.val.verts = mDel.val.verts ∪ eD.val ∧ mDel₀.val.edges = edgeDec mDel.val.edges eD
  · obtain ⟨eD, heD, hdisjD, hvD, hedgeD⟩ := hex
    let e := embedDelEdge G v eD
    have he : e ∈ m.val.edges.support := by
      rw [Finsupp.mem_support_iff] at heD ⊢
      rwa [glueMonomial_edges_del G v 0 (Or.inl rfl) μ' mDel eD]
    have hdisj : Disjoint m.val.verts e.val := Finset.disjoint_left.mpr fun u hu1 hu2 ↦ by
      obtain ⟨x, hx1, rfl⟩ := Finset.mem_map.mp hu1
      obtain ⟨y, hy2, hxy⟩ := Finset.mem_map.mp hu2
      exact Finset.disjoint_left.mp hdisjD hx1 (Subtype.ext hxy ▸ hy2)
    have hvG : m'.val.verts = m.val.verts ∪ e.val := by
      change mDel'.val.verts.map ⟨Subtype.val, Subtype.val_injective⟩ =
        mDel.val.verts.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
          eD.val.map ⟨Subtype.val, Subtype.val_injective⟩
      rw [← Finset.map_union]
      exact congrArg (Finset.map ⟨Subtype.val, Subtype.val_injective⟩) hvD
    have hedgeG : m'.val.edges = edgeDec m.val.edges e := by
      ext e'
      by_cases hvin : v ∈ e'.val
      · by_cases h2 : 2 ≤ e'.val.card
        · have hne_e : e' ≠ e := edge_ne_embedDelEdge G v ⟨e', hvin, h2⟩ eD
          rw [edgeDec_apply, Finsupp.single_eq_of_ne hne_e, Nat.sub_zero]
          exact (glueMonomial_edges_inc G v 0 (Or.inl rfl) (incIdxLift G v μ') mDel'
            ⟨e', hvin, h2⟩).trans
            (glueMonomial_edges_inc G v 0 (Or.inl rfl) μ' mDel ⟨e', hvin, h2⟩).symm
        · have hpos := (G.nonempty_of_mem e'.val e'.property).card_pos
          have heq_s : e'.val = {v} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hvin, fun w hw ↦ by
            by_contra hne
            have hsub : ({v, w} : Finset V) ⊆ e'.val := by
              intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hvin
              · exact (Finset.mem_singleton.mp hx') ▸ hw
            have := Finset.card_le_card hsub
            simp [Ne.symm hne] at this; omega⟩
          have hmemS : ({v} : Finset V) ∈ G.edges := heq_s ▸ e'.property
          have heEq : e' = ⟨{v}, hmemS⟩ := Subtype.ext heq_s
          subst heEq
          have hne_e : (⟨{v}, hmemS⟩ : G.Edge) ≠ e := fun h ↦
            v_notMem_embedDelEdge G v eD (by
              have : ({v} : Finset V) = (embedDelEdge G v eD).val := congrArg Subtype.val h
              rw [← this]; exact Finset.mem_singleton_self v)
          rw [edgeDec_apply, Finsupp.single_eq_of_ne hne_e, Nat.sub_zero]
          exact (glueMonomial_edges_sing G v 0 hmemS (incIdxLift G v μ') mDel').trans
            (glueMonomial_edges_sing G v 0 hmemS μ' mDel).symm
      · let eD' := preimageDelEdge G v e' hvin
        have hEmb := embedDelEdge_preimageDelEdge G v e' hvin
        rw [← hEmb, glueMonomial_edges_del, edgeDec_apply, glueMonomial_edges_del]
        have h1 := congrArg (fun f : (G.deleteVertex v).Edge →₀ ℕ ↦ f eD') hedgeD
        rw [edgeDec_apply] at h1
        have hsing : Finsupp.single e (1 : ℕ) (embedDelEdge G v eD') =
            Finsupp.single eD (1 : ℕ) eD' := by
          by_cases hEq : eD' = eD
          · subst hEq; simp [e]
          · rw [Finsupp.single_eq_of_ne (fun h ↦ hEq (embedDelEdge_injective G v h)),
              Finsupp.single_eq_of_ne hEq]
        rw [hsing]
        exact h1
    rw [mcDiffBasis_apply_of_eq k G m m' he hdisj hvG hedgeG,
      mcDiffBasis_apply_of_eq k (G.deleteVertex v) mDel mDel₀ heD hdisjD (by convert hvD) hedgeD,
      glueMonomial_edges_del G v 0 (Or.inl rfl) μ' mDel eD]
    have hsign := diffSign_glue_eq v G k μ' mDel eD heD
    have hmd : mDel'.val.edges = edgeDec mDel.val.edges eD := hedgeD
    rw [← hmd] at hsign
    calc (-1 : k) ^ crossCount G v mDel'.val.edges μ'.val.val *
            ((-1 : k) ^ crossCount G v mDel.val.edges μ'.val.val *
              ((mDel.val.edges eD : k) * (-1 : k) ^ diffSignExp m.val e))
        = (mDel.val.edges eD : k) *
            (-1 : k) ^ (crossCount G v mDel'.val.edges μ'.val.val +
              crossCount G v mDel.val.edges μ'.val.val + diffSignExp m.val e) := by
          rw [pow_add, pow_add]; ring
      _ = (mDel.val.edges eD : k) * (-1 : k) ^ diffSignExp mDel.val eD := by rw [hsign]
  · have hbD : mcDiffBasis k (G.deleteVertex v) mDel mDel₀ = 0 := by
      by_contra hnb
      obtain ⟨eD, heD, hdisjD, hvD, hedgeD⟩ := mcDiffBasis_apply_ne_zero k (G.deleteVertex v) hnb
      exact hex ⟨eD, heD, hdisjD, by convert hvD, hedgeD⟩
    have hbG : mcDiffBasis k G m m' = 0 := by
      by_contra hnb
      obtain ⟨e, he, hdisj, hvG, hedgeG⟩ := mcDiffBasis_apply_ne_zero k G hnb
      have hve : v ∉ e.val := fun hv ↦
        (glueMonomial G v 0 (Or.inl rfl) (incIdxLift G v μ') mDel').property
          (by rw [hvG]; exact Finset.mem_union_right _ hv)
      let eD := preimageDelEdge G v e hve
      have hEmb := embedDelEdge_preimageDelEdge G v e hve
      apply hex
      refine ⟨eD, ?_, ?_, ?_, ?_⟩
      · rw [Finsupp.mem_support_iff] at he ⊢
        rwa [← glueMonomial_edges_del G v 0 (Or.inl rfl) μ' mDel eD, hEmb]
      · refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦
          Finset.disjoint_left.mp hdisj
            (Finset.mem_map.mpr ⟨x, hx1, rfl⟩)
            (hEmb ▸ Finset.mem_map.mpr ⟨x, hx2, rfl⟩)
      · apply Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩
        rw [Finset.map_union]
        exact hvG.trans (by rw [← hEmb]; rfl)
      · ext eD'
        rw [edgeDec_apply]
        have h1 := congrArg (fun f : G.Edge →₀ ℕ ↦ f (embedDelEdge G v eD')) hedgeG
        rw [glueMonomial_edges_del, edgeDec_apply, glueMonomial_edges_del] at h1
        have hsing : Finsupp.single e (1 : ℕ) (embedDelEdge G v eD') =
            Finsupp.single eD (1 : ℕ) eD' := by
          by_cases hEq : eD' = eD
          · subst hEq
            have : e = embedDelEdge G v eD := hEmb.symm
            rw [this]; simp
          · rw [Finsupp.single_eq_of_ne
                (fun h ↦ hEq (embedDelEdge_injective G v (h.trans hEmb.symm))),
              Finsupp.single_eq_of_ne hEq]
        rwa [hsing] at h1
    change (-1 : k) ^ crossCount G v mDel'.val.edges μ'.val.val *
        ((-1 : k) ^ crossCount G v mDel.val.edges μ'.val.val * mcDiffBasis k G m m') =
      mcDiffBasis k (G.deleteVertex v) mDel mDel₀
    rw [hbD, hbG, mul_zero, mul_zero]

/-- **Chain-map lemma**: each crossing-signed slice embedding `embedSlice` (with `r = 0`)
intertwines `mcDiff` on `G \ v` with `deletedDiff` on `G`. -/
lemma deletedDiff_embedSlice [Finite V] {p : ℕ} (μ' : IncIdx G v p)
    (y : MCCochain k (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val)) :
    (hyperDeletedData k G v).deletedDiff p (embedSlice k G v 0 (Or.inl rfl) μ' y) =
      embedSlice k G v 0 (Or.inl rfl) (incIdxLift G v μ')
        (mcCochainCast k (G.deleteVertex v) (incIdxLift_deg_eq G v μ')
          (mcDiff k (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val) y)) := by
  let _ := Fintype.ofFinite V
  induction y using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb =>
    simp only [map_add, ha, hb]
  | single mDel c =>
    have h1 : Finsupp.single mDel c = c • Finsupp.single mDel (1 : k) := by
      rw [Finsupp.smul_single_one]
    rw [h1, map_smul, map_smul, map_smul, map_smul, map_smul]
    congr 1
    have hmem : (hyperDeletedData k G v).deletedDiff p
        (embedSlice k G v 0 (Or.inl rfl) μ' (Finsupp.single mDel 1)) ∈
        constSubHyper k G v (p + 1) :=
      deletedDiff_mem_constSubHyper k G v (embedSlice_mem_constSubHyper k G v μ' _)
    rw [constSubHyper_eq_sum_embedSlice k G v hmem, Finset.sum_eq_single (incIdxLift G v μ')]
    · rw [extractSlice_deletedDiff_embedSlice_single_self]
    · intro μ'' _ hne
      rw [extractSlice_deletedDiff_embedSlice_single_ne v G k μ' μ'' hne mDel, map_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

end SignAndChainMap

section CohomologyDecomp

variable (k : Type u) [Field k] {V : Type u} [Fintype V] [LinearOrder V]
  (G : SimpleHypergraph V) (v : V)

/-- Slice decomposition of `constSubHyper k G v n` into the product of cochain spaces of
`G.deleteVertex v`. -/
noncomputable def constSubEquivPi (n : ℕ) :
    constSubHyper k G v n ≃ₗ[k]
      ((μ' : IncIdx G v n) → MCCochain k (G.deleteVertex v) (n - incDegGe2 G v μ'.val.val)) where
  toFun x μ' := extractSlice k G v 0 (Or.inl rfl) μ' x.val
  map_add' x y := by funext μ'; simp
  map_smul' c x := by funext μ'; simp
  invFun y := ⟨∑ μ' : IncIdx G v n, embedSlice k G v 0 (Or.inl rfl) μ' (y μ'),
    Submodule.sum_mem _ fun μ' _ ↦ embedSlice_mem_constSubHyper k G v μ' (y μ')⟩
  left_inv x := Subtype.ext (constSubHyper_eq_sum_embedSlice k G v x.property).symm
  right_inv y := by
    funext μ'
    dsimp only
    rw [map_sum, Finset.sum_eq_single μ']
    · exact extractSlice_embedSlice_self k G v 0 (Or.inl rfl) μ' (y μ')
    · intro μ'' _ hne
      exact extractSlice_embedSlice_ne k G v (Or.inr hne.symm) _
    · intro h; exact absurd (Finset.mem_univ μ') h

/-- Action of `constDiffHyper` in slice coordinates: at `incIdxLift μ₀` it applies `mcDiff`, and
at slices of degree `p + 1` it is `0`. -/
private lemma constSubEquivPi_constDiffHyper {p : ℕ} (x : constSubHyper k G v p)
    (μ' : IncIdx G v (p + 1)) :
    constSubEquivPi k G v (p + 1) (constDiffHyper k G v p x) μ' =
      if h : incDegGe2 G v μ'.val.val ≤ p then
        mcCochainCast k (G.deleteVertex v) (incIdx_sub_add_one G v μ' h)
          (mcDiff k (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val)
            (constSubEquivPi k G v p x ⟨μ'.val, h⟩))
      else 0 := by
  classical
  have hx := constSubHyper_eq_sum_embedSlice k G v x.property
  change extractSlice k G v 0 (Or.inl rfl) μ'
    ((hyperDeletedData k G v).deletedDiff p x.val) = _
  conv_lhs => rw [hx]
  rw [map_sum, map_sum]
  by_cases h : incDegGe2 G v μ'.val.val ≤ p
  · rw [dite_eq_left h, Finset.sum_eq_single ⟨μ'.val, h⟩]
    · rw [deletedDiff_embedSlice]
      exact extractSlice_embedSlice_self k G v 0 (Or.inl rfl) (incIdxLift G v ⟨μ'.val, h⟩) _
    · intro μ₀ _ hne
      rw [deletedDiff_embedSlice]
      exact extractSlice_embedSlice_ne k G v
        (Or.inr fun hEq ↦ hne (incIdxLift_injective G v hEq.symm)) _
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [dite_eq_right h]
    exact Finset.sum_eq_zero fun μ₀ _ ↦ by
      rw [deletedDiff_embedSlice]
      exact extractSlice_embedSlice_ne k G v
        (Or.inr fun hEq ↦ h (by
          have : (incIdxLift G v μ₀).val = μ'.val := congrArg Subtype.val hEq.symm
          rw [← this]; exact μ₀.property)) _

/-- `constSubEquivPi` identifies `ker (constDiffHyper p)` with the product of cocycle spaces
`mcCocycles`. -/
lemma mem_ker_constDiffHyper_iff (p : ℕ) (x : constSubHyper k G v p) :
    x ∈ LinearMap.ker (constDiffHyper k G v p) ↔
      ∀ μ' : IncIdx G v p,
        constSubEquivPi k G v p x μ' ∈
          mcCocycles k (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hx μ'
    have h0 := congrFun (congrArg (constSubEquivPi k G v (p + 1)) hx) (incIdxLift G v μ')
    have hle : incDegGe2 G v (incIdxLift G v μ').val.val ≤ p := μ'.property
    rw [map_zero, Pi.zero_apply, constSubEquivPi_constDiffHyper, dite_eq_left hle] at h0
    rw [mcCocycles, LinearMap.mem_ker]
    exact (mcCochainCast k (G.deleteVertex v)
      (incIdx_sub_add_one G v (incIdxLift G v μ') μ'.property)).map_eq_zero_iff.mp h0
  · intro h
    apply (constSubEquivPi k G v (p + 1)).injective
    funext μ'
    rw [map_zero, Pi.zero_apply, constSubEquivPi_constDiffHyper]
    by_cases hle : incDegGe2 G v μ'.val.val ≤ p
    · rw [dite_eq_left hle,
        show mcDiff k (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val)
          (constSubEquivPi k G v p x ⟨μ'.val, hle⟩) = 0 from h ⟨μ'.val, hle⟩, map_zero]
    · rw [dite_eq_right hle]

/-- `constSubEquivPi` identifies `gradedCoboundaries (constDiffHyper)` with the product of
coboundary spaces `mcCoboundaries`. -/
lemma mem_coboundaries_constDiffHyper_iff (p : ℕ) (x : constSubHyper k G v p) :
    x ∈ gradedCoboundaries (constDiffHyper k G v) p ↔
      ∀ μ' : IncIdx G v p,
        constSubEquivPi k G v p x μ' ∈
          mcCoboundaries k (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val) := by
  cases p with
  | zero =>
    rw [gradedCoboundaries_zero, Submodule.mem_bot]
    constructor
    · rintro rfl μ'
      rw [mem_mcCoboundaries_iff_eq_zero k (G.deleteVertex v) (Nat.zero_sub _)]
      simp
    · intro h
      apply (constSubEquivPi k G v 0).injective
      funext μ'
      exact (mem_mcCoboundaries_iff_eq_zero k (G.deleteVertex v) (Nat.zero_sub _) _).mp (h μ')
  | succ q =>
    rw [gradedCoboundaries_succ, LinearMap.mem_range]
    constructor
    · rintro ⟨z, rfl⟩ μ'
      rw [constSubEquivPi_constDiffHyper]
      by_cases hle : incDegGe2 G v μ'.val.val ≤ q
      · rw [dite_eq_left hle, mcCochainCast_mem_mcCoboundaries]
        exact ⟨constSubEquivPi k G v q z ⟨μ'.val, hle⟩, rfl⟩
      · rw [dite_eq_right hle]
        exact Submodule.zero_mem _
    · intro h
      have hpre : ∀ μ₀ : IncIdx G v q,
          ∃ w : MCCochain k (G.deleteVertex v) (q - incDegGe2 G v μ₀.val.val),
            mcCochainCast k (G.deleteVertex v)
              (incIdx_sub_add_one G v (incIdxLift G v μ₀) μ₀.property)
              (mcDiff k (G.deleteVertex v) (q - incDegGe2 G v μ₀.val.val) w) =
              constSubEquivPi k G v (q + 1) x (incIdxLift G v μ₀) := fun μ₀ ↦ by
        have hmem := h (incIdxLift G v μ₀)
        have hd := incIdx_sub_add_one G v (incIdxLift G v μ₀) (by exact μ₀.property)
        have hcast := (mcCochainCast_mem_mcCoboundaries k (G.deleteVertex v) hd.symm _).mpr hmem
        rcases hcast with ⟨w, hw⟩
        exact ⟨w, by
          change mcCochainCast k (G.deleteVertex v) hd
            (mcDiff k (G.deleteVertex v) (q - incDegGe2 G v (incIdxLift G v μ₀).val.val) w) = _
          rw [hw, mcCochainCast_symm_apply]⟩
      choose w hw using hpre
      refine ⟨(constSubEquivPi k G v q).symm w, ?_⟩
      apply (constSubEquivPi k G v (q + 1)).injective
      funext μ'
      rw [constSubEquivPi_constDiffHyper, LinearEquiv.apply_symm_apply]
      by_cases hle : incDegGe2 G v μ'.val.val ≤ q
      · rw [dite_eq_left hle]
        exact hw ⟨μ'.val, hle⟩
      · rw [dite_eq_right hle]
        have hzero : (q + 1) - incDegGe2 G v μ'.val.val = 0 := by
          have := μ'.property; omega
        exact ((mem_mcCoboundaries_iff_eq_zero k (G.deleteVertex v) hzero _).mp (h μ')).symm

/-- The cohomology of the constant-term subcomplex `constDiffHyper` decomposes as the finite
product of hypergraph cohomologies of `G.deleteVertex v`. -/
noncomputable def constCohomEquivProd (p : ℕ) :
    GradedCohom (constDiffHyper k G v) p ≃ₗ[k]
      ((μ' : IncIdx G v p) →
        HyperCohomology k (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val)) := by
  classical
  let Z : (μ' : IncIdx G v p) → Type u :=
    fun μ' ↦ mcCocycles k (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val)
  let B : (μ' : IncIdx G v p) → Submodule k (Z μ') :=
    fun μ' ↦ (mcCoboundaries k (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val)).comap
      (mcCocycles k (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val)).subtype
  let f : LinearMap.ker (constDiffHyper k G v p) ≃ₗ[k] ((μ' : IncIdx G v p) → Z μ') :=
    { toFun := fun x μ' ↦ ⟨constSubEquivPi k G v p x.val μ',
        (mem_ker_constDiffHyper_iff k G v p x.val).mp x.property μ'⟩
      map_add' := fun x y ↦ by funext μ'; apply Subtype.ext; simp
      map_smul' := fun c x ↦ by funext μ'; apply Subtype.ext; simp
      invFun := fun y ↦ ⟨(constSubEquivPi k G v p).symm (fun μ' ↦ (y μ').val),
        (mem_ker_constDiffHyper_iff k G v p _).mpr fun μ' ↦ by
          simp [(y μ').property]⟩
      left_inv := fun x ↦ Subtype.ext (by simp)
      right_inv := fun y ↦ by funext μ'; apply Subtype.ext; simp }
  let e1 : GradedCohom (constDiffHyper k G v) p ≃ₗ[k]
      (((μ' : IncIdx G v p) → Z μ') ⧸ Submodule.pi Set.univ B) :=
    Submodule.Quotient.equiv _ _ f <| by
      ext y
      rw [Submodule.mem_map_equiv]
      change f.symm y ∈ (gradedCoboundaries (constDiffHyper k G v) p).comap
        (LinearMap.ker (constDiffHyper k G v p)).subtype ↔ _
      rw [Submodule.mem_comap, Submodule.subtype_apply,
        mem_coboundaries_constDiffHyper_iff, Submodule.mem_pi]
      simp only [f, B, LinearEquiv.coe_symm_mk, Submodule.mem_comap,
        LinearEquiv.apply_symm_apply, Set.mem_univ, forall_const]
      rfl
  exact e1.trans (Submodule.quotientPi B)

end CohomologyDecomp

end Hypergraph
