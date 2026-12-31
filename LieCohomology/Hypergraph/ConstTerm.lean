/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.Hypergraph.PointwiseOps

/-!
# The constant-term projection for a singleton edge (Aldi–Bevins 2024, §4)

Let `{v}` be a `1`-edge of `G`, with even degree-`0` generator `t = x_{ {v} }^*`. Basis monomials
of `C^•(L(G))` are polynomial in `t`. This file studies

* `constProj`: the projection onto monomials not divisible by `t` (the *constant term* in `t`);
* `lowerSingleton`: division by `t` (coefficientwise shift), so that
  `x = constProj x + t · lowerSingleton x` (`constProj_add_mulSingleton_lower`);
* `incWeight`: the total multiplicity of edges containing `v`, which the connecting map
  `δ = θ_v ∘ d` lowers by exactly one (`connectingMap_pow_eq_zero`), so `δ` is locally nilpotent
  on the deleted subcomplex and uniformly nilpotent on its constant part.
-/

@[expose] public section

universe u

namespace Hypergraph

open DaniMainkarHypergraph

section ConstTerm

variable (k : Type u) [Field k] {V : Type u} [LinearOrder V] (G : SimpleHypergraph V) (v : V)

/-- Projection onto the span of monomials with singleton multiplicity `monomialSing G v m = 0`. -/
noncomputable def constProj (p : ℕ) : MCCochain k G p →ₗ[k] MCCochain k G p := by
  classical
  exact (Finsupp.supported k k {m : MCCochainIdx G p | monomialSing G v m = 0}).subtype ∘ₗ
    Finsupp.restrictDom k k {m : MCCochainIdx G p | monomialSing G v m = 0}

/-- Coefficient formula for `constProj`. -/
lemma constProj_apply {p : ℕ} (x : MCCochain k G p) (m : MCCochainIdx G p) :
    constProj k G v p x m = if monomialSing G v m = 0 then x m else 0 := by
  classical
  simp only [constProj, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
    Finsupp.restrictDom_apply, Finsupp.filter_apply, Set.mem_ofPred_eq]

/-- `constProj` is idempotent. -/
lemma constProj_constProj {p : ℕ} (x : MCCochain k G p) :
    constProj k G v p (constProj k G v p x) = constProj k G v p x := by
  ext m; simp only [constProj_apply]; split_ifs <;> rfl

/-- The support of `constProj x` consists of monomials with singleton multiplicity `0`. -/
lemma monomialSing_eq_zero_of_mem_support_constProj {p : ℕ} {x : MCCochain k G p}
    {m : MCCochainIdx G p} (hm : m ∈ (constProj k G v p x).support) : monomialSing G v m = 0 := by
  by_contra h
  exact Finsupp.mem_support_iff.mp hm (by rw [constProj_apply, ite_eq_right h])

/-- The support of `constProj x` is contained in that of `x`. -/
lemma support_constProj_subset {p : ℕ} (x : MCCochain k G p) :
    (constProj k G v p x).support ⊆ x.support := fun m hm ↦ by
  rw [Finsupp.mem_support_iff] at hm ⊢
  intro h; exact hm (by rw [constProj_apply, h]; simp)

variable {v} (hv : ({v} : Finset V) ∈ G.edges)

/-- `monomialSing` is the multiplicity of the edge `{v}`. -/
lemma monomialSing_eq {p : ℕ} (m : MCCochainIdx G p) :
    monomialSing G v m = m.val.edges ⟨{v}, hv⟩ := by
  classical
  simp only [monomialSing, dite_eq_left hv]

/-- Multiply a basis monomial by `t = x_{ {v} }^*` (raise the multiplicity of `{v}` by one). -/
noncomputable def raiseIdx {p : ℕ} (m : MCCochainIdx G p) : MCCochainIdx G p := by
  classical
  exact ⟨⟨m.val.verts, m.val.edges + Finsupp.single ⟨{v}, hv⟩ 1, fun e he ↦ by
    have hne : e ≠ ⟨{v}, hv⟩ := fun h ↦ by
      have : Even (1 : ℕ) := by
        rw [← Finset.card_singleton v]; change Even (⟨{v}, hv⟩ : G.Edge).val.card; rwa [← h]
      exact Nat.not_even_one this
    simp [Finsupp.single_eq_of_ne hne, m.val.even_le_one e he]⟩, by
    dsimp only [MCMonomial.deg]
    rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      Finsupp.sum_single_index (zero_mul _)]
    simp only [Finset.card_singleton, Nat.sub_self, mul_zero, add_zero]
    exact m.property⟩

omit [LinearOrder V] in
@[simp] lemma raiseIdx_verts {p : ℕ} (m : MCCochainIdx G p) :
    (raiseIdx G hv m).val.verts = m.val.verts := rfl

omit [LinearOrder V] in
@[simp] lemma raiseIdx_edges {p : ℕ} (m : MCCochainIdx G p) :
    (raiseIdx G hv m).val.edges = m.val.edges + Finsupp.single ⟨{v}, hv⟩ 1 := rfl

omit [LinearOrder V] in
/-- `raiseIdx` is injective. -/
lemma raiseIdx_injective {p : ℕ} : Function.Injective (raiseIdx (p := p) G hv) := by
  intro a b h
  have h1 := congrArg (fun z : MCCochainIdx G p ↦ z.val.verts) h
  have h2 := congrArg (fun z : MCCochainIdx G p ↦ z.val.edges) h
  simp only [raiseIdx_verts, raiseIdx_edges, add_left_inj] at h1 h2
  exact Subtype.ext (MCMonomial.ext h1 h2)

/-- Raised monomials have positive singleton multiplicity. -/
lemma monomialSing_raiseIdx {p : ℕ} (m : MCCochainIdx G p) :
    monomialSing G v (raiseIdx G hv m) = monomialSing G v m + 1 := by
  rw [monomialSing_eq G hv, monomialSing_eq G hv, raiseIdx_edges, add_apply,
    Finsupp.single_eq_same]

/-- A monomial with positive singleton multiplicity is a raised monomial. -/
lemma exists_raiseIdx_eq {p : ℕ} (m : MCCochainIdx G p) (hm : monomialSing G v m ≠ 0) :
    ∃ m₀, raiseIdx G hv m₀ = m := by
  classical
  rw [monomialSing_eq G hv] at hm
  refine ⟨⟨⟨m.val.verts, m.val.edges - Finsupp.single ⟨{v}, hv⟩ 1, fun e he ↦
    le_trans (Nat.sub_le _ _) (m.val.even_le_one e he)⟩, ?_⟩, ?_⟩
  · have hsplit : m.val.edges = (m.val.edges - Finsupp.single ⟨{v}, hv⟩ 1) +
        Finsupp.single ⟨{v}, hv⟩ 1 := by
      ext e; by_cases h : e = ⟨{v}, hv⟩
      · subst h; simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      · simp [Finsupp.single_eq_of_ne h]
    have hdeg := m.property
    dsimp only [MCMonomial.deg] at hdeg ⊢
    rw [hsplit, Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      Finsupp.sum_single_index (zero_mul _)] at hdeg
    simpa using hdeg
  · refine Subtype.ext (MCMonomial.ext rfl ?_)
    ext e; by_cases h : e = ⟨{v}, hv⟩
    · subst h; simp only [raiseIdx_edges, add_apply, Finsupp.tsub_apply,
        Finsupp.single_eq_same]
      omega
    · simp [Finsupp.single_eq_of_ne h]

omit [LinearOrder V] in
/-- `t · m = raiseIdx m`: multiplication by `x_{ {v} }^*` on basis monomials. -/
lemma mcMulSingletonEdge_single' {p : ℕ} (m : MCCochainIdx G p) (c : k) :
    mcMulSingletonEdge k G v hv p (Finsupp.single m c) = Finsupp.single (raiseIdx G hv m) c := by
  rw [mcMulSingletonEdge_single, Finsupp.smul_single_one]
  congr 1

omit [LinearOrder V] in
/-- Multiplication by `t` is `mapDomain raiseIdx`. -/
lemma mcMulSingletonEdge_eq_mapDomain {p : ℕ} (x : MCCochain k G p) :
    mcMulSingletonEdge k G v hv p x = Finsupp.mapDomain (raiseIdx G hv) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, Finsupp.mapDomain_add]
  | single m c => rw [mcMulSingletonEdge_single', Finsupp.mapDomain_single]

omit [LinearOrder V] in
/-- Coefficients of `t · x` at raised monomials. -/
lemma mcMulSingletonEdge_apply_raiseIdx {p : ℕ} (x : MCCochain k G p) (m : MCCochainIdx G p) :
    mcMulSingletonEdge k G v hv p x (raiseIdx G hv m) = x m := by
  rw [mcMulSingletonEdge_eq_mapDomain,
    Finsupp.mapDomain_apply_of_injective (raiseIdx_injective G hv)]

/-- Coefficients of `t · x` vanish at monomials with singleton multiplicity `0`. -/
lemma mcMulSingletonEdge_apply_of_monomialSing_eq_zero {p : ℕ} (x : MCCochain k G p)
    {m : MCCochainIdx G p} (hm : monomialSing G v m = 0) :
    mcMulSingletonEdge k G v hv p x m = 0 := by
  rw [mcMulSingletonEdge_eq_mapDomain]
  refine Finsupp.mapDomain_of_notMem_range _ _ ?_
  rintro ⟨m₀, rfl⟩
  rw [monomialSing_raiseIdx] at hm
  omega

/-- Division by `t`: `(lowerSingleton x)(m) = x(t · m)`. -/
noncomputable def lowerSingleton (p : ℕ) : MCCochain k G p →ₗ[k] MCCochain k G p :=
  Finsupp.lcomapDomain (raiseIdx G hv) (raiseIdx_injective G hv)

omit [LinearOrder V] in
/-- Coefficient formula for `lowerSingleton`. -/
lemma lowerSingleton_apply {p : ℕ} (x : MCCochain k G p) (m : MCCochainIdx G p) :
    lowerSingleton k G hv p x m = x (raiseIdx G hv m) := rfl

/-- `constProj` kills multiples of `t`. -/
lemma constProj_mcMulSingletonEdge {p : ℕ} (x : MCCochain k G p) :
    constProj k G v p (mcMulSingletonEdge k G v hv p x) = 0 := by
  ext m
  rw [constProj_apply]
  split_ifs with h
  · exact mcMulSingletonEdge_apply_of_monomialSing_eq_zero k G hv x h
  · rfl

/-- Constant-term decomposition `x = constProj x + t · lowerSingleton x`. -/
lemma constProj_add_mulSingleton_lower {p : ℕ} (x : MCCochain k G p) :
    x = constProj k G v p x + mcMulSingletonEdge k G v hv p (lowerSingleton k G hv p x) := by
  ext m
  rw [add_apply, constProj_apply]
  split_ifs with h
  · rw [mcMulSingletonEdge_apply_of_monomialSing_eq_zero k G hv _ h, add_zero]
  · obtain ⟨m₀, rfl⟩ := exists_raiseIdx_eq G hv m h
    rw [mcMulSingletonEdge_apply_raiseIdx, lowerSingleton_apply, zero_add]

end ConstTerm

section Weight

variable (k : Type u) [Field k] {V : Type u} [LinearOrder V] (G : SimpleHypergraph V) (v : V)

/-- Total multiplicity `∑_{e ∋ v} μ(e)` of the edges containing `v`. -/
def incWeight (μ : G.Edge →₀ ℕ) : ℕ :=
  ∑ e : G.Edge, if v ∈ e.val then μ e else 0

/-- Removing one copy of an edge `e ∋ v` lowers `incWeight` by one. -/
lemma incWeight_edgeDec {μ : G.Edge →₀ ℕ} {e : G.Edge} (he : e ∈ μ.support) (hve : v ∈ e.val) :
    incWeight G v (edgeDec μ e) + 1 = incWeight G v μ := by
  unfold incWeight
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ e), ite_eq_left hve, ite_eq_left hve, edgeDec_apply,
    Finsupp.single_eq_same]
  have hrest : ∑ x ∈ Finset.univ.erase e, (if v ∈ x.val then edgeDec μ e x else 0) =
      ∑ x ∈ Finset.univ.erase e, (if v ∈ x.val then μ x else 0) :=
    Finset.sum_congr rfl fun x hx ↦ by
      rw [edgeDec_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hx), Nat.sub_zero]
  rw [hrest]
  have := Finsupp.mem_support_iff.mp he
  omega

/-- If `m'` arises from `m` by removing one edge, its singleton multiplicity does not grow. -/
lemma monomialSing_le_of_edges_eq {p q : ℕ} {m : MCCochainIdx G p} {m' : MCCochainIdx G q}
    {e : G.Edge} (h : m'.val.edges = edgeDec m.val.edges e) :
    monomialSing G v m' ≤ monomialSing G v m := by
  unfold monomialSing
  split_ifs with hv
  · rw [h, edgeDec_apply]; exact Nat.sub_le _ _
  · exact le_rfl

/-- Removing an edge `e ≠ {v}` preserves the singleton multiplicity. -/
lemma monomialSing_eq_of_edges_eq {p q : ℕ} {m : MCCochainIdx G p} {m' : MCCochainIdx G q}
    {e : G.Edge} (h : m'.val.edges = edgeDec m.val.edges e) (hve : v ∉ e.val) :
    monomialSing G v m' = monomialSing G v m := by
  unfold monomialSing
  split_ifs with hv
  · rw [h, edgeDec_apply, Finsupp.single_eq_of_ne, Nat.sub_zero]
    rintro rfl; exact hve (Finset.mem_singleton_self v)
  · rfl

/-- Support of the connecting map `δ = θ_v ∘ d`: each monomial of `δ x` arises from a monomial
`m₀` of `x` by removing one edge containing `v`. -/
lemma connectingMap_support {n : ℕ} (x : (hyperDeletedData k G v).deletedSub n)
    {m : MCCochainIdx G n} (hm : ((hyperDeletedData k G v).connectingMap n x).val m ≠ 0) :
    ∃ m₀ ∈ x.val.support, ∃ e ∈ m₀.val.edges.support, v ∈ e.val ∧
      m.val.edges = edgeDec m₀.val.edges e := by
  change mcContractVert k G v n (mcDiff k G n x.val) m ≠ 0 at hm
  rw [mcContractVert_apply] at hm
  split_ifs at hm with hvm
  · exact absurd rfl hm
  · have h1 : mcDiff k G n x.val (insertVertIdx G v m hvm) ≠ 0 := fun h ↦ hm (by rw [h, mul_zero])
    rw [mcDiff_apply, Finsupp.sum] at h1
    obtain ⟨m₀, hm₀, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    obtain ⟨e, he, -, hverts, hedges⟩ :=
      mcDiffBasis_apply_ne_zero k G (right_ne_zero_of_mul hne)
    refine ⟨m₀, hm₀, e, he, ?_, hedges⟩
    have hv₀ : v ∉ m₀.val.verts := (mem_hyperDeletedSub_iff k G v).mp x.property m₀ hm₀
    have hmem : v ∈ m₀.val.verts ∪ e.val := by
      rw [← hverts]; exact Finset.mem_insert_self v _
    exact (Finset.mem_union.mp hmem).resolve_left hv₀

/-- `δ^K x = 0` whenever every monomial of `x` has `incWeight < K`. -/
lemma connectingMap_pow_eq_zero {n : ℕ} :
    ∀ (K : ℕ) (x : (hyperDeletedData k G v).deletedSub n),
      (∀ m ∈ x.val.support, incWeight G v m.val.edges < K) →
        ((hyperDeletedData k G v).connectingMap n ^ K) x = 0
  | 0, x, hx => by
    rw [pow_zero, one_apply_eq_self]
    refine Subtype.ext (Finsupp.ext fun m ↦ ?_)
    by_contra h
    exact absurd (hx m (Finsupp.mem_support_iff.mpr h)) (Nat.not_lt_zero _)
  | K + 1, x, hx => by
    rw [pow_succ, mul_apply_eq_comp]
    refine connectingMap_pow_eq_zero K _ fun m hm ↦ ?_
    obtain ⟨m₀, hm₀, e, he, hve, hedges⟩ :=
      connectingMap_support k G v x (Finsupp.mem_support_iff.mp hm)
    have h1 := incWeight_edgeDec G v he hve
    rw [← hedges] at h1
    have h2 := hx m₀ hm₀
    omega

/-- `δ` is locally nilpotent on the deleted subcomplex. -/
lemma connectingMap_locallyNilpotent {n : ℕ} (x : (hyperDeletedData k G v).deletedSub n) :
    ∃ N, ((hyperDeletedData k G v).connectingMap n ^ N) x = 0 :=
  ⟨x.val.support.sup (fun m ↦ incWeight G v m.val.edges) + 1,
    connectingMap_pow_eq_zero k G v _ x fun _ hm ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := fun m ↦ incWeight G v m.val.edges) hm)⟩

/-- A degree-`n` monomial without the singleton edge `{v}` has `incWeight ≤ n`. -/
lemma incWeight_le_of_monomialSing_eq_zero {n : ℕ} (m : MCCochainIdx G n)
    (hm : monomialSing G v m = 0) : incWeight G v m.val.edges ≤ n := by
  have hdeg := m.property
  dsimp only [MCMonomial.deg] at hdeg
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)] at hdeg
  have hle : incWeight G v m.val.edges ≤ ∑ e : G.Edge, m.val.edges e * (e.val.card - 1) :=
    Finset.sum_le_sum fun e _ ↦ by
      split_ifs with hve
      · by_cases h0 : m.val.edges e = 0
        · simp [h0]
        · refine Nat.le_mul_of_pos_right _ ?_
          by_contra hlt
          have hpos := (G.nonempty_of_mem e.val e.property).card_pos
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by omega : e.val.card = 1)
          have hav : a = v := by rw [ha] at hve; exact (Finset.mem_singleton.mp hve).symm
          subst hav
          have hs : monomialSing G a m = m.val.edges e := by
            unfold monomialSing
            rw [dite_eq_left (ha ▸ e.property)]
            exact congrArg m.val.edges (Subtype.ext ha.symm)
          exact h0 (hs ▸ hm)
      · exact Nat.zero_le _
  omega

/-- `δ` is uniformly nilpotent on the constant part of `D^n`: `δ^(n+1) (constProj x) = 0`. -/
lemma connectingMap_pow_constProj {n : ℕ} (x : (hyperDeletedData k G v).deletedSub n)
    (hx : constProj k G v n x.val = x.val) :
    ((hyperDeletedData k G v).connectingMap n ^ (n + 1)) x = 0 :=
  connectingMap_pow_eq_zero k G v _ x fun m hm ↦ Nat.lt_succ_of_le <|
    incWeight_le_of_monomialSing_eq_zero G v m
      (monomialSing_eq_zero_of_mem_support_constProj k G v (hx.symm ▸ hm))

/-- `δ` preserves the constant part: monomials of `δ x` have singleton multiplicity `0` if those
of `x` do. -/
lemma constProj_connectingMap {n : ℕ} (x : (hyperDeletedData k G v).deletedSub n)
    (hx : constProj k G v n x.val = x.val) :
    constProj k G v n ((hyperDeletedData k G v).connectingMap n x).val =
      ((hyperDeletedData k G v).connectingMap n x).val := by
  ext m
  rw [constProj_apply]
  split_ifs with hs
  · rfl
  · by_contra hne
    obtain ⟨m₀, hm₀, e, -, -, hedges⟩ := connectingMap_support k G v x (Ne.symm hne)
    have h1 := monomialSing_le_of_edges_eq G v hedges
    have h2 := monomialSing_eq_zero_of_mem_support_constProj k G v (hx.symm ▸ hm₀)
    omega

/-- On monomials avoiding `v`, `d ∘ constProj` agrees with `constProj ∘ d`. -/
lemma mcDiff_constProj_apply {n : ℕ} (x : MCCochain k G n) {m : MCCochainIdx G (n + 1)}
    (hvm : v ∉ m.val.verts) :
    mcDiff k G n (constProj k G v n x) m =
      if monomialSing G v m = 0 then mcDiff k G n x m else 0 := by
  rw [mcDiff_apply, mcDiff_apply, Finsupp.sum, Finsupp.sum,
    Finset.sum_subset (support_constProj_subset k G v x) fun m₀ _ hm₀ ↦ by
      rw [Finsupp.notMem_support_iff.mp hm₀, zero_mul]]
  have hterm : ∀ m₀ ∈ x.support, constProj k G v n x m₀ * mcDiffBasis k G m₀ m =
      if monomialSing G v m = 0 then x m₀ * mcDiffBasis k G m₀ m else 0 := fun m₀ _ ↦ by
    rw [constProj_apply]
    by_cases hd : mcDiffBasis k G m₀ m = 0
    · simp [hd]
    · obtain ⟨e, -, -, hverts, hedges⟩ := mcDiffBasis_apply_ne_zero k G hd
      have hve : v ∉ e.val := fun h ↦ hvm (by rw [hverts]; exact Finset.mem_union_right _ h)
      rw [monomialSing_eq_of_edges_eq G v hedges hve]
      split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  split_ifs <;> simp

/-- `constProj` commutes with the deleted differential `D = proj ∘ d`. -/
lemma constProj_deletedDiff {n : ℕ} (x : (hyperDeletedData k G v).deletedSub n) :
    constProj k G v (n + 1) ((hyperDeletedData k G v).deletedDiff n x).val =
      (hyperDeletedData k G v).proj (n + 1) (mcDiff k G n (constProj k G v n x.val)) := by
  ext m
  change constProj k G v (n + 1) ((hyperDeletedData k G v).proj (n + 1) (mcDiff k G n x.val)) m =
    _
  rw [constProj_apply, hyperProj_apply, hyperProj_apply]
  by_cases hvm : v ∈ m.val.verts
  · simp [hvm]
  · rw [ite_eq_right hvm, ite_eq_right hvm, mcDiff_constProj_apply k G v x hvm]

end Weight

end Hypergraph
