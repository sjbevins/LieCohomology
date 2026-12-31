/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.Hypergraph.MaurerCartan

/-!
# Low-degree hypergraph cohomology and classical families (Aldi–Bevins 2024, §4)

Formalizes the low-degree Betti number formulas and explicit families of Aldi–Bevins (2024)
(`arXiv:2212.13608`):

1. **Proposition 20** (`hyperBetti_zero_of_no_singleton`, `hyperBetti_zero`): `b_0(G) = 1` when
   `G` has no `1`-edges (over every field `k`) or when `k` has characteristic zero.
2. **Proposition 25** (`hyperBetti_of_lt_minEdgeCard`): for `2 ≤ N`, if every edge has size `≥ N`,
   then `b_i(G) = C(|V|, i)` for all `i < N` over every field `k`.
3. **Corrected Proposition 28 / Erratum #3** (`hyperBetti_minEdgeCard`,
   `hyperBetti_minEdgeCard_of_isUniform`): for `2 ≤ N`, if every edge has size `≥ N`, over every
   field `k`,
   `b_N(G) + ∑_S min(ν_N(S) + 1_{S ∈ E_{N+1}}, 1) = C(|V|, N) + (|V| - 1)|E_N| + |E_{N+1}|`.
   (Fixes the printed eq. (38), which has the wrong signs and omits `E_{N+1}`.)
4. **Example 29** (`hyperBetti_completeUniform`): `b_r(K_n^{(r)}) = r * C(n + 1, r + 1)` for
   `2 ≤ r` over every field `k`.

## Method

The basic tool is `apply_eq_zero_of_minEdge`: if every edge has size `≥ N`, a cocycle vanishes on
every monomial `(∅, μ)` having an `N`-edge `e` with `(μ e : k) ≠ 0`, because the term
`(e, μ - e)` of `d (∅, μ)` occurs in the differential of no other monomial. Cocycles are thus
supported on explicit families of monomials, on which `d` is computed by
`mcDiffBasis_eq_of_edges_eq_single`; the dimensions then follow from rank–nullity.
-/

@[expose] public section

universe u

namespace Hypergraph

section Monomials

variable {V : Type u} (G : SimpleHypergraph V)

/-- The pure-vertex monomial `(s, 0)`, of degree `p = |s|`. -/
noncomputable def vertIdx (s : Finset V) {p : ℕ} (h : s.card = p) : MCCochainIdx G p :=
  ⟨⟨s, 0, fun _ _ ↦ by simp⟩, by simp [MCMonomial.deg, h]⟩

/-- The monomial `(s, x_e^*)` with one copy of the edge `e`, of degree `p = |s| + |e| - 1`. -/
noncomputable def edgeIdx (s : Finset V) (e : G.Edge) {p : ℕ}
    (h : s.card + (e.val.card - 1) = p) : MCCochainIdx G p :=
  ⟨⟨s, Finsupp.single e 1, fun e' _ ↦ by
    classical
    rw [Finsupp.single_apply]
    split_ifs <;> simp⟩, by
    rw [← h, MCMonomial.deg, Finsupp.sum_single_index (zero_mul _), one_mul]⟩

/-- The pure-vertex monomials `(S, 0)` indexed by a family `s` of `p`-subsets. -/
noncomputable def vertIdxOn (p : ℕ) (s : Finset (Finset V)) (hs : ∀ S ∈ s, S.card = p) :
    s → MCCochainIdx G p :=
  fun S ↦ vertIdx G S.val (hs S.val S.property)

/-- `vertIdxOn` is injective. -/
lemma vertIdxOn_injective (p : ℕ) (s : Finset (Finset V)) (hs : ∀ S ∈ s, S.card = p) :
    Function.Injective (vertIdxOn G p s hs) := fun _ _ h ↦
  Subtype.ext (congrArg (fun t : MCCochainIdx G p ↦ t.val.verts) h)

/-- Number of `N`-edges of `G` contained in `S`. -/
noncomputable def nuCount (N : ℕ) (S : Finset V) : ℕ := by
  classical
  exact ((G.edgesOfCard N).filter (· ⊆ S)).card

/-- The edge of `G` underlying a member of `G.edgesOfCard N`. -/
def edgeOfMem {N : ℕ} (e : G.edgesOfCard N) : G.Edge :=
  ⟨e.val, (Finset.mem_filter.mp e.property).1⟩

/-- The edge underlying a member of `G.edgesOfCard N` has `N` vertices. -/
lemma card_edgeOfMem {N : ℕ} (e : G.edgesOfCard N) : (edgeOfMem G e).val.card = N :=
  (Finset.mem_filter.mp e.property).2

variable {G}

/-- Two multiplicity vectors containing `e` that agree after removing one copy of `e` agree. -/
lemma eq_of_edgeDec_eq {μ ν : G.Edge →₀ ℕ} {e : G.Edge} (hμ : e ∈ μ.support)
    (hν : e ∈ ν.support) (h : edgeDec μ e = edgeDec ν e) : μ = ν := by
  rw [Finsupp.mem_support_iff] at hμ hν
  ext e'
  have h' := DFunLike.congr_fun h e'
  simp only [edgeDec_apply] at h'
  by_cases he : e' = e
  · subst he
    simp only [Finsupp.single_eq_same] at h'
    omega
  · simpa [Finsupp.single_eq_of_ne he] using h'

/-- Degree bound: `|S| + ∑_{e ∈ s} μ(e) (|e| - 1) ≤ p` for a monomial `(S, μ)` of degree `p` and
every `s ⊆ supp μ`. -/
lemma card_verts_add_sum_le {p : ℕ} (m : MCCochainIdx G p) {s : Finset G.Edge}
    (hs : s ⊆ m.val.edges.support) :
    m.val.verts.card + ∑ e ∈ s, m.val.edges e * (e.val.card - 1) ≤ p := by
  have hdeg := m.property
  simp only [MCMonomial.deg, Finsupp.sum] at hdeg
  have := Finset.sum_le_sum_of_subset_of_nonneg hs
    (f := fun e ↦ m.val.edges e * (e.val.card - 1)) fun _ _ _ ↦ Nat.zero_le _
  omega

/-- Degree bound for one edge of the support. -/
lemma card_verts_add_le {p : ℕ} (m : MCCochainIdx G p) {e : G.Edge}
    (he : e ∈ m.val.edges.support) :
    m.val.verts.card + m.val.edges e * (e.val.card - 1) ≤ p := by
  simpa using card_verts_add_sum_le m (Finset.singleton_subset_iff.mpr he)

/-- Degree bound for two distinct edges of the support. -/
lemma card_verts_add_add_le {p : ℕ} (m : MCCochainIdx G p) {e e' : G.Edge}
    (he : e ∈ m.val.edges.support) (he' : e' ∈ m.val.edges.support) (hne : e ≠ e') :
    m.val.verts.card + m.val.edges e * (e.val.card - 1) +
      m.val.edges e' * (e'.val.card - 1) ≤ p := by
  classical
  have := card_verts_add_sum_le m (s := {e, e'})
    (Finset.insert_subset_iff.mpr ⟨he, Finset.singleton_subset_iff.mpr he'⟩)
  rw [Finset.sum_pair hne] at this
  omega

/-- Monomials of degree `p < N`, when every edge has size `≥ N ≥ 2`: either pure-vertex, or
`p = N - 1` and the monomial is `(∅, x_e^*)` for an `N`-edge `e`. -/
lemma edges_eq_zero_or_of_lt {N p : ℕ} (hN : 2 ≤ N) (hmin : ∀ e ∈ G.edges, N ≤ e.card)
    (m : MCCochainIdx G p) (hp : p < N) :
    m.val.edges = 0 ∨ (p + 1 = N ∧ m.val.verts = ∅ ∧
      ∃ e : G.Edge, e.val.card = N ∧ m.val.edges = Finsupp.single e 1) := by
  by_cases h0 : m.val.edges = 0
  · exact Or.inl h0
  right
  obtain ⟨e, he⟩ := Finsupp.support_nonempty_iff.mpr h0
  have hb := card_verts_add_le m he
  have hme : 1 ≤ m.val.edges e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he)
  have hle := hmin e.val e.property
  have h1 : e.val.card - 1 ≤ m.val.edges e * (e.val.card - 1) := Nat.le_mul_of_pos_left _ hme
  have hme1 : m.val.edges e = 1 := by
    by_contra hne
    have : 2 * (e.val.card - 1) ≤ m.val.edges e * (e.val.card - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hsupp : m.val.edges.support = {e} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨he, fun e' he' ↦ ?_⟩
    by_contra hne
    have hb2 := card_verts_add_add_le m he he' (Ne.symm hne)
    have hme' : 1 ≤ m.val.edges e' := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he')
    have h1' : e'.val.card - 1 ≤ m.val.edges e' * (e'.val.card - 1) :=
      Nat.le_mul_of_pos_left _ hme'
    have := hmin e'.val e'.property
    omega
  refine ⟨by omega, Finset.card_eq_zero.mp (by omega), e, by omega, ?_⟩
  rw [(Finsupp.support_eq_singleton.mp hsupp).2, hme1]

/-- Monomials of degree `N`, when every edge has size `≥ N ≥ 2`: `(s, 0)`; `({u}, x_e^*)` with
`|e| = N`; `(∅, x_e^*)` with `|e| = N + 1`; or `(∅, μ)` with an `N`-edge `e`, `μ e = 1`. -/
lemma edges_cases_of_deg_eq {N : ℕ} (hN : 2 ≤ N) (hmin : ∀ e ∈ G.edges, N ≤ e.card)
    (m : MCCochainIdx G N) :
    m.val.edges = 0 ∨
      (∃ e : G.Edge, m.val.edges = Finsupp.single e 1 ∧
        ((m.val.verts.card = 1 ∧ e.val.card = N) ∨ (m.val.verts = ∅ ∧ e.val.card = N + 1))) ∨
      (m.val.verts = ∅ ∧ ∃ e ∈ m.val.edges.support, e.val.card = N ∧ m.val.edges e = 1) := by
  by_cases h0 : m.val.edges = 0
  · exact Or.inl h0
  right
  obtain ⟨e, he⟩ := Finsupp.support_nonempty_iff.mpr h0
  have hb := card_verts_add_le m he
  have hme : 1 ≤ m.val.edges e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he)
  have hle := hmin e.val e.property
  have h1 : e.val.card - 1 ≤ m.val.edges e * (e.val.card - 1) := Nat.le_mul_of_pos_left _ hme
  have hme1 : m.val.edges e = 1 := by
    by_contra hne
    have : 2 * (e.val.card - 1) ≤ m.val.edges e * (e.val.card - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hc2 : e.val.card = 2 := by omega
    have := m.val.even_le_one e (by rw [hc2]; exact even_two)
    omega
  by_cases hsupp : m.val.edges.support = {e}
  · left
    have hdeg := m.property
    simp only [MCMonomial.deg, Finsupp.sum] at hdeg
    rw [hsupp, Finset.sum_singleton, hme1] at hdeg
    refine ⟨e, ?_, ?_⟩
    · rw [(Finsupp.support_eq_singleton.mp hsupp).2, hme1]
    · rcases Nat.lt_or_ge m.val.verts.card 1 with h | h
      · exact Or.inr ⟨Finset.card_eq_zero.mp (by omega), by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩
  · right
    obtain ⟨e', he', hne⟩ : ∃ e' ∈ m.val.edges.support, e' ≠ e := by
      by_contra hcon
      push Not at hcon
      exact hsupp (Finset.eq_singleton_iff_unique_mem.mpr ⟨he, hcon⟩)
    have hb2 := card_verts_add_add_le m he he' hne.symm
    have hme' : 1 ≤ m.val.edges e' := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he')
    have h1' : e'.val.card - 1 ≤ m.val.edges e' * (e'.val.card - 1) :=
      Nat.le_mul_of_pos_left _ hme'
    have := hmin e'.val e'.property
    exact ⟨Finset.card_eq_zero.mp (by omega), e, he, by omega, hme1⟩

end Monomials

section Differential

variable (k : Type u) [Field k] {V : Type u} [LinearOrder V] {G : SimpleHypergraph V}

/-- The monomial `(S ∪ e, μ - e)`: the term of `d (S, μ)` contributed by the edge `e`. -/
noncomputable abbrev diffTarget {p : ℕ} (m : MCCochainIdx G p) (e : G.Edge)
    (he : e ∈ m.val.edges.support) (hd : Disjoint m.val.verts e.val) :
    MCCochainIdx G (p + 1) :=
  ⟨⟨m.val.verts ∪ e.val, edgeDec m.val.edges e, fun e' he' ↦
    le_trans (Nat.sub_le _ _) (m.val.even_le_one e' he')⟩,
    (deg_diff_step m.val e he hd).trans (congrArg (· + 1) m.property)⟩

/-- Evaluation of `d x` at a monomial `t`. -/
lemma mcDiff_apply {p : ℕ} (x : MCCochain k G p) (t : MCCochainIdx G (p + 1)) :
    mcDiff k G p x t = x.sum fun m c ↦ c * mcDiffBasis k G m t := by
  rw [mcDiff, Finsupp.lsum_apply, Finsupp.sum_apply]
  rfl

/-- The coefficient of `diffTarget m e` in `d m` is `μ(e)` times a sign. -/
lemma mcDiffBasis_apply_diffTarget {p : ℕ} (m : MCCochainIdx G p) (e : G.Edge)
    (he : e ∈ m.val.edges.support) (hd : Disjoint m.val.verts e.val) :
    mcDiffBasis k G m (diffTarget m e he hd) =
      (m.val.edges e : k) * (-1) ^ diffSignExp m.val e := by
  classical
  unfold mcDiffBasis
  rw [sum_apply, Finset.sum_eq_single ⟨e, he⟩]
  · dsimp only
    rw [dite_eq_left hd, smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · rintro ⟨e', he'⟩ _ hne
    have hne' : e' ≠ e := fun h ↦ hne (Subtype.ext h)
    have hme : 1 ≤ m.val.edges e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he)
    dsimp only
    split_ifs with hd'
    · rw [smul_apply, Finsupp.single_apply, ite_eq_right, smul_zero]
      intro heq
      have := congrArg (fun t : MCCochainIdx G (p + 1) ↦ t.val.edges e) heq
      simp only [edgeDec_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hne'.symm] at this
      omega
    · rfl
  · intro h
    exact absurd (Finset.mem_attach _ _) h

/-- Every monomial with a nonzero coefficient in `d m` is a `diffTarget` of `m`. -/
lemma exists_diffTarget_eq {p : ℕ} (m : MCCochainIdx G p) (t : MCCochainIdx G (p + 1))
    (h : mcDiffBasis k G m t ≠ 0) :
    ∃ (e : G.Edge) (he : e ∈ m.val.edges.support) (hd : Disjoint m.val.verts e.val),
      diffTarget m e he hd = t := by
  classical
  by_contra hcon
  push Not at hcon
  apply h
  unfold mcDiffBasis
  rw [sum_apply]
  refine Finset.sum_eq_zero fun ⟨e, he⟩ _ ↦ ?_
  dsimp only
  split_ifs with hd
  · rw [smul_apply, Finsupp.single_apply, ite_eq_right (fun h' ↦ hcon e he hd h'.symm),
      smul_zero]
  · rfl

/-- A cocycle vanishes on `m` if some monomial `t` has a nonzero coefficient in `d m` and a zero
coefficient in `d m'` for every other `m'`. -/
lemma apply_eq_zero_of_mcDiff_eq_zero {p : ℕ} {x : MCCochain k G p} (hx : mcDiff k G p x = 0)
    (m : MCCochainIdx G p) (t : MCCochainIdx G (p + 1)) (hm : mcDiffBasis k G m t ≠ 0)
    (hother : ∀ m', m' ≠ m → mcDiffBasis k G m' t = 0) : x m = 0 := by
  have h := mcDiff_apply k x t
  rw [hx, zero_apply] at h
  by_contra hxm
  rw [Finsupp.sum, Finset.sum_eq_single m (fun m' _ hne ↦ by rw [hother m' hne, mul_zero])
    (fun h' ↦ absurd (Finsupp.mem_support_iff.mpr hxm) h')] at h
  exact hxm ((mul_eq_zero.mp h.symm).resolve_right hm)

/-- **Key vanishing lemma.** If every edge has size `≥ N`, a cocycle vanishes on every monomial
`(∅, μ)` having an `N`-edge `e` with `(μ e : k) ≠ 0`: the term `(e, μ - e)` of its differential
occurs in the differential of no other monomial. -/
theorem apply_eq_zero_of_minEdge {N p : ℕ} (hmin : ∀ e ∈ G.edges, N ≤ e.card)
    {x : MCCochain k G p} (hx : mcDiff k G p x = 0) (m : MCCochainIdx G p)
    (hv : m.val.verts = ∅) (e : G.Edge) (he : e ∈ m.val.edges.support) (hcard : e.val.card = N)
    (hc : (m.val.edges e : k) ≠ 0) : x m = 0 := by
  have hd : Disjoint m.val.verts e.val := by
    rw [hv]
    exact Finset.disjoint_empty_left _
  refine apply_eq_zero_of_mcDiff_eq_zero k hx m (diffTarget m e he hd) ?_ fun m' hne ↦ ?_
  · rw [mcDiffBasis_apply_diffTarget]
    exact mul_ne_zero hc (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  by_contra h0
  obtain ⟨e', he', hd', ht⟩ := exists_diffTarget_eq k m' _ h0
  have hverts : m'.val.verts ∪ e'.val = e.val := by
    have := congrArg (fun t : MCCochainIdx G (p + 1) ↦ t.val.verts) ht
    simpa [hv] using this
  have hedges : edgeDec m'.val.edges e' = edgeDec m.val.edges e :=
    congrArg (fun t : MCCochainIdx G (p + 1) ↦ t.val.edges) ht
  have hsub : e'.val ⊆ e.val := hverts ▸ Finset.subset_union_right
  have hee : e' = e := Subtype.ext (Finset.eq_of_subset_of_card_le hsub
    (by rw [hcard]; exact hmin _ e'.property))
  subst hee
  have hv' : m'.val.verts = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun v hvm ↦ ?_
    exact Finset.disjoint_left.mp hd' hvm (hverts ▸ Finset.mem_union_left _ hvm)
  exact hne (Subtype.ext (MCMonomial.ext (hv'.trans hv.symm) (eq_of_edgeDec_eq he' he hedges)))

/-- `d m = 0` for a pure-vertex monomial `m`. -/
lemma mcDiffBasis_eq_zero_of_edges_eq_zero {p : ℕ} (m : MCCochainIdx G p)
    (h : m.val.edges = 0) : mcDiffBasis k G m = 0 := by
  unfold mcDiffBasis
  exact Finset.sum_eq_zero fun ⟨e, he⟩ _ ↦ absurd he (by simp [h])

/-- `d (S, x_e^*) = ± (S ∪ e, 0)` when `S` and `e` are disjoint. -/
lemma mcDiffBasis_eq_of_edges_eq_single {p : ℕ} (m : MCCochainIdx G p) (e : G.Edge)
    (hm : m.val.edges = Finsupp.single e 1) (hd : Disjoint m.val.verts e.val) {S : Finset V}
    (hS : m.val.verts ∪ e.val = S) (h : S.card = p + 1) :
    mcDiffBasis k G m = (-1 : k) ^ diffSignExp m.val e • Finsupp.single (vertIdx G S h) 1 := by
  have he : e ∈ m.val.edges.support := by simp [hm]
  have htgt : diffTarget m e he hd = vertIdx G S h :=
    Subtype.ext (MCMonomial.ext hS (by simp [vertIdx, hm, edgeDec]))
  ext t
  by_cases ht : vertIdx G S h = t
  · subst ht
    rw [← htgt, mcDiffBasis_apply_diffTarget, smul_apply, Finsupp.single_eq_same, hm,
      Finsupp.single_eq_same, Nat.cast_one, one_mul, smul_eq_mul, mul_one]
  · rw [smul_apply, Finsupp.single_eq_of_ne (Ne.symm ht), smul_zero]
    by_contra h0
    obtain ⟨e', he', hd', ht'⟩ := exists_diffTarget_eq k m t h0
    have hee : e' = e := by simpa [hm] using he'
    subst hee
    exact ht (htgt.symm.trans ht')

/-- `d (S, x_e^*) = 0` when `S` and `e` meet. -/
lemma mcDiffBasis_eq_zero_of_not_disjoint {p : ℕ} (m : MCCochainIdx G p) (e : G.Edge)
    (hm : m.val.edges = Finsupp.single e 1) (hd : ¬Disjoint m.val.verts e.val) :
    mcDiffBasis k G m = 0 := by
  ext t
  by_contra h0
  obtain ⟨e', he', hd', -⟩ := exists_diffTarget_eq k m t h0
  have hee : e' = e := by simpa [hm] using he'
  exact hd (hee ▸ hd')

/-- `d` maps `supported s` into `supported s'` when `d m ∈ supported s'` for all `m ∈ s`. -/
lemma map_mcDiff_supported_le {p : ℕ} (s : Set (MCCochainIdx G p))
    (s' : Set (MCCochainIdx G (p + 1)))
    (h : ∀ m ∈ s, mcDiffBasis k G m ∈ Finsupp.supported k k s') :
    (Finsupp.supported k k s).map (mcDiff k G p) ≤ Finsupp.supported k k s' := by
  rw [Finsupp.supported_eq_span_single k s, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
  simpa only [SetLike.mem_coe, mcDiff_single, one_smul] using h m hm

/-- `supported s ⊆ Z^p` when `d m = 0` for all `m ∈ s`. -/
lemma supported_le_mcCocycles {p : ℕ} (s : Set (MCCochainIdx G p))
    (h : ∀ m ∈ s, mcDiffBasis k G m = 0) : Finsupp.supported k k s ≤ mcCocycles k G p := by
  rw [Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨m, hm, rfl⟩
  refine LinearMap.mem_ker.mpr ?_
  rw [mcDiff_single, h m hm, smul_zero]

/-- If `d m = ± single t 1` and `d (single m 1) ∈ S`, then `single t 1 ∈ S`. -/
lemma single_mem_of_mcDiffBasis_eq {p : ℕ} {S : Submodule k (MCCochain k G (p + 1))}
    (m : MCCochainIdx G p) (t : MCCochainIdx G (p + 1)) (n : ℕ)
    (h : mcDiffBasis k G m = (-1 : k) ^ n • Finsupp.single t 1)
    (hm : mcDiff k G p (Finsupp.single m 1) ∈ S) : Finsupp.single t 1 ∈ S := by
  rw [mcDiff_single, one_smul, h] at hm
  exact (Submodule.smul_mem_iff S (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))).mp hm

/-- The dimension of `supported (range f)` for an injective `f` with finite domain. -/
lemma finrank_supported_range {ι α : Type*} [Finite ι] (f : ι → α)
    (hf : Function.Injective f) :
    Module.finrank k (Finsupp.supported k k (Set.range f)) = Nat.card ι := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [(Finsupp.supportedEquivFinsupp (Set.range f)).finrank_eq, Module.finrank_finsupp_self,
    ← Nat.card_eq_fintype_card, Nat.card_range_of_injective hf]

variable (G)

/-- `b_p(G) + dim B^p = dim Z^p` when `G` has no `1`-edges. -/
theorem hyperBetti_add_finrank_mcCoboundaries [Finite V] (hno1 : ∀ e ∈ G.edges, 2 ≤ e.card)
    (p : ℕ) :
    hyperBetti k G p + Module.finrank k (mcCoboundaries k G p) =
      Module.finrank k (mcCocycles k G p) := by
  have := moduleFinite_mcCochain_of_no_singleton k G hno1 p
  unfold hyperBetti HyperCohomology
  rw [← (Submodule.comapSubtypeEquivOfLe (mcCoboundaries_le_mcCocycles k G p)).finrank_eq]
  exact Submodule.finrank_quotient_add_finrank _

/-- **Aldi–Bevins (2024), Proposition 20** (over a field of characteristic zero):
`b_0(G) = 1`. -/
theorem hyperBetti_zero [CharZero k] : hyperBetti k G 0 = 1 := by
  let one : MCCochainIdx G 0 := ⟨MCMonomial.one, MCMonomial.deg_one⟩
  have hmin : ∀ e ∈ G.edges, 1 ≤ e.card := fun e he ↦ (G.nonempty_of_mem e he).card_pos
  have hvan : ∀ x ∈ mcCocycles k G 0, ∀ m, m ≠ one → x m = 0 := fun x hx m hm ↦ by
    have hv : m.val.verts = ∅ := Finset.card_eq_zero.mp (by
      have := m.property
      unfold MCMonomial.deg at this
      omega)
    have h0 : m.val.edges ≠ 0 := fun h0 ↦ hm (Subtype.ext (MCMonomial.ext hv h0))
    obtain ⟨e, he⟩ := Finsupp.support_nonempty_iff.mpr h0
    have hb := card_verts_add_le m he
    have hme : 1 ≤ m.val.edges e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he)
    have h1 : e.val.card - 1 ≤ m.val.edges e * (e.val.card - 1) :=
      Nat.le_mul_of_pos_left _ hme
    have := hmin e.val e.property
    exact apply_eq_zero_of_minEdge k hmin (LinearMap.mem_ker.mp hx) m hv e he (by omega)
      (Nat.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp he))
  have hZ : mcCocycles k G 0 = k ∙ Finsupp.single one 1 := by
    refine le_antisymm (fun x hx ↦ ?_) ?_
    · refine Submodule.mem_span_singleton.mpr ⟨x one, Finsupp.ext fun m ↦ ?_⟩
      by_cases hm : m = one
      · subst hm
        simp
      · rw [smul_apply, Finsupp.single_eq_of_ne hm, smul_zero, hvan x hx m hm]
    · refine (Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr ?_)
      rw [mcDiff_single, mcDiffBasis_eq_zero_of_edges_eq_zero k one rfl, smul_zero]
  have hbot : (mcCoboundaries k G 0).comap (mcCocycles k G 0).subtype = ⊥ := by
    change Submodule.comap _ ⊥ = ⊥
    rw [Submodule.comap_bot, Submodule.ker_subtype]
  unfold hyperBetti HyperCohomology
  rw [(Submodule.quotEquivOfEqBot _ hbot).finrank_eq, hZ,
    finrank_span_singleton (Finsupp.single_ne_zero.mpr one_ne_zero)]

/-- Corollary of Proposition 20 in the form of Proposition 25 for `N = 1`, `i = 0` (over
`[CharZero k]`). -/
theorem hyperBetti_zero_of_minEdgeCard_one [Fintype V] [CharZero k] :
    hyperBetti k G 0 = (Fintype.card V).choose 0 := by
  rw [Nat.choose_zero_right]
  exact hyperBetti_zero k G

end Differential

section Prop25

variable (k : Type u) [Field k] {V : Type u} [Fintype V] [LinearOrder V] (G : SimpleHypergraph V)

omit [LinearOrder V] in
/-- Members of `powersetCard p univ` have cardinality `p`. -/
lemma card_of_mem_powersetCard (p : ℕ) :
    ∀ S ∈ (Finset.univ : Finset V).powersetCard p, S.card = p :=
  fun _ hS ↦ (Finset.mem_powersetCard.mp hS).2

/-- **Aldi–Bevins (2024), Proposition 25** (over every field `k`): if `2 ≤ N` and every edge of `G`
has cardinality `≥ N`, then `b_i(G) = C(|V|, i)` for all `i < N`. -/
theorem hyperBetti_of_lt_minEdgeCard {N i : ℕ} (hN : 2 ≤ N)
    (hmin : ∀ e ∈ G.edges, N ≤ e.card) (hi : i < N) :
    hyperBetti k G i = (Fintype.card V).choose i := by
  have hno1 : ∀ e ∈ G.edges, 2 ≤ e.card := fun e he ↦ hN.trans (hmin e he)
  have hB : mcCoboundaries k G i = ⊥ := by
    cases i with
    | zero => rfl
    | succ r =>
      change LinearMap.range (mcDiff k G r) = ⊥
      refine LinearMap.range_eq_bot.mpr (Finsupp.lhom_ext fun m c ↦ ?_)
      rcases edges_eq_zero_or_of_lt hN hmin m (by omega) with h0 | ⟨h, -⟩
      · rw [mcDiff_single, mcDiffBasis_eq_zero_of_edges_eq_zero k m h0, smul_zero,
          LinearMap.zero_apply]
      · omega
  have hZ : mcCocycles k G i =
      Finsupp.supported k k (Set.range (vertIdxOn G i _ (card_of_mem_powersetCard i))) := by
    refine le_antisymm (fun x hx ↦ (Finsupp.mem_supported k x).mpr fun m hm ↦ ?_) ?_
    · rcases edges_eq_zero_or_of_lt hN hmin m hi with h0 | ⟨-, hv, e, hc, hs⟩
      · refine ⟨⟨m.val.verts, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩⟩,
          Subtype.ext (MCMonomial.ext rfl h0.symm)⟩
        simpa [MCMonomial.deg, h0] using m.property
      · exact absurd (apply_eq_zero_of_minEdge k hmin (LinearMap.mem_ker.mp hx) m hv e
          (by simp [hs]) hc (by simp [hs])) (Finsupp.mem_support_iff.mp hm)
    · refine supported_le_mcCocycles k _ ?_
      rintro _ ⟨S, rfl⟩
      exact mcDiffBasis_eq_zero_of_edges_eq_zero k _ rfl
  have h := hyperBetti_add_finrank_mcCoboundaries k G hno1 i
  rw [hB, finrank_bot, add_zero, hZ, finrank_supported_range k _ (vertIdxOn_injective G i _ _),
    Nat.card_eq_finsetCard, Finset.card_powersetCard, Finset.card_univ] at h
  exact h

end Prop25

/-- **Aldi–Bevins (2024), Proposition 20** (over every field `k`): if `G` has no `1`-edges, then
`b_0(G) = 1`. -/
theorem hyperBetti_zero_of_no_singleton (k : Type u) [Field k] {V : Type u} [Finite V]
    [LinearOrder V] (G : SimpleHypergraph V) (hno1 : ∀ e ∈ G.edges, 2 ≤ e.card) :
    hyperBetti k G 0 = 1 := by
  have := Fintype.ofFinite V
  simpa using hyperBetti_of_lt_minEdgeCard k G le_rfl hno1 (by norm_num : 0 < 2)

section MinEdgeMonomials

variable {V : Type u} [Fintype V] (G : SimpleHypergraph V)

/-- Index type of the monomials `(s, 0)` (`|s| = N`), `({u}, x_e^*)` (`|e| = N`) and
`(∅, x_e^*)` (`|e| = N + 1`) spanning the subspace `W ⊆ C^N`. -/
abbrev MinEdgeIdx (N : ℕ) : Type u :=
  ↥((Finset.univ : Finset V).powersetCard N) ⊕ (V × ↥(G.edgesOfCard N)) ⊕
    ↥(G.edgesOfCard (N + 1))

/-- The monomials of degree `N` indexed by `MinEdgeIdx G N`. -/
noncomputable def minEdgeMono (N : ℕ) : MinEdgeIdx G N → MCCochainIdx G N
  | .inl s => vertIdx G s.val (Finset.mem_powersetCard.mp s.property).2
  | .inr (.inl (u, e)) => edgeIdx G {u} (edgeOfMem G e) (by
      have := card_edgeOfMem G e
      have := (G.nonempty_of_mem _ (edgeOfMem G e).property).card_pos
      rw [Finset.card_singleton]
      omega)
  | .inr (.inr e) => edgeIdx G ∅ (edgeOfMem G e) (by
      rw [Finset.card_empty, card_edgeOfMem]
      omega)

/-- `minEdgeMono` is injective. -/
lemma minEdgeMono_injective (N : ℕ) : Function.Injective (minEdgeMono G N) := by
  intro i j h
  have hv := congrArg (fun t : MCCochainIdx G N ↦ t.val.verts) h
  have he := congrArg (fun t : MCCochainIdx G N ↦ t.val.edges) h
  have h1 : ∀ e : G.Edge, Finsupp.single e (1 : ℕ) ≠ 0 := fun _ ↦
    Finsupp.single_ne_zero.mpr one_ne_zero
  rcases i with s | ⟨u, e⟩ | e <;> rcases j with s' | ⟨u', e'⟩ | e' <;>
    simp only [minEdgeMono, vertIdx, edgeIdx] at hv he
  · exact congrArg Sum.inl (Subtype.ext hv)
  · exact absurd he.symm (h1 _)
  · exact absurd he.symm (h1 _)
  · exact absurd he (h1 _)
  · rw [Finset.singleton_inj] at hv
    rw [Finsupp.single_left_inj one_ne_zero] at he
    subst hv
    exact congrArg (Sum.inr ∘ Sum.inl)
      (Prod.ext rfl (Subtype.ext (congrArg (Subtype.val : G.Edge → Finset V) he)))
  · exact absurd hv (Finset.singleton_nonempty u).ne_empty
  · exact absurd he (h1 _)
  · exact absurd hv.symm (Finset.singleton_nonempty u').ne_empty
  · rw [Finsupp.single_left_inj one_ne_zero] at he
    exact congrArg (Sum.inr ∘ Sum.inr)
      (Subtype.ext (congrArg (Subtype.val : G.Edge → Finset V) he))

/-- Every monomial of degree `N` (all edges of size `≥ N ≥ 2`) lies in the range of
`minEdgeMono`, or is `(∅, μ)` with an `N`-edge `e` and `μ e = 1`. -/
lemma mem_range_minEdgeMono_or {N : ℕ} (hN : 2 ≤ N) (hmin : ∀ e ∈ G.edges, N ≤ e.card)
    (m : MCCochainIdx G N) :
    m ∈ Set.range (minEdgeMono G N) ∨
      (m.val.verts = ∅ ∧ ∃ e ∈ m.val.edges.support, e.val.card = N ∧ m.val.edges e = 1) := by
  rcases edges_cases_of_deg_eq hN hmin m with h0 | ⟨e, hs, ⟨hv, hc⟩ | ⟨hv, hc⟩⟩ | h
  · refine Or.inl ⟨.inl ⟨m.val.verts, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩⟩,
      Subtype.ext (MCMonomial.ext rfl h0.symm)⟩
    simpa [MCMonomial.deg, h0] using m.property
  · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hv
    exact Or.inl ⟨.inr (.inl (u, ⟨e.val, Finset.mem_filter.mpr ⟨e.property, hc⟩⟩)),
      Subtype.ext (MCMonomial.ext hu.symm hs.symm)⟩
  · exact Or.inl ⟨.inr (.inr ⟨e.val, Finset.mem_filter.mpr ⟨e.property, hc⟩⟩),
      Subtype.ext (MCMonomial.ext hv.symm hs.symm)⟩
  · exact Or.inr h

/-- The `(N + 1)`-subsets `S ⊆ V` containing an `N`-edge or being an edge: the pure-vertex
monomials `(S, 0)` spanning `d(W)`. -/
noncomputable def minEdgeImage (N : ℕ) : Finset (Finset V) := by
  classical
  exact ((Finset.univ : Finset V).powersetCard (N + 1)).filter fun S ↦
    (∃ e ∈ G.edges, e.card = N ∧ e ⊆ S) ∨ S ∈ G.edges

/-- Membership in `minEdgeImage`. -/
lemma mem_minEdgeImage {N : ℕ} {S : Finset V} :
    S ∈ minEdgeImage G N ↔
      S.card = N + 1 ∧ ((∃ e ∈ G.edges, e.card = N ∧ e ⊆ S) ∨ S ∈ G.edges) := by
  simp [minEdgeImage, Finset.mem_powersetCard]

/-- Members of `minEdgeImage G N` have cardinality `N + 1`. -/
lemma card_of_mem_minEdgeImage (N : ℕ) : ∀ S ∈ minEdgeImage G N, S.card = N + 1 :=
  fun _ hS ↦ ((mem_minEdgeImage G).mp hS).1

omit [Fintype V] in
/-- Members of `G.edgesOfCard N` have cardinality `N`. -/
lemma card_of_mem_edgesOfCard (N : ℕ) : ∀ e ∈ G.edgesOfCard N, e.card = N :=
  fun _ he ↦ (Finset.mem_filter.mp he).2

end MinEdgeMonomials

section Prop28

variable (k : Type u) [Field k] {V : Type u} [LinearOrder V] (G : SimpleHypergraph V)

/-- In degree `N` (all edges of size `≥ N ≥ 2`), the coboundary space `B^N` is spanned by the
pure-vertex monomials `(e, 0)` for `N`-edges `e`. -/
lemma mcCoboundaries_minEdgeCard {N : ℕ} (hN : 2 ≤ N) (hmin : ∀ e ∈ G.edges, N ≤ e.card) :
    mcCoboundaries k G N =
      Finsupp.supported k k (Set.range (vertIdxOn G N (G.edgesOfCard N)
        (card_of_mem_edgesOfCard G N))) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  change LinearMap.range (mcDiff k G n) = _
  rw [LinearMap.range_eq_map, ← Finsupp.supported_univ]
  refine le_antisymm (map_mcDiff_supported_le k _ _ fun m _ ↦ ?_) ?_
  · rcases edges_eq_zero_or_of_lt hN hmin m (by omega) with h0 | ⟨-, hv, e, hc, hs⟩
    · rw [mcDiffBasis_eq_zero_of_edges_eq_zero k m h0]
      exact Submodule.zero_mem _
    · have hd : Disjoint m.val.verts e.val := by
        rw [hv]
        exact Finset.disjoint_empty_left _
      have hS : m.val.verts ∪ e.val = e.val := by simp [hv]
      rw [mcDiffBasis_eq_of_edges_eq_single k m e hs hd hS hc]
      refine Submodule.smul_mem _ _ (Finsupp.single_mem_supported k 1 ?_)
      exact ⟨⟨e.val, Finset.mem_filter.mpr ⟨e.property, hc⟩⟩, rfl⟩
  · rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨_, ⟨⟨e, he⟩, rfl⟩, rfl⟩
    obtain ⟨heG, hc⟩ := Finset.mem_filter.mp he
    let m : MCCochainIdx G n := edgeIdx G ∅ ⟨e, heG⟩ (by rw [Finset.card_empty]; dsimp; omega)
    have hd : Disjoint m.val.verts e := Finset.disjoint_empty_left _
    have hS : m.val.verts ∪ e = e := Finset.empty_union e
    have hdiff : mcDiffBasis k G m =
        (-1 : k) ^ diffSignExp m.val ⟨e, heG⟩ •
          Finsupp.single (vertIdxOn G (n + 1) _ (card_of_mem_edgesOfCard G (n + 1))
            ⟨e, he⟩) 1 :=
      mcDiffBasis_eq_of_edges_eq_single k m ⟨e, heG⟩ rfl hd hS hc
    exact single_mem_of_mcDiffBasis_eq k m _ _ hdiff
      (Submodule.mem_map_of_mem (Finsupp.single_mem_supported k 1 (Set.mem_univ m)))

/-- Every degree-`N` cocycle (all edges of size `≥ N ≥ 2`) is supported on `minEdgeMono G N`. -/
lemma mcCocycles_le_supported_minEdgeMono [Fintype V] {N : ℕ} (hN : 2 ≤ N)
    (hmin : ∀ e ∈ G.edges, N ≤ e.card) :
    mcCocycles k G N ≤ Finsupp.supported k k (Set.range (minEdgeMono G N)) := by
  intro x hx
  refine (Finsupp.mem_supported k x).mpr fun m hm ↦ ?_
  rcases mem_range_minEdgeMono_or G hN hmin m with hmem | ⟨hv, e, he, hc, h1⟩
  · exact hmem
  · refine absurd (apply_eq_zero_of_minEdge k hmin (LinearMap.mem_ker.mp hx) m hv e he hc ?_)
      (Finsupp.mem_support_iff.mp hm)
    simp [h1]

/-- The image under `d` of `supported (range (minEdgeMono G N))` is spanned by the pure-vertex
monomials `(S, 0)` for `S ∈ minEdgeImage G N`. -/
lemma map_mcDiff_supported_minEdgeMono [Fintype V] {N : ℕ} :
    (Finsupp.supported k k (Set.range (minEdgeMono G N))).map (mcDiff k G N) =
      Finsupp.supported k k (Set.range (vertIdxOn G (N + 1) (minEdgeImage G N)
        (card_of_mem_minEdgeImage G N))) := by
  classical
  refine le_antisymm (map_mcDiff_supported_le k _ _ ?_) ?_
  · rintro _ ⟨i, rfl⟩
    rcases i with s | ⟨u, e⟩ | e
    · rw [mcDiffBasis_eq_zero_of_edges_eq_zero k _ rfl]
      exact Submodule.zero_mem _
    · let m := minEdgeMono G N (.inr (.inl (u, e)))
      by_cases hu : u ∈ e.val
      · have hnd : ¬Disjoint m.val.verts (edgeOfMem G e).val := fun hd ↦
          Finset.disjoint_left.mp hd (Finset.mem_singleton_self u) hu
        rw [mcDiffBasis_eq_zero_of_not_disjoint k m (edgeOfMem G e) rfl hnd]
        exact Submodule.zero_mem _
      · have hd : Disjoint m.val.verts (edgeOfMem G e).val :=
          Finset.disjoint_singleton_left.mpr hu
        have hc : (m.val.verts ∪ (edgeOfMem G e).val).card = N + 1 := by
          rw [Finset.card_union_of_disjoint hd]
          change ({u} : Finset V).card + e.val.card = N + 1
          rw [Finset.card_singleton, (Finset.mem_filter.mp e.property).2]
          omega
        have hmemS : m.val.verts ∪ (edgeOfMem G e).val ∈ minEdgeImage G N :=
          (mem_minEdgeImage G).mpr ⟨hc, Or.inl ⟨e.val, (Finset.mem_filter.mp e.property).1,
            (Finset.mem_filter.mp e.property).2, Finset.subset_union_right⟩⟩
        rw [mcDiffBasis_eq_of_edges_eq_single k m (edgeOfMem G e) rfl hd rfl hc]
        exact Submodule.smul_mem _ _ (Finsupp.single_mem_supported k 1 ⟨⟨_, hmemS⟩, rfl⟩)
    · let m := minEdgeMono G N (.inr (.inr e))
      have hd : Disjoint m.val.verts (edgeOfMem G e).val := Finset.disjoint_empty_left _
      have hS : m.val.verts ∪ (edgeOfMem G e).val = e.val := Finset.empty_union _
      have hc : e.val.card = N + 1 := (Finset.mem_filter.mp e.property).2
      have hmemS : e.val ∈ minEdgeImage G N :=
        (mem_minEdgeImage G).mpr ⟨hc, Or.inr (Finset.mem_filter.mp e.property).1⟩
      rw [mcDiffBasis_eq_of_edges_eq_single k m (edgeOfMem G e) rfl hd hS hc]
      exact Submodule.smul_mem _ _ (Finsupp.single_mem_supported k 1 ⟨⟨_, hmemS⟩, rfl⟩)
  · rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨_, ⟨⟨S, hS⟩, rfl⟩, rfl⟩
    obtain ⟨hSc, hcase⟩ := (mem_minEdgeImage G).mp hS
    rcases hcase with ⟨e, heG, hec, hesub⟩ | hSe
    · obtain ⟨u, huS, hue⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := e) (t := S) (by omega)
      let eSub : G.edgesOfCard N := ⟨e, Finset.mem_filter.mpr ⟨heG, hec⟩⟩
      let m := minEdgeMono G N (.inr (.inl (u, eSub)))
      have hd : Disjoint m.val.verts (edgeOfMem G eSub).val :=
        Finset.disjoint_singleton_left.mpr hue
      have hSu : m.val.verts ∪ (edgeOfMem G eSub).val = S := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · exact Finset.union_subset (Finset.singleton_subset_iff.mpr huS) hesub
        · rw [Finset.card_union_of_disjoint hd]
          change S.card ≤ ({u} : Finset V).card + e.card
          rw [Finset.card_singleton, hec, hSc]
          omega
      have hdiff : mcDiffBasis k G m = (-1 : k) ^ diffSignExp m.val (edgeOfMem G eSub) •
          Finsupp.single (vertIdxOn G (N + 1) _ (card_of_mem_minEdgeImage G N) ⟨S, hS⟩) 1 :=
        mcDiffBasis_eq_of_edges_eq_single k m (edgeOfMem G eSub) rfl hd hSu hSc
      exact single_mem_of_mcDiffBasis_eq k m _ _ hdiff
        (Submodule.mem_map_of_mem (Finsupp.single_mem_supported k 1 ⟨_, rfl⟩))
    · let eSub : G.edgesOfCard (N + 1) := ⟨S, Finset.mem_filter.mpr ⟨hSe, hSc⟩⟩
      let m := minEdgeMono G N (.inr (.inr eSub))
      have hd : Disjoint m.val.verts (edgeOfMem G eSub).val := Finset.disjoint_empty_left _
      have hSu : m.val.verts ∪ (edgeOfMem G eSub).val = S := Finset.empty_union _
      have hdiff : mcDiffBasis k G m = (-1 : k) ^ diffSignExp m.val (edgeOfMem G eSub) •
          Finsupp.single (vertIdxOn G (N + 1) _ (card_of_mem_minEdgeImage G N) ⟨S, hS⟩) 1 :=
        mcDiffBasis_eq_of_edges_eq_single k m (edgeOfMem G eSub) rfl hd hSu hSc
      exact single_mem_of_mcDiffBasis_eq k m _ _ hdiff
        (Submodule.mem_map_of_mem (Finsupp.single_mem_supported k 1 ⟨_, rfl⟩))

/-- The cardinality of `minEdgeImage G N` written with `nuCount`. -/
lemma card_minEdgeImage_eq_sum [Fintype V] (N : ℕ) :
    (minEdgeImage G N).card =
      ∑ S ∈ (Finset.univ : Finset V).powersetCard (N + 1),
        min (nuCount G N S + if S ∈ G.edges then 1 else 0) 1 := by
  classical
  have hterm : ∀ S ∈ (Finset.univ : Finset V).powersetCard (N + 1),
      min (nuCount G N S + if S ∈ G.edges then 1 else 0) 1 =
        if (∃ e ∈ G.edges, e.card = N ∧ e ⊆ S) ∨ S ∈ G.edges then 1 else 0 := fun S _ ↦ by
    have hnu : 0 < nuCount G N S ↔ ∃ e ∈ G.edges, e.card = N ∧ e ⊆ S := by
      simp only [nuCount, Finset.card_pos, Finset.Nonempty, Finset.mem_filter,
        SimpleHypergraph.edgesOfCard]
      exact ⟨fun ⟨e, ⟨he, hc⟩, hs⟩ ↦ ⟨e, he, hc, hs⟩,
        fun ⟨e, he, hc, hs⟩ ↦ ⟨e, ⟨he, hc⟩, hs⟩⟩
    by_cases h : (∃ e ∈ G.edges, e.card = N ∧ e ⊆ S) ∨ S ∈ G.edges
    · rw [ite_eq_left h]
      rcases h with h1 | h2
      · have := hnu.mpr h1
        omega
      · simp only [h2, ↓reduceIte]
        omega
    · rw [ite_eq_right h]
      have h1 : ¬0 < nuCount G N S := fun hc ↦ h (Or.inl (hnu.mp hc))
      have h2 : S ∉ G.edges := fun he ↦ h (Or.inr he)
      simp only [h2, ↓reduceIte]
      omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Nat.cast_id]
  unfold minEdgeImage
  congr 1
  ext S
  simp

/-- **Aldi–Bevins (2024), corrected Proposition 28 (Erratum #3)** (over every field `k`):
if `2 ≤ N` and every edge of `G` has cardinality `≥ N`, then
`b_N(G) + ∑_S min(ν_N(S) + 1_{S ∈ E}, 1) = C(|V|, N) + (|V| - 1)|E_N| + |E_{N+1}|`. -/
theorem hyperBetti_minEdgeCard [Fintype V] {N : ℕ} (hN : 2 ≤ N)
    (hmin : ∀ e ∈ G.edges, N ≤ e.card) :
    hyperBetti k G N + ∑ S ∈ (Finset.univ : Finset V).powersetCard (N + 1),
        min (nuCount G N S + if S ∈ G.edges then 1 else 0) 1 =
      (Fintype.card V).choose N + (Fintype.card V - 1) * (G.edgesOfCard N).card +
        (G.edgesOfCard (N + 1)).card := by
  have hno1 : ∀ e ∈ G.edges, 2 ≤ e.card := fun e he ↦ hN.trans (hmin e he)
  let W := Finsupp.supported k k (Set.range (minEdgeMono G N))
  have := moduleFinite_mcCochain_of_no_singleton k G hno1 N
  let f : W →ₗ[k] MCCochain k G (N + 1) := (mcDiff k G N).comp W.subtype
  have hker : Module.finrank k f.ker = Module.finrank k (mcCocycles k G N) := by
    rw [LinearMap.ker_comp]
    have hle := mcCocycles_le_supported_minEdgeMono k G hN hmin
    exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have hrange : Module.finrank k f.range = (minEdgeImage G N).card := by
    rw [LinearMap.range_comp, Submodule.range_subtype, map_mcDiff_supported_minEdgeMono k G,
      finrank_supported_range k _ (vertIdxOn_injective G (N + 1) _ _), Nat.card_eq_finsetCard]
  have hdimW : Module.finrank k W =
      (Fintype.card V).choose N + Fintype.card V * (G.edgesOfCard N).card +
        (G.edgesOfCard (N + 1)).card := by
    rw [finrank_supported_range k _ (minEdgeMono_injective G N), Nat.card_eq_fintype_card]
    simp only [MinEdgeIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_univ]
    omega
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker, hdimW] at hrn
  have hB : Module.finrank k (mcCoboundaries k G N) = (G.edgesOfCard N).card := by
    rw [mcCoboundaries_minEdgeCard k G hN hmin,
      finrank_supported_range k _ (vertIdxOn_injective G N _ _), Nat.card_eq_finsetCard]
  have hbetti := hyperBetti_add_finrank_mcCoboundaries k G hno1 N
  rw [hB] at hbetti
  have hmul : Fintype.card V * (G.edgesOfCard N).card =
      (Fintype.card V - 1) * (G.edgesOfCard N).card + (G.edgesOfCard N).card := by
    by_cases hV : Fintype.card V = 0
    · have hE0 : (G.edgesOfCard N).card = 0 := Finset.card_eq_zero.mpr <|
        Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
          have := (G.nonempty_of_mem e (Finset.mem_filter.mp he).1).card_pos
          have := e.card_le_univ
          omega
      simp [hV, hE0]
    · rw [Nat.sub_one_mul]
      have : (G.edgesOfCard N).card ≤ Fintype.card V * (G.edgesOfCard N).card :=
        Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hV)
      omega
  rw [← card_minEdgeImage_eq_sum G N]
  omega

/-- **Corrected Proposition 28 for `N`-uniform hypergraphs** (over every field `k`):
if `2 ≤ N` and `G` is `N`-uniform, then
`b_N(G) + #{S ∈ V^(N+1) : ∃ e ∈ G.edges, e ⊆ S} = C(|V|, N) + (|V| - 1)|E|`. -/
theorem hyperBetti_minEdgeCard_of_isUniform [Fintype V] {N : ℕ} (hN : 2 ≤ N)
    (hG : G.IsUniform N) :
    hyperBetti k G N +
        ((Finset.univ.powersetCard (N + 1)).filter fun S ↦ ∃ e ∈ G.edges, e ⊆ S).card =
      (Fintype.card V).choose N + (Fintype.card V - 1) * G.edges.card := by
  classical
  have hmin : ∀ e ∈ G.edges, N ≤ e.card := fun e he ↦ (hG e he).ge
  have hEN : G.edgesOfCard N = G.edges :=
    Finset.filter_true_of_mem fun e he ↦ hG e he
  have hEN1 : G.edgesOfCard (N + 1) = ∅ :=
    Finset.filter_false_of_mem fun e he ↦ by
      have := hG e he
      omega
  have h := hyperBetti_minEdgeCard k G hN hmin
  rw [hEN, hEN1, Finset.card_empty, add_zero, ← card_minEdgeImage_eq_sum G N] at h
  convert h using 3
  ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    mem_minEdgeImage]
  refine and_congr_right fun hSc ↦ ?_
  constructor
  · rintro ⟨e, he, hsub⟩
    exact Or.inl ⟨e, he, hG e he, hsub⟩
  · rintro (⟨e, he, -, hsub⟩ | hSe)
    · exact ⟨e, he, hsub⟩
    · have := hG S hSe
      omega

/-- **Aldi–Bevins (2024), Example 29** (over every field `k`):
for `2 ≤ r`, the complete `r`-uniform hypergraph on `V` satisfies
`b_r(K_n^{(r)}) = r * C(n + 1, r + 1)`. -/
theorem hyperBetti_completeUniform [Fintype V] {r : ℕ} (hr : 2 ≤ r) :
    hyperBetti k (SimpleHypergraph.completeUniform V r (by omega)) r =
      r * (Fintype.card V + 1).choose (r + 1) := by
  let K := SimpleHypergraph.completeUniform V r (by omega)
  have h := hyperBetti_minEdgeCard_of_isUniform k K hr
    (SimpleHypergraph.completeUniform_isUniform r (by omega))
  have hfilt : ((Finset.univ : Finset V).powersetCard (r + 1)).filter
      (fun S ↦ ∃ e ∈ K.edges, e ⊆ S) = Finset.univ.powersetCard (r + 1) := by
    refine Finset.filter_true_of_mem fun S hS ↦ ?_
    have hSc : S.card = r + 1 := (Finset.mem_powersetCard.mp hS).2
    obtain ⟨e, heS, hec⟩ := Finset.exists_subset_card_eq (s := S) (n := r) (by omega)
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hec⟩, heS⟩
  have hE : K.edges.card = (Fintype.card V).choose r := by
    change ((Finset.univ : Finset (Finset V)).filter (fun s ↦ s.card = r)).card = _
    rw [← Finset.card_univ, ← Finset.card_powersetCard r (Finset.univ : Finset V),
      Finset.powersetCard_eq_filter]
    simp
  rw [hfilt, Finset.card_powersetCard, Finset.card_univ] at h
  change hyperBetti k K r + (Fintype.card V).choose (r + 1) =
    (Fintype.card V).choose r + (Fintype.card V - 1) * K.edges.card at h
  rw [hE] at h
  set n := Fintype.card V
  have hbinom : r * (n + 1).choose (r + 1) + n.choose (r + 1) =
      n.choose r + (n - 1) * n.choose r := by
    by_cases hnr : n < r
    · rw [Nat.choose_eq_zero_of_lt hnr, Nat.choose_eq_zero_of_lt (by omega : n < r + 1),
        Nat.choose_eq_zero_of_lt (by omega : n + 1 < r + 1)]
      simp
    · push Not at hnr
      have hpascal := Nat.choose_succ_succ' n r
      have hstep := Nat.choose_succ_right_eq n r
      have h1 : r * (n + 1).choose (r + 1) + n.choose (r + 1) =
          r * n.choose r + n.choose (r + 1) * (r + 1) := by
        rw [hpascal]
        ring
      rw [h1, hstep, Nat.sub_one_mul]
      have hle : n.choose r ≤ n * n.choose r := Nat.le_mul_of_pos_left _ (by omega)
      have hsum : r * n.choose r + n.choose r * (n - r) = n * n.choose r := by
        calc r * n.choose r + n.choose r * (n - r)
            = (r + (n - r)) * n.choose r := by ring
          _ = n * n.choose r := by rw [Nat.add_sub_of_le hnr]
      omega
  change hyperBetti k K r = r * (n + 1).choose (r + 1)
  omega

end Prop28

end Hypergraph
