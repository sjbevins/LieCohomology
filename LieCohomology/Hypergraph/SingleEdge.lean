/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.Hypergraph.MaurerCartan

/-!
# Betti numbers of the single-edge hypergraph

Formalizes Aldi–Bevins (2024) (`arXiv:2212.13608`), Example 21: the `L_∞`-Betti numbers of the
hypergraph `e_m = SimpleHypergraph.singleEdge m _` on `Fin m` with the single hyperedge
`Finset.univ`.

* `Hypergraph.ker_eq_supported_of_monomial`, `Hypergraph.range_eq_supported_of_monomial`: kernel
  and range of a linear map between `Finsupp` spaces sending each basis vector to `0` or to a
  nonzero multiple of a basis vector, injectively.
* `Hypergraph.finrank_quotient_comap_add_finrank`, `Hypergraph.finrank_supported`: dimension
  counts for cohomology quotients and coordinate subspaces.
* `Hypergraph.hyperBetti_singleEdge_eq_card`: `b_p(e_m)` counts the basis monomials `(S, r)` of
  degree `p` that are neither sources `(∅, r ≥ 1)` nor targets `(univ, r)` of `d`.
* `Hypergraph.hyperBetti_singleEdge_even`: for even `m ≥ 2` and any field,
  `b_p + [p = m] = C(m, p) + [m ≤ p] C(m, p + 1 - m)`.
* `Hypergraph.hyperBetti_singleEdge_odd`: for odd `m ≥ 3` in characteristic zero and `p ≥ 1`,
  `b_p = C(m, (p - 1) % (m - 1) + 1)`.
-/

@[expose] public section

namespace Hypergraph

open SimpleHypergraph

section Monomial

variable {k : Type*} [Field k] {ι κ : Type*}

/-- Kernel of a linear map `f` sending `single i 1` to `c i • single (τ i) 1` (with `c i ≠ 0` and
`τ` injective) for `i ∈ N`, and to `0` for `i ∉ N`: the coordinate subspace on `Nᶜ`. -/
theorem ker_eq_supported_of_monomial (f : (ι →₀ k) →ₗ[k] (κ →₀ k)) (N : Set ι) (τ : N → κ)
    (c : N → k) (hc : ∀ i, c i ≠ 0) (hτ : Function.Injective τ)
    (hN : ∀ i (hi : i ∈ N), f (Finsupp.single i 1) = c ⟨i, hi⟩ • Finsupp.single (τ ⟨i, hi⟩) 1)
    (hZ : ∀ i ∉ N, f (Finsupp.single i 1) = 0) :
    LinearMap.ker f = Finsupp.supported k k Nᶜ := by
  classical
  apply le_antisymm
  · intro x hx
    rw [Finsupp.mem_supported]
    intro i hi
    by_contra hiN
    have hiN' : i ∈ N := by simpa using hiN
    have key : (FunLike.evalLinearMap k (κ →₀ k) (τ ⟨i, hiN'⟩)).comp f =
        c ⟨i, hiN'⟩ • FunLike.evalLinearMap k (ι →₀ k) i := by
      refine Finsupp.lhom_ext fun j b ↦ ?_
      rw [LinearMap.comp_apply, LinearMap.smul_apply, FunLike.evalLinearMap_apply,
        FunLike.evalLinearMap_apply, ← Finsupp.smul_single_one j b, map_smul, smul_apply,
        smul_apply]
      by_cases hj : j ∈ N
      · rw [hN j hj, smul_apply]
        by_cases hij : j = i
        · subst hij
          simp only [Finsupp.single_eq_same, smul_eq_mul, mul_one]
          exact mul_comm _ _
        · have hτij : τ ⟨j, hj⟩ ≠ τ ⟨i, hiN'⟩ := fun h ↦ hij (congrArg Subtype.val (hτ h))
          simp [hτij, hij]
      · have hij : j ≠ i := fun h ↦ hj (h ▸ hiN')
        simp [hZ j hj, hij]
    have hx' := LinearMap.congr_fun key x
    rw [LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero, LinearMap.smul_apply,
      FunLike.evalLinearMap_apply, smul_eq_mul] at hx'
    rcases mul_eq_zero.mp hx'.symm with h | h
    · exact hc _ h
    · exact Finsupp.mem_support_iff.mp hi h
  · rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact hZ i hi

/-- Range of a linear map `f` sending `single i 1` to `c i • single (τ i) 1` (with `c i ≠ 0`) for
`i ∈ N`, and to `0` for `i ∉ N`: the coordinate subspace on `Set.range τ`. -/
theorem range_eq_supported_of_monomial (f : (ι →₀ k) →ₗ[k] (κ →₀ k)) (N : Set ι) (τ : N → κ)
    (c : N → k) (hc : ∀ i, c i ≠ 0)
    (hN : ∀ i (hi : i ∈ N), f (Finsupp.single i 1) = c ⟨i, hi⟩ • Finsupp.single (τ ⟨i, hi⟩) 1)
    (hZ : ∀ i ∉ N, f (Finsupp.single i 1) = 0) :
    LinearMap.range f = Finsupp.supported k k (Set.range τ) := by
  classical
  apply le_antisymm
  · rw [LinearMap.range_eq_map, ← Finsupp.supported_univ (R := k) (M := k),
      Finsupp.supported_eq_span_single, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, -, rfl⟩, rfl⟩
    by_cases hi : i ∈ N
    · rw [SetLike.mem_coe, hN i hi]
      exact Submodule.smul_mem _ _ (Finsupp.single_mem_supported k _ ⟨⟨i, hi⟩, rfl⟩)
    · rw [SetLike.mem_coe, hZ i hi]
      exact Submodule.zero_mem _
  · rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨_, ⟨⟨i, hi⟩, rfl⟩, rfl⟩
    refine ⟨Finsupp.single i (c ⟨i, hi⟩)⁻¹, ?_⟩
    rw [← Finsupp.smul_single_one, map_smul, hN i hi, smul_smul, inv_mul_cancel₀ (hc _),
      one_smul]

/-- For subspaces `B ≤ Z` of a finite-dimensional space, `dim (Z / B) + dim B = dim Z`. -/
theorem finrank_quotient_comap_add_finrank {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (Z B : Submodule k V) (h : B ≤ Z) :
    Module.finrank k (Z ⧸ B.comap Z.subtype) + Module.finrank k B = Module.finrank k Z := by
  have h1 := Submodule.finrank_quotient_add_finrank (B.comap Z.subtype)
  rwa [(Submodule.comapSubtypeEquivOfLe h).finrank_eq] at h1

/-- The coordinate subspace on a finite set `s` has dimension `|s|`. -/
theorem finrank_supported (s : Finset ι) :
    Module.finrank k (Finsupp.supported k k (↑s : Set ι)) = s.card := by
  rw [(Finsupp.supportedEquivFinsupp (M := k) (R := k) (↑s : Set ι)).finrank_eq,
    Module.finrank_finsupp_self]
  simp

end Monomial

section SingleEdge

variable {m : ℕ} (hm : 0 < m)

/-- The unique hyperedge `Finset.univ` of the single-edge hypergraph `e_m`. -/
def singleEdgeTop : (singleEdge m hm).Edge :=
  ⟨Finset.univ, Finset.mem_singleton_self _⟩

/-- Every hyperedge of `e_m` is `Finset.univ`. -/
lemma eq_singleEdgeTop (e : (singleEdge m hm).Edge) : e = singleEdgeTop hm :=
  Subtype.ext (Finset.mem_singleton.mp e.property)

/-- Edge-multiplicity vectors of `e_m` are determined by the multiplicity of `Finset.univ`. -/
lemma singleEdge_edges_ext {μ ν : (singleEdge m hm).Edge →₀ ℕ}
    (h : μ (singleEdgeTop hm) = ν (singleEdgeTop hm)) : μ = ν :=
  Finsupp.ext fun e ↦ by rw [eq_singleEdgeTop hm e]; exact h

/-- The hyperedge of `e_m` has `m` vertices. -/
lemma card_singleEdgeTop : (singleEdgeTop hm).val.card = m := by
  simp [singleEdgeTop]

/-- Degree of a monomial `(S, r)` of `e_m`: `|S| + r (m - 1)`. -/
lemma singleEdge_deg (μ : MCMonomial (singleEdge m hm)) :
    μ.deg = μ.verts.card + μ.edges (singleEdgeTop hm) * (m - 1) := by
  unfold MCMonomial.deg
  rw [Finsupp.sum_of_support_subset μ.edges (s := {singleEdgeTop hm})
    (fun e _ ↦ Finset.mem_singleton.mpr (eq_singleEdgeTop hm e))
    (fun e c ↦ c * (e.val.card - 1)) (fun _ _ ↦ zero_mul _),
    Finset.sum_singleton, card_singleEdgeTop]

/-- The multiplicity of `Finset.univ` is at most `1` when `m` is even. -/
lemma singleEdge_edges_le_one (μ : MCMonomial (singleEdge m hm)) (heven : Even m) :
    μ.edges (singleEdgeTop hm) ≤ 1 :=
  μ.even_le_one _ (by rw [card_singleEdgeTop]; exact heven)

/-- For `m ≥ 2`, `e_m` has finitely many basis monomials of each degree. -/
lemma finite_singleEdge_idx (hm2 : 2 ≤ m) (p : ℕ) : Finite (MCCochainIdx (singleEdge m hm) p) :=
  finite_mcCochainIdx_of_no_singleton _ (fun e he ↦ by
    rw [Finset.mem_singleton.mp he, Finset.card_univ, Fintype.card_fin]; exact hm2) p

/-- Sources of `d` in degree `p`: the basis monomials `(∅, r)` with `r ≥ 1`. -/
def singleEdgeSource (p : ℕ) : Set (MCCochainIdx (singleEdge m hm) p) :=
  {i | i.val.verts = ∅ ∧ i.val.edges (singleEdgeTop hm) ≠ 0}

/-- Targets of `d` in degree `p`: the basis monomials `(univ, r)` (with `r = 0` if `m` is even). -/
def singleEdgeTarget (p : ℕ) : Set (MCCochainIdx (singleEdge m hm) p) :=
  {j | j.val.verts = Finset.univ ∧ (Even m → j.val.edges (singleEdgeTop hm) = 0)}

/-- The image `(univ, r - 1)` under `d` of a source monomial `(∅, r)`. -/
noncomputable def singleEdgeShift {p : ℕ} (i : singleEdgeSource hm p) :
    MCCochainIdx (singleEdge m hm) (p + 1) :=
  ⟨⟨i.val.val.verts ∪ (singleEdgeTop hm).val, edgeDec i.val.val.edges (singleEdgeTop hm),
    fun e' he' ↦ le_trans (Nat.sub_le _ _) (i.val.val.even_le_one e' he')⟩,
    (deg_diff_step i.val.val (singleEdgeTop hm) (Finsupp.mem_support_iff.mpr i.property.2)
      (by rw [i.property.1]; exact Finset.disjoint_empty_left _)).trans
      (congrArg (· + 1) i.val.property)⟩

variable (k : Type) [Field k]

/-- The coefficient `± r` in `d(∅, r) = ± r · (univ, r - 1)`. -/
noncomputable def singleEdgeCoeff {p : ℕ} (i : singleEdgeSource hm p) : k :=
  (i.val.val.edges (singleEdgeTop hm) : k) * (-1 : k) ^ diffSignExp i.val.val (singleEdgeTop hm)

/-- The differential of a source monomial `(∅, r)` is `± r · (univ, r - 1)`. -/
lemma mcDiffBasis_singleEdge_source {p : ℕ} (i : MCCochainIdx (singleEdge m hm) p)
    (hi : i ∈ singleEdgeSource hm p) :
    mcDiffBasis k (singleEdge m hm) i =
      singleEdgeCoeff hm k ⟨i, hi⟩ • Finsupp.single (singleEdgeShift hm ⟨i, hi⟩) 1 := by
  classical
  have he : singleEdgeTop hm ∈ i.val.edges.support := Finsupp.mem_support_iff.mpr hi.2
  have hd : Disjoint i.val.verts (singleEdgeTop hm).val := by
    rw [hi.1]; exact Finset.disjoint_empty_left _
  unfold mcDiffBasis
  rw [Finset.sum_eq_single_of_mem ⟨singleEdgeTop hm, he⟩ (Finset.mem_attach _ _)
    (fun b _ hb ↦ absurd (Subtype.ext (eq_singleEdgeTop hm b.val)) hb)]
  dsimp only
  rw [dite_eq_left hd]
  rfl

/-- The differential of a non-source monomial vanishes. -/
lemma mcDiffBasis_singleEdge_of_notMem {p : ℕ} (i : MCCochainIdx (singleEdge m hm) p)
    (hi : i ∉ singleEdgeSource hm p) : mcDiffBasis k (singleEdge m hm) i = 0 := by
  classical
  unfold mcDiffBasis
  refine Finset.sum_eq_zero fun ⟨e, he⟩ _ ↦ ?_
  obtain rfl := eq_singleEdgeTop hm e
  have hne : i.val.verts ≠ ∅ := fun h ↦ hi ⟨h, Finsupp.mem_support_iff.mp he⟩
  have hnd : ¬Disjoint i.val.verts (singleEdgeTop hm).val := by
    obtain ⟨v, hv⟩ := Finset.ne_empty_iff_nonempty.mp hne
    exact fun hd ↦ Finset.disjoint_left.mp hd hv (Finset.mem_univ v)
  exact dite_eq_right hnd

/-- Distinct sources have distinct images under `d`. -/
lemma singleEdgeShift_injective (p : ℕ) : Function.Injective (singleEdgeShift hm (p := p)) := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ h
  have h2 : edgeDec i.val.edges (singleEdgeTop hm) (singleEdgeTop hm) =
      edgeDec j.val.edges (singleEdgeTop hm) (singleEdgeTop hm) :=
    congrArg (fun x : MCCochainIdx (singleEdge m hm) (p + 1) ↦ x.val.edges (singleEdgeTop hm)) h
  rw [edgeDec_apply, edgeDec_apply, Finsupp.single_eq_same] at h2
  have hi2 := hi.2
  have hj2 := hj.2
  refine Subtype.ext (Subtype.ext (MCMonomial.ext (hi.1.trans hj.1.symm) ?_))
  exact singleEdge_edges_ext hm
    (show i.val.edges (singleEdgeTop hm) = j.val.edges (singleEdgeTop hm) by omega)

/-- The coefficient `± r` is nonzero: `r = 1` if `m` is even, and `hk` covers odd `m`. -/
lemma singleEdgeCoeff_ne_zero (hk : ¬Even m → ∀ r : ℕ, r ≠ 0 → (r : k) ≠ 0) {p : ℕ}
    (i : singleEdgeSource hm p) : singleEdgeCoeff hm k i ≠ 0 := by
  refine mul_ne_zero ?_ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  by_cases heven : Even m
  · have h1 := singleEdge_edges_le_one hm i.val.val heven
    have h2 := i.property.2
    have h3 : i.val.val.edges (singleEdgeTop hm) = 1 := by omega
    rw [h3, Nat.cast_one]; exact one_ne_zero
  · exact hk heven _ i.property.2

/-- The cocycles of `e_m` are spanned by the non-source monomials. -/
lemma mcCocycles_singleEdge (hk : ¬Even m → ∀ r : ℕ, r ≠ 0 → (r : k) ≠ 0) (p : ℕ) :
    mcCocycles k (singleEdge m hm) p = Finsupp.supported k k (singleEdgeSource hm p)ᶜ :=
  ker_eq_supported_of_monomial _ _ (singleEdgeShift hm) (singleEdgeCoeff hm k)
    (singleEdgeCoeff_ne_zero hm k hk) (singleEdgeShift_injective hm p)
    (fun i hi ↦ by rw [mcDiff_single, one_smul, mcDiffBasis_singleEdge_source hm k i hi])
    (fun i hi ↦ by rw [mcDiff_single, one_smul, mcDiffBasis_singleEdge_of_notMem hm k i hi])

/-- The images of sources under `d` are exactly the targets. -/
lemma range_singleEdgeShift (p : ℕ) :
    Set.range (singleEdgeShift hm (p := p)) = singleEdgeTarget hm (p + 1) := by
  ext j
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨?_, fun heven ↦ ?_⟩
    · change i.val.val.verts ∪ (singleEdgeTop hm).val = Finset.univ
      rw [i.property.1, Finset.empty_union]; rfl
    · change edgeDec i.val.val.edges (singleEdgeTop hm) (singleEdgeTop hm) = 0
      have := singleEdge_edges_le_one hm i.val.val heven
      rw [edgeDec_apply, Finsupp.single_eq_same]; omega
  · rintro ⟨hv, he⟩
    have hdeg := j.property
    rw [singleEdge_deg, hv, Finset.card_univ, Fintype.card_fin] at hdeg
    refine ⟨⟨⟨⟨∅, j.val.edges + Finsupp.single (singleEdgeTop hm) 1, fun e he' ↦ ?_⟩, ?_⟩,
      ?_⟩, ?_⟩
    · obtain rfl := eq_singleEdgeTop hm e
      rw [card_singleEdgeTop] at he'
      simp [he he']
    · rw [singleEdge_deg]
      simp only [Finset.card_empty, add_apply, Finsupp.single_eq_same, zero_add, add_mul,
        one_mul]
      omega
    · exact ⟨rfl, by simp⟩
    · refine Subtype.ext (MCMonomial.ext ?_ ?_)
      · change ∅ ∪ (singleEdgeTop hm).val = j.val.verts
        rw [Finset.empty_union, hv]; rfl
      · exact singleEdge_edges_ext hm (by simp [singleEdgeShift])

/-- The coboundaries of `e_m` are spanned by the target monomials. -/
lemma mcCoboundaries_singleEdge (hk : ¬Even m → ∀ r : ℕ, r ≠ 0 → (r : k) ≠ 0) (p : ℕ) :
    mcCoboundaries k (singleEdge m hm) p = Finsupp.supported k k (singleEdgeTarget hm p) := by
  cases p with
  | zero =>
    have h : singleEdgeTarget hm 0 = ∅ := by
      ext j
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hj
      have hdeg := j.property
      rw [singleEdge_deg, hj.1, Finset.card_univ, Fintype.card_fin] at hdeg
      omega
    rw [h, Finsupp.supported_empty]; rfl
  | succ q =>
    rw [← range_singleEdgeShift]
    exact range_eq_supported_of_monomial _ _ (singleEdgeShift hm) (singleEdgeCoeff hm k)
      (singleEdgeCoeff_ne_zero hm k hk)
      (fun i hi ↦ by rw [mcDiff_single, one_smul, mcDiffBasis_singleEdge_source hm k i hi])
      (fun i hi ↦ by rw [mcDiff_single, one_smul, mcDiffBasis_singleEdge_of_notMem hm k i hi])

/-- A basis monomial of `e_m` survives to cohomology iff it is neither a source nor a target. -/
def singleEdgeSurvives {p : ℕ} (i : MCCochainIdx (singleEdge m hm) p) : Prop :=
  i ∉ singleEdgeSource hm p ∧ i ∉ singleEdgeTarget hm p

open scoped Classical in
/-- `b_p(e_m)` is the number of surviving basis monomials of degree `p`. -/
theorem hyperBetti_singleEdge_eq_card (hk : ¬Even m → ∀ r : ℕ, r ≠ 0 → (r : k) ≠ 0) (p : ℕ)
    [Fintype (MCCochainIdx (singleEdge m hm) p)] :
    hyperBetti k (singleEdge m hm) p =
      (Finset.univ.filter (singleEdgeSurvives hm (p := p))).card := by
  have hcoe : ∀ (S : Set (MCCochainIdx (singleEdge m hm) p)) (inst : DecidablePred (· ∈ S)),
      (↑(@Finset.filter _ (· ∈ S) inst Finset.univ) : Set _) = S := fun S _ ↦ by ext; simp
  have hsub : Finset.univ.filter (· ∈ singleEdgeTarget hm p) ⊆
      Finset.univ.filter (· ∈ (singleEdgeSource hm p)ᶜ) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff] at hj ⊢
    rintro ⟨hj0, -⟩
    have hu : (Finset.univ : Finset (Fin m)) = ∅ := hj.1.symm.trans hj0
    exact (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm⟩ : Fin m)⟩).ne_empty hu
  have hZ : Module.finrank k (mcCocycles k (singleEdge m hm) p) =
      (Finset.univ.filter (· ∈ (singleEdgeSource hm p)ᶜ)).card := by
    rw [mcCocycles_singleEdge hm k hk p, ← finrank_supported (k := k), hcoe _ _]
  have hB : Module.finrank k (mcCoboundaries k (singleEdge m hm) p) =
      (Finset.univ.filter (· ∈ singleEdgeTarget hm p)).card := by
    rw [mcCoboundaries_singleEdge hm k hk p, ← finrank_supported (k := k), hcoe _ _]
  have h : hyperBetti k (singleEdge m hm) p +
      Module.finrank k (mcCoboundaries k (singleEdge m hm) p) =
      Module.finrank k (mcCocycles k (singleEdge m hm) p) :=
    finrank_quotient_comap_add_finrank _ _ (mcCoboundaries_le_mcCocycles k _ p)
  have hsd := Finset.card_sdiff_of_subset hsub
  have hcard := Finset.card_le_card hsub
  have heq : Finset.univ.filter (· ∈ (singleEdgeSource hm p)ᶜ) \
      Finset.univ.filter (· ∈ singleEdgeTarget hm p) =
      Finset.univ.filter (singleEdgeSurvives hm (p := p)) := by
    ext i
    simp [singleEdgeSurvives]
  rw [← heq]
  omega

/-- Counting basis monomials of `e_m` with fixed multiplicity `r` of `univ` and vertex condition
`Q`: they correspond to the `n`-subsets satisfying `Q`, where `n + r (m - 1) = p`. -/
lemma card_singleEdge_of_mem_iff {p : ℕ} (T : Finset (MCCochainIdx (singleEdge m hm) p))
    (Q : Finset (Fin m) → Prop) [DecidablePred Q] (r n : ℕ) (hr : Even m → r ≤ 1)
    (hn : n + r * (m - 1) = p)
    (hT : ∀ i, i ∈ T ↔ i.val.edges (singleEdgeTop hm) = r ∧ Q i.val.verts) :
    T.card = ((Finset.powersetCard n Finset.univ).filter Q).card := by
  refine Finset.card_bij (fun i _ ↦ i.val.verts) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hr', hQ⟩ := (hT i).mp hi
    have hdeg := i.property
    rw [singleEdge_deg, hr'] at hdeg
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩, hQ⟩
  · intro i hi j hj hij
    have hi' := ((hT i).mp hi).1
    have hj' := ((hT j).mp hj).1
    exact Subtype.ext (MCMonomial.ext hij (singleEdge_edges_ext hm (hi'.trans hj'.symm)))
  · intro S hS
    obtain ⟨hS1, hQ⟩ := Finset.mem_filter.mp hS
    have hcard := (Finset.mem_powersetCard.mp hS1).2
    refine ⟨⟨⟨S, Finsupp.single (singleEdgeTop hm) r, fun e he ↦ ?_⟩, ?_⟩,
      (hT _).mpr ⟨Finsupp.single_eq_same, hQ⟩, rfl⟩
    · obtain rfl := eq_singleEdgeTop hm e
      rw [card_singleEdgeTop] at he
      rw [Finsupp.single_eq_same]; exact hr he
    · rw [singleEdge_deg]
      change S.card + Finsupp.single (singleEdgeTop hm) r (singleEdgeTop hm) * (m - 1) = p
      rw [Finsupp.single_eq_same]
      omega

/-- Even `m`: surviving monomials `(S, 0)` (so `S ≠ univ`) number `C(m, p) - [p = m]`. -/
lemma card_singleEdge_even_zero {p : ℕ}
    (T : Finset (MCCochainIdx (singleEdge m hm) p))
    (hT : ∀ i, i ∈ T ↔ singleEdgeSurvives hm i ∧ i.val.edges (singleEdgeTop hm) = 0) :
    T.card + (if p = m then 1 else 0) = m.choose p := by
  classical
  rw [card_singleEdge_of_mem_iff hm T (· ≠ Finset.univ) 0 p (fun _ ↦ zero_le_one) (by simp)
    (fun i ↦ (hT i).trans ⟨fun ⟨⟨_, hT'⟩, h0⟩ ↦ ⟨h0, fun hu ↦ hT' ⟨hu, fun _ ↦ h0⟩⟩,
      fun ⟨h0, hu⟩ ↦ ⟨⟨fun h ↦ h.2 h0, fun h ↦ hu h.1⟩, h0⟩⟩), Finset.filter_ne']
  by_cases hpm : p = m
  · have hmem : (Finset.univ : Finset (Fin m)) ∈ Finset.powersetCard p Finset.univ :=
      Finset.mem_powersetCard.mpr ⟨subset_rfl, by rw [Finset.card_univ, Fintype.card_fin, hpm]⟩
    rw [ite_eq_left hpm, Finset.card_erase_of_mem hmem, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, hpm, Nat.choose_self]
  · have hmem : (Finset.univ : Finset (Fin m)) ∉ Finset.powersetCard p Finset.univ := fun h ↦
      hpm (by rw [← (Finset.mem_powersetCard.mp h).2, Finset.card_univ, Fintype.card_fin])
    rw [ite_eq_right hpm, Finset.erase_eq_of_notMem hmem, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, add_zero]

/-- Even `m`: surviving monomials `(S, 1)` (so `S ≠ ∅`) number `[m ≤ p] C(m, p + 1 - m)`. -/
lemma card_singleEdge_even_one (heven : Even m) {p : ℕ}
    (T : Finset (MCCochainIdx (singleEdge m hm) p))
    (hT : ∀ i, i ∈ T ↔ singleEdgeSurvives hm i ∧ ¬i.val.edges (singleEdgeTop hm) = 0) :
    T.card = if m ≤ p then m.choose (p + 1 - m) else 0 := by
  classical
  have hT1 : ∀ i, i ∈ T ↔ i.val.edges (singleEdgeTop hm) = 1 ∧ i.val.verts ≠ ∅ := fun i ↦ by
    have hle := singleEdge_edges_le_one hm i.val heven
    refine (hT i).trans ⟨fun ⟨⟨hN, _⟩, h0⟩ ↦ ⟨by omega, fun he ↦ hN ⟨he, h0⟩⟩,
      fun ⟨h1, hne⟩ ↦ ⟨⟨fun h ↦ hne h.1, fun h ↦ ?_⟩, by omega⟩⟩
    have := h.2 heven
    omega
  by_cases hp : m - 1 ≤ p
  · rw [card_singleEdge_of_mem_iff hm T (· ≠ ∅) 1 (p - (m - 1)) (fun _ ↦ le_rfl) (by omega) hT1]
    by_cases hmp : m ≤ p
    · have hall : ∀ S ∈ Finset.powersetCard (p - (m - 1)) (Finset.univ : Finset (Fin m)),
          S ≠ ∅ := fun S hS h ↦ by
        have hcard := (Finset.mem_powersetCard.mp hS).2
        rw [h, Finset.card_empty] at hcard
        omega
      rw [ite_eq_left hmp, Finset.filter_true_of_mem hall, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, show p - (m - 1) = p + 1 - m by omega]
    · rw [ite_eq_right hmp, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S hS hne
      have hcard := (Finset.mem_powersetCard.mp hS).2
      exact hne (Finset.card_eq_zero.mp (by omega))
  · rw [ite_eq_right (by omega : ¬m ≤ p), Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have h1 := ((hT1 i).mp hi).1
    have hdeg := i.property
    rw [singleEdge_deg, h1, one_mul] at hdeg
    omega

/-- **Aldi–Bevins (2024), Example 21, even case.** For even `m ≥ 2` and any field `k`, the
single-edge hypergraph `e_m` has `b_p + [p = m] = C(m, p) + [m ≤ p] C(m, p + 1 - m)`. -/
theorem hyperBetti_singleEdge_even (k : Type) [Field k] {m : ℕ} (hm : 2 ≤ m) (heven : Even m)
    (p : ℕ) :
    hyperBetti k (singleEdge m (by omega)) p + (if p = m then 1 else 0) =
      m.choose p + if m ≤ p then m.choose (p + 1 - m) else 0 := by
  classical
  have hm0 : 0 < m := by omega
  have := finite_singleEdge_idx hm0 hm p
  have : Fintype (MCCochainIdx (singleEdge m hm0) p) := Fintype.ofFinite _
  rw [hyperBetti_singleEdge_eq_card hm0 k (fun h ↦ absurd heven h) p,
    ← Finset.card_filter_add_card_filter_not
      (fun i : MCCochainIdx (singleEdge m hm0) p ↦ i.val.edges (singleEdgeTop hm0) = 0)]
  have h0 := card_singleEdge_even_zero hm0
    ((Finset.univ.filter (singleEdgeSurvives hm0 (p := p))).filter
      fun i ↦ i.val.edges (singleEdgeTop hm0) = 0) (fun i ↦ by simp)
  have h1 := card_singleEdge_even_one hm0 heven
    ((Finset.univ.filter (singleEdgeSurvives hm0 (p := p))).filter
      fun i ↦ ¬i.val.edges (singleEdgeTop hm0) = 0) (fun i ↦ by simp)
  rw [h1]
  omega

/-- **Aldi–Bevins (2024), Example 21, odd case.** For odd `m ≥ 3` over a field of characteristic
zero, the single-edge hypergraph `e_m` has `b_p = C(m, (p - 1) % (m - 1) + 1)` for `p ≥ 1`. -/
theorem hyperBetti_singleEdge_odd (k : Type) [Field k] [CharZero k] {m : ℕ} (hm : 3 ≤ m)
    (hodd : Odd m) {p : ℕ} (hp : 1 ≤ p) :
    hyperBetti k (singleEdge m (by omega)) p = m.choose ((p - 1) % (m - 1) + 1) := by
  classical
  have hm0 : 0 < m := by omega
  have hev : ¬Even m := Nat.not_even_iff_odd.mpr hodd
  have := finite_singleEdge_idx hm0 (by omega) p
  have : Fintype (MCCochainIdx (singleEdge m hm0) p) := Fintype.ofFinite _
  have hdm := Nat.div_add_mod (p - 1) (m - 1)
  have hsm : (p - 1) % (m - 1) < m - 1 := Nat.mod_lt _ (by omega)
  rw [hyperBetti_singleEdge_eq_card hm0 k (fun _ r hr ↦ Nat.cast_ne_zero.mpr hr) p,
    card_singleEdge_of_mem_iff hm0 _ (fun S ↦ S.card = (p - 1) % (m - 1) + 1)
      ((p - 1) / (m - 1)) ((p - 1) % (m - 1) + 1) (fun h ↦ absurd h hev)
      (by rw [mul_comm]; omega) (fun i ↦ ?_),
    Finset.filter_true_of_mem fun S hS ↦ (Finset.mem_powersetCard.mp hS).2,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hdeg : i.val.verts.card + (m - 1) * i.val.edges (singleEdgeTop hm0) = p := by
    rw [mul_comm, ← singleEdge_deg]; exact i.property
  have hcard : i.val.verts.card ≤ m := by
    simpa using Finset.card_le_univ i.val.verts
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hN, hT⟩
    have h1 : i.val.verts ≠ ∅ := fun h ↦ by
      by_cases h0 : i.val.edges (singleEdgeTop hm0) = 0
      · rw [h, h0, Finset.card_empty] at hdeg; omega
      · exact hN ⟨h, h0⟩
    have h1' : 1 ≤ i.val.verts.card :=
      Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp h1)
    have h2 : i.val.verts.card ≠ m := fun h ↦
      hT ⟨Finset.eq_univ_of_card _ (by rw [h, Fintype.card_fin]), fun h' ↦ absurd h' hev⟩
    obtain ⟨hq, hs⟩ := (Nat.div_mod_unique (by omega : 0 < m - 1)).mpr
      (⟨by omega, by omega⟩ : i.val.verts.card - 1 + (m - 1) * i.val.edges (singleEdgeTop hm0)
        = p - 1 ∧ i.val.verts.card - 1 < m - 1)
    exact ⟨hq.symm, by omega⟩
  · rintro ⟨hr, hc⟩
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [h.1, Finset.card_empty] at hc; omega
    · rw [h.1, Finset.card_univ, Fintype.card_fin] at hc; omega

end SingleEdge

end Hypergraph
