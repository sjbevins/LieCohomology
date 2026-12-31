/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.Hypergraph.ConeKernel
public import LieCohomology.Hypergraph.ConstTerm
public import LieCohomology.Hypergraph.LowDegree
public import LieCohomology.Hypergraph.SliceComplex
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Hypergraph cohomology with a singleton edge (Aldi–Bevins 2024, §4)

Assembles `ConeKernel`, `ConstTerm`, `SliceComplex`, and `LowDegree` to prove the main
cohomological theorems of Aldi–Bevins (2024) (`arXiv:2212.13608`):

1. `constTermDataHyper`: instantiates `GradedSingletonData.ConstTermData` for a singleton edge
   `{v} ∈ G.edges` using `constProj`.
2. `hyperCohomologyEquivOfSingletonEdge`: over `[CharZero k]`, when `{v} ∈ G.edges`,
   `H^p(L(G)) ≃ₗ[k] Π_{μ' ∈ IncIdx G v p} H^{p - deg μ'}(L(G \ v))`.
3. **Theorem 16** (`hyperCohomology_finite`): over `[CharZero k]`, `H^p(L(G))` is
   finite-dimensional for every finite hypergraph `G` and every degree `p`.
4. **Example 22** (`hyperBetti_delete_isolated_singleton`): deleting an isolated `1`-edge
   preserves all `L_∞`-Betti numbers over `[CharZero k]`.
5. **Proposition 27** (`hyperBetti_one_of_no_singleton`, `hyperBetti_one_add_card_oneEdges`):
   `b_1(G) = |V|` without `1`-edges (any field), and in general over `[CharZero k]`,
   `b_1(G) + |E_1(G)| = |V(G)| + |{ e ∈ E_2(G) | ∃ w ∈ e, {w} ∈ E_1(G) }|`.
-/

@[expose] public section

universe u

namespace Hypergraph

open DaniMainkarHypergraph

section SingletonReduction

variable (k : Type u) [Field k] {V : Type u} [LinearOrder V] (G : SimpleHypergraph V) (v : V)

/-- `constProj` preserves the deleted subcomplex. -/
lemma constProj_mem_deletedSub {n : ℕ} {x : MCCochain k G n}
    (hx : x ∈ (hyperDeletedData k G v).deletedSub n) :
    constProj k G v n x ∈ (hyperDeletedData k G v).deletedSub n :=
  (mem_hyperDeletedSub_iff k G v).mpr fun m hm ↦
    (mem_hyperDeletedSub_iff k G v).mp hx m (support_constProj_subset k G v x hm)

/-- `lowerSingleton` preserves the deleted subcomplex. -/
lemma lowerSingleton_mem_deletedSub (hv : ({v} : Finset V) ∈ G.edges) {n : ℕ}
    {x : MCCochain k G n} (hx : x ∈ (hyperDeletedData k G v).deletedSub n) :
    lowerSingleton k G hv n x ∈ (hyperDeletedData k G v).deletedSub n :=
  (mem_hyperDeletedSub_iff k G v).mpr fun m hm ↦ by
    have hne : x (raiseIdx G hv m) ≠ 0 := by
      simpa [lowerSingleton_apply] using Finsupp.mem_support_iff.mp hm
    have hv' := (mem_hyperDeletedSub_iff k G v).mp hx (raiseIdx G hv m)
      (Finsupp.mem_support_iff.mpr hne)
    simpa [raiseIdx_verts] using hv'

/-- The constant-term projection data on `hyperSingletonData k G v hv`. -/
noncomputable def constTermDataHyper (hv : ({v} : Finset V) ∈ G.edges) :
    (hyperSingletonData k G v hv).ConstTermData where
  π n := (constProj k G v n).restrict fun _ hx ↦ constProj_mem_deletedSub k G v hx
  π_π _ x := Subtype.ext (constProj_constProj k G v x.val)
  π_φ _ x := Subtype.ext (constProj_mcMulSingletonEdge k G hv x.val)
  split n x :=
    ⟨⟨lowerSingleton k G hv n x.val, lowerSingleton_mem_deletedSub k G v hv x.property⟩,
      Subtype.ext (constProj_add_mulSingleton_lower k G hv x.val)⟩
  π_diff _ x := Subtype.ext (constProj_deletedDiff k G v x)
  π_conn _ x := Subtype.ext (constProj_connectingMap k G v _ (constProj_constProj k G v x.val))
  nil _ x := connectingMap_locallyNilpotent k G v x
  nilConst n := ⟨n + 1, fun x ↦
    connectingMap_pow_constProj k G v _ (constProj_constProj k G v x.val)⟩

/-- The constant-term subcomplex of `constTermDataHyper` coincides with `constSubHyper`. -/
lemma constSub_constTermDataHyper_eq (hv : ({v} : Finset V) ∈ G.edges) (n : ℕ) :
    (constTermDataHyper k G v hv).constSub n = constSubHyper k G v n := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (mem_constSubHyper_iff k G v).mpr fun m hm ↦
      monomialSing_eq_zero_of_mem_support_constProj k G v hm
  · intro hx
    refine ⟨x, Subtype.ext ?_⟩
    let y : MCCochain k G n := x.val
    change constProj k G v n y = y
    ext m
    rw [constProj_apply]
    split_ifs with h0
    · rfl
    · by_contra hne
      have hm : m ∈ x.val.support := Finsupp.mem_support_iff.mpr (Ne.symm hne)
      exact h0 ((mem_constSubHyper_iff k G v).mp hx m hm)

/-- Reduction of hypergraph cohomology along a singleton edge `{v} ∈ G.edges` over `[CharZero k]`
(Aldi–Bevins 2024, Lemma 13(2) + Example 15). -/
noncomputable def hyperCohomologyEquivOfSingletonEdge [Fintype V] [CharZero k]
    (hv : ({v} : Finset V) ∈ G.edges) (p : ℕ) :
    HyperCohomology k G p ≃ₗ[k]
      ((μ' : IncIdx G v p) →
        HyperCohomology k (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val)) :=
  let T := constTermDataHyper k G v hv
  let eSub : ∀ n, T.constSub n ≃ₗ[k] constSubHyper k G v n := fun n ↦
    LinearEquiv.ofEq _ _ (constSub_constTermDataHyper_eq k G v hv n)
  let hComm : ∀ n x, eSub (n + 1) (T.constDiff n x) = constDiffHyper k G v n (eSub n x) :=
    fun _ _ ↦ Subtype.ext rfl
  (T.totalCohomEquivConstCohom p).trans <|
    (GradedCohom.congr T.constDiff (constDiffHyper k G v) eSub hComm p).trans
      (constCohomEquivProd k G v p)

end SingletonReduction

section FiniteDimAndBetti

variable (k : Type u) [Field k]

/-- A finite simple hypergraph with no `1`-edges has all edges of cardinality at least `2`. -/
lemma two_le_card_of_no_singleton {V : Type u} (G : SimpleHypergraph V)
    (h : ¬∃ v : V, ({v} : Finset V) ∈ G.edges) : ∀ e ∈ G.edges, 2 ≤ e.card := by
  intro e he
  have hpos := (G.nonempty_of_mem e he).card_pos
  by_contra hlt
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (by omega : e.card = 1)
  exact h ⟨v, hv ▸ he⟩

/-- Cardinality strictly drops when deleting a vertex. -/
lemma card_subtype_ne_lt {V : Type u} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card { u : V // u ≠ v } < Fintype.card V := by
  have h := Fintype.card_subtype_compl (fun u : V ↦ u = v)
  have h1 : Fintype.card { u : V // u = v } = 1 := by simp
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hlt : Fintype.card { u : V // ¬u = v } < Fintype.card V := by omega
  exact hlt

/-- **Aldi–Bevins (2024), Theorem 16**: over `[CharZero k]`, `H^p(L(G))` is finite-dimensional
for every finite simple hypergraph `G` and every degree `p`. -/
theorem hyperCohomology_finite [CharZero k] {V : Type u} [Finite V] [LinearOrder V]
    (G : SimpleHypergraph V) (p : ℕ) : Module.Finite k (HyperCohomology k G p) := by
  have haux : ∀ n : ℕ, ∀ {W : Type u} [Fintype W] [LinearOrder W] (H : SimpleHypergraph W),
      Fintype.card W = n → ∀ q : ℕ, Module.Finite k (HyperCohomology k H q) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W _ _ H hcard q
      by_cases h1 : ∃ v : W, ({v} : Finset W) ∈ H.edges
      · obtain ⟨v, hv⟩ := h1
        have hlt : Fintype.card { u : W // u ≠ v } < n := hcard ▸ card_subtype_ne_lt v
        have : ∀ μ' : IncIdx H v q,
            Module.Finite k
              (HyperCohomology k (H.deleteVertex v) (q - incDegGe2 H v μ'.val.val)) :=
          fun μ' ↦ ih _ hlt (H.deleteVertex v) rfl _
        exact Module.Finite.equiv (hyperCohomologyEquivOfSingletonEdge k H v hv q).symm
      · exact moduleFinite_hyperCohomology_of_no_singleton k H
          (two_le_card_of_no_singleton H h1) q
  let := Fintype.ofFinite V
  exact haux (Fintype.card V) G rfl p

/-- Betti number recurrence along a singleton edge `{v} ∈ G.edges` over `[CharZero k]`. -/
lemma hyperBetti_of_singletonEdge [CharZero k] {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleHypergraph V) (v : V) (hv : ({v} : Finset V) ∈ G.edges) (p : ℕ) :
    hyperBetti k G p = ∑ μ' : IncIdx G v p,
      hyperBetti k (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val) := by
  unfold hyperBetti
  have : ∀ μ' : IncIdx G v p,
      Module.Finite k (HyperCohomology k (G.deleteVertex v) (p - incDegGe2 G v μ'.val.val)) :=
    fun μ' ↦ hyperCohomology_finite k (G.deleteVertex v) _
  rw [(hyperCohomologyEquivOfSingletonEdge k G v hv p).finrank_eq, Module.finrank_pi_fintype]

/-- **Aldi–Bevins (2024), Example 22**: deleting an isolated singleton edge preserves all
`L_∞`-Betti numbers over `[CharZero k]`. -/
theorem hyperBetti_delete_isolated_singleton [CharZero k] {V : Type u} [Finite V] [LinearOrder V]
    (G : SimpleHypergraph V) (v : V) (hv : ({v} : Finset V) ∈ G.edges)
    (hiso : ∀ e ∈ G.edges, v ∈ e → e = {v}) (p : ℕ) :
    hyperBetti k G p = hyperBetti k (G.deleteVertex v) p := by
  let := Fintype.ofFinite V
  rw [hyperBetti_of_singletonEdge k G v hv p]
  let μ₀ : IncIdx G v p := ⟨⟨0, fun _ _ ↦ Nat.zero_le 1⟩, by simp [incDegGe2]⟩
  have huniq : ∀ μ' : IncIdx G v p, μ' = μ₀ := fun μ' ↦ by
    apply Subtype.ext; apply Subtype.ext; ext eV
    have hEq := hiso eV.val.val eV.val.property eV.property.1
    have h2 := eV.property.2
    rw [hEq, Finset.card_singleton] at h2
    omega
  rw [Finset.sum_eq_single μ₀]
  · simp [μ₀, incDegGe2]
  · intro μ' _ hne; exact absurd (huniq μ') hne
  · intro h; exact absurd (Finset.mem_univ μ₀) h

/-- **Aldi–Bevins (2024), Proposition 27 (no singleton edges)**: over every field `k`, if `G` has
no `1`-edges then `b_1(G) = |V|`. -/
theorem hyperBetti_one_of_no_singleton {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleHypergraph V) (hno1 : ∀ e ∈ G.edges, 2 ≤ e.card) :
    hyperBetti k G 1 = Fintype.card V := by
  simpa [Nat.choose_one_right] using
    hyperBetti_of_lt_minEdgeCard k G (by omega : 2 ≤ 2) hno1 (by omega : 1 < 2)

/-- Helper: classify `μ' : IncIdx G v 1` as `0` or a single incident `2`-edge. -/
private lemma incIdx_one_cases {V : Type u} [LinearOrder V] (G : SimpleHypergraph V) (v : V)
    (μ' : IncIdx G v 1) :
    μ'.val.val = 0 ∨
      ∃ eV : IncEdgeGe2 G v, eV.val.val.card = 2 ∧ μ'.val.val = Finsupp.single eV 1 := by
  by_cases h0 : μ'.val.val = 0
  · exact Or.inl h0
  · right
    have hne : μ'.val.val.support.Nonempty := Finsupp.support_nonempty_iff.mpr h0
    obtain ⟨eV, heV⟩ := hne
    have hpos : 1 ≤ μ'.val.val eV := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp heV)
    have hcard : 2 ≤ eV.val.val.card := eV.property.2
    have hdeg := μ'.property
    have hterm : μ'.val.val eV * (eV.val.val.card - 1) ≤ incDegGe2 G v μ'.val.val := by
      unfold incDegGe2 Finsupp.sum
      exact Finset.single_le_sum (f := fun x ↦ μ'.val.val x * (x.val.val.card - 1))
        (fun _ _ ↦ Nat.zero_le _) heV
    have hval1 : μ'.val.val eV = 1 := by
      have hge : μ'.val.val eV ≤ μ'.val.val eV * (eV.val.val.card - 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hcard2 : eV.val.val.card = 2 := by
      rw [hval1, one_mul] at hterm; omega
    refine ⟨eV, hcard2, ?_⟩
    ext e'
    by_cases hEq : e' = eV
    · subst hEq; simp [hval1]
    · rw [Finsupp.single_eq_of_ne hEq]
      by_contra hne'
      have he' : e' ∈ μ'.val.val.support := Finsupp.mem_support_iff.mpr hne'
      have hpos' : 1 ≤ μ'.val.val e' := Nat.pos_of_ne_zero hne'
      have hc' : 1 ≤ e'.val.val.card - 1 := by have := e'.property.2; omega
      have hpair : μ'.val.val eV * (eV.val.val.card - 1) +
          μ'.val.val e' * (e'.val.val.card - 1) ≤ incDegGe2 G v μ'.val.val := by
        unfold incDegGe2 Finsupp.sum
        have hsub : ({eV, e'} : Finset (IncEdgeGe2 G v)) ⊆ μ'.val.val.support := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hle := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun x ↦ μ'.val.val x * (x.val.val.card - 1)) hsub (fun _ _ _ ↦ Nat.zero_le _)
        rwa [Finset.sum_pair (Ne.symm hEq)] at hle
      rw [hval1, hcard2, one_mul] at hpair
      have hge : 1 ≤ μ'.val.val e' * (e'.val.val.card - 1) :=
        Nat.mul_pos hpos' hc'
      omega

/-- Degree-1 recurrence along a singleton edge `{v} ∈ G.edges`:
`b_1(G) = b_1(G \ v) + |{ e ∈ E_2(G) | v ∈ e }|`. -/
private lemma hyperBetti_one_of_singletonEdge [CharZero k] {V : Type u} [Finite V]
    [LinearOrder V] (G : SimpleHypergraph V) (v : V) (hv : ({v} : Finset V) ∈ G.edges) :
    hyperBetti k G 1 =
      hyperBetti k (G.deleteVertex v) 1 +
        open scoped Classical in ((G.edgesOfCard 2).filter (v ∈ ·)).card := by
  classical
  let := Fintype.ofFinite V
  rw [hyperBetti_of_singletonEdge k G v hv 1]
  let μ₀ : IncIdx G v 1 := ⟨⟨0, fun _ _ ↦ Nat.zero_le 1⟩, by simp [incDegGe2]⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ₀)]
  have hzero : hyperBetti k (G.deleteVertex v) (1 - incDegGe2 G v μ₀.val.val) =
      hyperBetti k (G.deleteVertex v) 1 := by simp [μ₀, incDegGe2]
  rw [hzero]
  congr 1
  have hrest : ∀ μ' ∈ Finset.univ.erase μ₀,
      hyperBetti k (G.deleteVertex v) (1 - incDegGe2 G v μ'.val.val) = 1 := fun μ' hμ' ↦ by
    rcases incIdx_one_cases G v μ' with h0 | ⟨eV, hcard2, hEq⟩
    · exact absurd (Subtype.ext (Subtype.ext h0)) (Finset.ne_of_mem_erase hμ')
    · have hdeg1 : incDegGe2 G v μ'.val.val = 1 := by
        simp [incDegGe2, hEq, hcard2]
      rw [hdeg1, Nat.sub_self]
      exact hyperBetti_zero k (G.deleteVertex v)
  rw [Finset.sum_congr rfl hrest, Finset.sum_const, smul_eq_mul, mul_one]
  symm
  let eSet := (G.edgesOfCard 2).filter (v ∈ ·)
  let mkIdx : ∀ e ∈ eSet, IncIdx G v 1 := fun e he ↦
    let h := Finset.mem_filter.mp he
    let h' := Finset.mem_filter.mp h.1
    let eV : IncEdgeGe2 G v := ⟨⟨e, h'.1⟩, h.2, h'.2.ge⟩
    ⟨⟨Finsupp.single eV 1, fun x _ ↦ by
      by_cases hx : x = eV
      · subst hx; simp
      · simp [Finsupp.single_eq_of_ne hx]⟩, by simp [incDegGe2, eV, h'.2]⟩
  refine Finset.card_bij mkIdx ?_ ?_ ?_
  · intro e he
    refine Finset.mem_erase.mpr ⟨fun hEq ↦ ?_, Finset.mem_univ _⟩
    have h' := Finset.mem_filter.mp (Finset.mem_filter.mp he).1
    let eV : IncEdgeGe2 G v := ⟨⟨e, h'.1⟩, (Finset.mem_filter.mp he).2, h'.2.ge⟩
    have h1 := congrArg (fun z : IncIdx G v 1 ↦ z.val.val eV) hEq
    simp [mkIdx, μ₀, eV] at h1
  · intro e₁ h₁ e₂ h₂ hEq
    have h₁' := Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1
    have h₂' := Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1
    let eV₁ : IncEdgeGe2 G v :=
      ⟨⟨e₁, h₁'.1⟩, (Finset.mem_filter.mp h₁).2, h₁'.2.ge⟩
    let eV₂ : IncEdgeGe2 G v :=
      ⟨⟨e₂, h₂'.1⟩, (Finset.mem_filter.mp h₂).2, h₂'.2.ge⟩
    have hval := congrArg (fun z : IncIdx G v 1 ↦ z.val.val eV₁) hEq
    have hs : Finsupp.single eV₁ 1 eV₁ = Finsupp.single eV₂ 1 eV₁ := hval
    by_contra hne
    have hneV : eV₁ ≠ eV₂ := fun h ↦ hne (congrArg (fun x : IncEdgeGe2 G v ↦ x.val.val) h)
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hneV] at hs
    exact one_ne_zero hs
  · intro μ' hμ'
    have hne : μ'.val.val ≠ 0 := fun h ↦
      Finset.ne_of_mem_erase hμ' (Subtype.ext (Subtype.ext h))
    obtain ⟨eV, hcard2, hEq⟩ := (incIdx_one_cases G v μ').resolve_left hne
    have hmem : eV.val.val ∈ eSet :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨eV.val.property, hcard2⟩, eV.property.1⟩
    exact ⟨eV.val.val, hmem, Subtype.ext (Subtype.ext (by simpa [mkIdx] using hEq.symm))⟩

/-- Edge-count identity under deleting a vertex carrying a `1`-edge:
`|E_1(G)| = |E_1(G \ v)| + 1`. -/
private lemma card_edgesOfCard_one_eq_succ {V : Type u} (G : SimpleHypergraph V)
    (v : V) (hv : ({v} : Finset V) ∈ G.edges) :
    (G.edgesOfCard 1).card = ((G.deleteVertex v).edgesOfCard 1).card + 1 := by
  classical
  have hmemS : ({v} : Finset V) ∈ G.edgesOfCard 1 := by
    simp [SimpleHypergraph.edgesOfCard, hv]
  rw [← Finset.card_erase_add_one hmemS]
  congr 1
  symm
  refine Finset.card_bij (fun e' _ ↦ e'.map ⟨Subtype.val, Subtype.val_injective⟩) ?_ ?_ ?_
  · intro e' he'
    simp only [SimpleHypergraph.edgesOfCard, Finset.mem_filter] at he'
    have hnv : v ∉ e'.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro x _ hx; exact x.property hx
    refine Finset.mem_erase.mpr ⟨fun hEq ↦ hnv (by rw [hEq]; simp), ?_⟩
    simp only [SimpleHypergraph.edgesOfCard, Finset.mem_filter, Finset.card_map]
    exact ⟨(SimpleHypergraph.mem_deleteVertex_edges_iff G v e').mp he'.1, he'.2⟩
  · intro a _ b _ hEq; ext x
    have := congrArg (x.val ∈ ·) hEq
    simpa using this
  · intro e he
    obtain ⟨hne, he'⟩ := Finset.mem_erase.mp he
    simp only [SimpleHypergraph.edgesOfCard, Finset.mem_filter] at he'
    have hnv : v ∉ e := fun hve ↦ by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp he'.2
      have : a = v := by rw [ha] at hve; exact (Finset.mem_singleton.mp hve).symm
      exact hne (this ▸ ha)
    let e' : Finset { u : V // u ≠ v } :=
      e.preimage Subtype.val Subtype.val_injective.injOn
    have hmap : e'.map ⟨Subtype.val, Subtype.val_injective⟩ = e := by
      ext u; simp only [e', Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨x, hx, hxu⟩ ↦ hxu ▸ hx,
        fun hu ↦ ⟨⟨u, fun h ↦ hnv (h ▸ hu)⟩, hu, rfl⟩⟩
    refine ⟨e', ?_, hmap⟩
    simp only [SimpleHypergraph.edgesOfCard, Finset.mem_filter]
    refine ⟨(SimpleHypergraph.mem_deleteVertex_edges_iff G v e').mpr (hmap.symm ▸ he'.1), ?_⟩
    have := congrArg Finset.card hmap
    simpa using this.trans he'.2

open scoped Classical in
/-- Split of `2`-edges touching a `1`-edge under deleting a vertex `v` with `{v} ∈ G.edges`. -/
private lemma card_twoEdges_touch_singleton_eq {V : Type u} (G : SimpleHypergraph V)
    (v : V) (hv : ({v} : Finset V) ∈ G.edges) :
    ((G.edgesOfCard 2).filter fun e ↦ ∃ w ∈ e, ({w} : Finset V) ∈ G.edges).card =
      ((G.edgesOfCard 2).filter (v ∈ ·)).card +
        (((G.deleteVertex v).edgesOfCard 2).filter fun e' ↦
          ∃ w' ∈ e', ({w'} : Finset { u : V // u ≠ v }) ∈
            (G.deleteVertex v).edges).card := by
  classical
  let A := (G.edgesOfCard 2).filter fun e ↦ ∃ w ∈ e, ({w} : Finset V) ∈ G.edges
  let B := (G.edgesOfCard 2).filter (v ∈ ·)
  let C := (G.edgesOfCard 2).filter fun e ↦ v ∉ e ∧ ∃ w ∈ e, ({w} : Finset V) ∈ G.edges
  have hEq : A = B ∪ C := by
    ext e; simp only [A, B, C, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨he, hw⟩
      by_cases hve : v ∈ e
      · exact Or.inl ⟨he, hve⟩
      · exact Or.inr ⟨he, hve, hw⟩
    · rintro (⟨he, hve⟩ | ⟨he, _, hw⟩)
      · exact ⟨he, v, hve, hv⟩
      · exact ⟨he, hw⟩
  have hdisj : Disjoint B C := Finset.disjoint_left.mpr fun e hB hC ↦
    (Finset.mem_filter.mp hC).2.1 (Finset.mem_filter.mp hB).2
  change A.card = B.card + _
  rw [hEq, Finset.card_union_of_disjoint hdisj]
  congr 1
  refine Finset.card_bij (fun e _ ↦ e.preimage Subtype.val Subtype.val_injective.injOn) ?_ ?_ ?_
  · intro e he
    simp only [C, SimpleHypergraph.edgesOfCard, Finset.mem_filter] at he ⊢
    obtain ⟨⟨heG, hcard⟩, hnv, w, hwe, hws⟩ := he
    have hmap : (e.preimage (Subtype.val : { u : V // u ≠ v } → V)
          Subtype.val_injective.injOn).map ⟨Subtype.val, Subtype.val_injective⟩ = e := by
      ext u; simp only [Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨x, hx, hxu⟩ ↦ hxu ▸ hx,
        fun hu ↦ ⟨⟨u, fun h ↦ hnv (h ▸ hu)⟩, hu, rfl⟩⟩
    have hwv : w ≠ v := fun h ↦ hnv (h ▸ hwe)
    refine ⟨⟨(SimpleHypergraph.mem_deleteVertex_edges_iff G v _).mpr (hmap.symm ▸ heG), ?_⟩,
      ⟨⟨w, hwv⟩, by simpa using hwe, ?_⟩⟩
    · have := congrArg Finset.card hmap
      simpa using this.trans hcard
    · rw [SimpleHypergraph.mem_deleteVertex_edges_iff]
      simpa using hws
  · intro a ha b hb hEq
    have hna : v ∉ a := (Finset.mem_filter.mp ha).2.1
    have hnb : v ∉ b := (Finset.mem_filter.mp hb).2.1
    ext u; by_cases huv : u = v
    · subst huv; simp [hna, hnb]
    · have := congrArg (⟨u, huv⟩ ∈ ·) hEq
      simpa using this
  · intro e' he'
    simp only [C, SimpleHypergraph.edgesOfCard, Finset.mem_filter] at he' ⊢
    obtain ⟨⟨heG', hcard'⟩, w', hw', hws'⟩ := he'
    let e := e'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hnv : v ∉ e := by
      simp only [e, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro x _ hx; exact x.property hx
    refine ⟨e, ⟨⟨(SimpleHypergraph.mem_deleteVertex_edges_iff G v e').mp heG',
      by simpa [e] using hcard'⟩, hnv, w'.val, Finset.mem_map.mpr ⟨w', hw', rfl⟩,
      by simpa using (SimpleHypergraph.mem_deleteVertex_edges_iff G v {w'}).mp hws'⟩, ?_⟩
    ext x; simp [e]

open scoped Classical in
/-- **Aldi–Bevins (2024), Proposition 27**: over `[CharZero k]`, for every finite simple
hypergraph `G`, `b_1(G) + |E_1(G)| = |V(G)| + |{ e ∈ E_2(G) | ∃ w ∈ e, {w} ∈ E_1(G) }|`. -/
theorem hyperBetti_one_add_card_oneEdges [CharZero k] {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleHypergraph V) :
    hyperBetti k G 1 + (G.edgesOfCard 1).card =
      Fintype.card V +
        ((G.edgesOfCard 2).filter fun e ↦ ∃ w ∈ e, ({w} : Finset V) ∈ G.edges).card := by
  have haux : ∀ n : ℕ, ∀ {W : Type u} [Fintype W] [LinearOrder W] (H : SimpleHypergraph W),
      Fintype.card W = n →
      hyperBetti k H 1 + (H.edgesOfCard 1).card =
        Fintype.card W +
          ((H.edgesOfCard 2).filter fun e ↦ ∃ w ∈ e, ({w} : Finset W) ∈ H.edges).card := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W _ _ H hcard
      by_cases h1 : ∃ v : W, ({v} : Finset W) ∈ H.edges
      · obtain ⟨v, hv⟩ := h1
        have hlt : Fintype.card { u : W // u ≠ v } < n := hcard ▸ card_subtype_ne_lt v
        have hIH := ih _ hlt (H.deleteVertex v) rfl
        have hb1 := hyperBetti_one_of_singletonEdge k H v hv
        have he1 := card_edgesOfCard_one_eq_succ H v hv
        have he2 := card_twoEdges_touch_singleton_eq H v hv
        have hV : Fintype.card W = Fintype.card { u : W // u ≠ v } + 1 := by
          have := Fintype.card_subtype_compl (fun u : W ↦ u = v)
          have h1v : Fintype.card { u : W // u = v } = 1 := by simp
          have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨v⟩
          change Fintype.card W = Fintype.card { u : W // ¬u = v } + 1
          omega
        have hstep :
            hyperBetti k H 1 + (H.edgesOfCard 1).card =
              (hyperBetti k (H.deleteVertex v) 1 + ((H.deleteVertex v).edgesOfCard 1).card) +
                ((H.edgesOfCard 2).filter (v ∈ ·)).card + 1 := by
          rw [hb1, he1]; ring
        have hfin :
            hyperBetti k H 1 + (H.edgesOfCard 1).card =
              Fintype.card W +
                (Finset.filter (v ∈ ·) (H.edgesOfCard 2)).card +
                  (Finset.filter (fun e' ↦ ∃ w' ∈ e', ({w'} : Finset { u : W // u ≠ v }) ∈
                    (H.deleteVertex v).edges) ((H.deleteVertex v).edgesOfCard 2)).card := by
          rw [hstep, hIH, hV]
          convert (show
              Fintype.card { u : W // u ≠ v } +
                (Finset.filter (fun e' ↦ ∃ w' ∈ e', ({w'} : Finset { u : W // u ≠ v }) ∈
                  (H.deleteVertex v).edges) ((H.deleteVertex v).edgesOfCard 2)).card +
                (Finset.filter (v ∈ ·) (H.edgesOfCard 2)).card + 1 =
              Fintype.card { u : W // u ≠ v } + 1 +
                (Finset.filter (v ∈ ·) (H.edgesOfCard 2)).card +
                (Finset.filter (fun e' ↦ ∃ w' ∈ e', ({w'} : Finset { u : W // u ≠ v }) ∈
                  (H.deleteVertex v).edges) ((H.deleteVertex v).edgesOfCard 2)).card by ring)
        rw [hfin, add_assoc]
        convert congrArg (Fintype.card W + ·) he2.symm
      · have hno1 := two_le_card_of_no_singleton H h1
        have hb1 := hyperBetti_one_of_no_singleton k H hno1
        have hE1 : H.edgesOfCard 1 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
          simp only [SimpleHypergraph.edgesOfCard, Finset.mem_filter] at he
          have := hno1 e he.1; omega
        have hE2 : (H.edgesOfCard 2).filter
            (fun e ↦ ∃ w ∈ e, ({w} : Finset W) ∈ H.edges) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
            obtain ⟨_, w, _, hws⟩ := Finset.mem_filter.mp he
            exact h1 ⟨w, hws⟩
        simp [hb1, hE1, hE2]
  exact haux (Fintype.card V) G rfl

end FiniteDimAndBetti

end Hypergraph
