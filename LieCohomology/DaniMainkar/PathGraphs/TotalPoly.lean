/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.PathGraphs.EssPoly
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Nat.Fib.Basic

/-!
# Total Poincaré polynomials, unimodality, and diameter bound for path graphs

Proves the remaining results of `arXiv:2611.17014v2`, Sections 5–6:
* `DaniMainkar.pathPoincarePoly_convolution` (Lemma 5.2)
* `DaniMainkar.pathPoincarePoly_rec` (Lemma 5.3)
* `DaniMainkar.pathPoincarePoly_explicit` (Theorem 5.4)
* `DaniMainkar.pathBetti_unimodal` (Proposition 5.6)
* `DaniMainkar.pathTotalBetti_eq_fib` (Theorem 6.1)
* `DaniMainkar.totalBetti_ge_diam_fib` (Corollary 6.3)
-/

@[expose] public section

namespace DaniMainkar

/-! ### Helper lemmas for Poincaré polynomials and graph isomorphisms -/

private lemma coeff_poincarePoly (k : Type) [Field k] {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ) :
    (poincarePoly k G).coeff p = bettiNumber k G p := by
  rw [poincarePoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hp : p < Fintype.card V + Fintype.card (OrderedEdge G) + 1
  · rw [Finset.sum_eq_single p (fun q _ hq ↦ by simp [hq])
      (fun h ↦ absurd (Finset.mem_range.mpr hp) h)]
    simp
  · rw [bettiNumber_eq_zero_of_lt k G (by omega)]
    exact Finset.sum_eq_zero fun q hq ↦ by
      have hne : q ≠ p := ne_of_lt (by rw [Finset.mem_range] at hq; omega)
      simp [hne]

/-- Graph isomorphisms preserve `essentialPoincarePoly`. -/
lemma essentialPoincarePoly_congr (k : Type) [Field k]
    {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] [LinearOrder V₁] [LinearOrder V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (φ : G₁ ≃g G₂) :
    essentialPoincarePoly k G₁ = essentialPoincarePoly k G₂ := by
  ext p
  rw [coeff_essentialPoincarePoly, coeff_essentialPoincarePoly]
  exact essentialBetti_congr G₁ G₂ φ p

/-- Graph isomorphisms preserve `bettiNumber`. -/
lemma bettiNumber_congr (k : Type) [Field k]
    {V₁ V₂ : Type} [Finite V₁] [Finite V₂] [LinearOrder V₁] [LinearOrder V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (φ : G₁ ≃g G₂) (p : ℕ) :
    bettiNumber k G₁ p = bettiNumber k G₂ p := by
  have := Fintype.ofFinite V₁; have := Fintype.ofFinite V₂
  rw [bettiNumber_eq_sum_essential k G₁ p, bettiNumber_eq_sum_essential k G₂ p]
  let e : Finset V₁ ≃ Finset V₂ :=
    { toFun := fun S ↦ S.map φ.toEquiv.toEmbedding
      invFun := fun T ↦ T.map φ.symm.toEquiv.toEmbedding
      left_inv := fun S ↦ by
        ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ ((φ.symm_apply_apply z).symm.trans h) ▸ hz,
          fun hx ↦ ⟨φ x, ⟨x, hx, rfl⟩, φ.symm_apply_apply x⟩⟩
      right_inv := fun T ↦ by
        ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ ((φ.apply_symm_apply z).symm.trans h) ▸ hz,
          fun hx ↦ ⟨φ.symm x, ⟨x, hx, rfl⟩, φ.apply_symm_apply x⟩⟩ }
  refine Fintype.sum_equiv e _ _ fun S ↦ essentialBetti_congr (G₁.induce (S : Set V₁))
    (G₂.induce ((e S) : Set V₂))
    { toFun := fun ⟨v, hv⟩ ↦ ⟨φ v, by
        rw [Finset.mem_coe]; exact Finset.mem_map.mpr ⟨v, hv, rfl⟩⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨φ.symm w, by
        have ⟨v, hv, hvw⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hw)
        simpa [← hvw] using hv⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (φ.symm_apply_apply v)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (φ.apply_symm_apply w)
      map_rel_iff' := fun {a b} ↦ φ.map_rel_iff' } p

/-- Graph isomorphisms preserve `poincarePoly`. -/
lemma poincarePoly_congr (k : Type) [Field k]
    {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] [LinearOrder V₁] [LinearOrder V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (φ : G₁ ≃g G₂) :
    poincarePoly k G₁ = poincarePoly k G₂ := by
  ext p
  rw [coeff_poincarePoly, coeff_poincarePoly]
  exact bettiNumber_congr k G₁ G₂ φ p

private lemma poincarePoly_pathGraph_zero (k : Type) [Field k] :
    poincarePoly k (SimpleGraph.pathGraph 0) = 1 := by
  rw [poincarePoly_eq_sum_essential]
  have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
    ext S; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Finset.eq_empty_of_isEmpty S
  rw [huniv, Finset.sum_singleton,
    essentialPoincarePoly_congr k _ (SimpleGraph.pathGraph 0)
      { toFun := fun ⟨x, _⟩ ↦ x, invFun := fun x ↦ x.elim0
        left_inv := fun ⟨x, _⟩ ↦ x.elim0, right_inv := fun x ↦ x.elim0
        map_rel_iff' := fun {a _} ↦ (Finset.notMem_empty _ a.property).elim },
    essentialPoincarePoly_pathGraph_eq_rec k 0, pathEssPolyRec]

private lemma poincarePoly_pathGraph_one (k : Type) [Field k] :
    poincarePoly k (SimpleGraph.pathGraph 1) = 1 + Polynomial.X := by
  rw [poincarePoly_eq_sum_essential]
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by
    ext S; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h : (0 : Fin 1) ∈ S
    · right; ext x; fin_cases x; simp [h]
    · left; ext x; fin_cases x; simp [h]
  rw [huniv, Finset.sum_pair (by decide : (∅ : Finset (Fin 1)) ≠ {0})]
  have h0 : essentialPoincarePoly k
        ((SimpleGraph.pathGraph 1).induce ((∅ : Finset (Fin 1)) : Set _)) =
      essentialPoincarePoly k (SimpleGraph.pathGraph 0) :=
    essentialPoincarePoly_congr k _ _
      { toFun := fun ⟨_, hx⟩ ↦ (Finset.notMem_empty _ hx).elim, invFun := fun x ↦ x.elim0
        left_inv := fun ⟨_, hx⟩ ↦ (Finset.notMem_empty _ hx).elim, right_inv := fun x ↦ x.elim0
        map_rel_iff' := fun {a _} ↦ (Finset.notMem_empty _ a.property).elim }
  have h1 : essentialPoincarePoly k
        ((SimpleGraph.pathGraph 1).induce (({0} : Finset (Fin 1)) : Set _))
      = essentialPoincarePoly k (SimpleGraph.pathGraph 1) :=
    essentialPoincarePoly_congr k _ _
      { toFun := fun ⟨x, _⟩ ↦ x, invFun := fun x ↦ ⟨x, by fin_cases x; simp⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  rw [h0, h1, essentialPoincarePoly_pathGraph_eq_rec k 0,
    essentialPoincarePoly_pathGraph_eq_rec k 1, pathEssPolyRec, pathEssPolyRec]

/-! ### Lemma 5.2 — Convolution recurrence -/

private def pathGraph_split_iso {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (T : Finset (Fin (n - j))) :
    let S : Finset (Fin n) :=
      T.map ⟨fun i ↦ ⟨i.val, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ ∪
      Finset.univ.filter fun x : Fin n ↦ n - j < x.val
    (SimpleGraph.pathGraph n).induce (S : Set (Fin n)) ≃g
      sumGraph ((SimpleGraph.pathGraph (n - j)).induce (T : Set (Fin (n - j))))
        (SimpleGraph.pathGraph (j - 1)) := by
  intro S
  have hmem_hi : ∀ x ∈ S, ¬(x.val < n - j) → n - j < x.val := fun x hx hge ↦ by
    rw [Finset.mem_union] at hx
    rcases hx with hT | hhi
    · obtain ⟨i, _, hiv⟩ := Finset.mem_map.mp hT
      have := congrArg Fin.val hiv; change i.val = x.val at this; omega
    · exact (Finset.mem_filter.mp hhi).2
  let f : S → (T : Set (Fin (n - j))) ⊕ₗ Fin (j - 1) := fun ⟨x, hx⟩ ↦
    if hlt : x.val < n - j then
      toLex (Sum.inl ⟨⟨x.val, hlt⟩, by
        rw [Finset.mem_coe]
        rw [Finset.mem_union] at hx
        rcases hx with hT | hhi
        · obtain ⟨i, hi, hiv⟩ := Finset.mem_map.mp hT
          have heq : (⟨x.val, hlt⟩ : Fin (n - j)) = i :=
            Fin.ext (congrArg Fin.val hiv).symm
          exact heq ▸ hi
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hhi; omega⟩)
    else
      have hhi := hmem_hi x hx hlt
      toLex (Sum.inr ⟨x.val - (n - j + 1), by omega⟩)
  let g : (T : Set (Fin (n - j))) ⊕ₗ Fin (j - 1) → S := fun y ↦
    match ofLex y with
    | Sum.inl ⟨i, hi⟩ =>
      ⟨⟨i.val, by omega⟩, by
        rw [Finset.mem_union]; left
        exact Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩
    | Sum.inr r =>
      ⟨⟨n - j + 1 + r.val, by have := r.isLt; omega⟩, by
        rw [Finset.mem_union]; right
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
  refine
    { toFun := f
      invFun := g
      left_inv := fun ⟨x, hx⟩ ↦ by
        dsimp only [f, g]
        split_ifs with hlt
        · rfl
        · apply Subtype.ext; apply Fin.ext
          have hhi := hmem_hi x hx hlt
          change n - j + 1 + (x.val - (n - j + 1)) = x.val; omega
      right_inv := fun y ↦ by
        dsimp only [f, g]
        cases hy : ofLex y with
        | inl i =>
          have hlt : i.val.val < n - j := i.val.isLt
          have : toLex (Sum.inl i) = y := by rw [← hy, toLex_ofLex]
          simp [hlt, this]
        | inr r =>
          have hge : ¬(n - j + 1 + r.val < n - j) := by omega
          have : toLex (Sum.inr r) = y := by rw [← hy, toLex_ofLex]
          simp only [hge, ↓reduceDIte, ← this]
          congr 1; congr 1; apply Fin.ext; dsimp; omega
      map_rel_iff' := fun {a b} ↦ by
        rcases a with ⟨a, haS⟩; rcases b with ⟨b, hbS⟩
        change (sumGraph _ _).Adj (f ⟨a, haS⟩) (f ⟨b, hbS⟩) ↔ (SimpleGraph.pathGraph n).Adj a b
        dsimp only [sumGraph, SimpleGraph.comap_adj, f]
        by_cases ha : a.val < n - j <;> by_cases hb : b.val < n - j
        · simp [ha, hb, SimpleGraph.sum, SimpleGraph.pathGraph_adj]
        · have hb' := hmem_hi b hbS hb
          simp only [ha, hb, ↓reduceDIte, SimpleGraph.sum, SimpleGraph.comap_adj, ofLex_toLex,
            SimpleGraph.pathGraph_adj]
          exact ⟨fun h ↦ (Bool.false_ne_true h).elim, fun h ↦ by omega⟩
        · have ha' := hmem_hi a haS ha
          simp only [ha, hb, ↓reduceDIte, SimpleGraph.sum, SimpleGraph.comap_adj, ofLex_toLex,
            SimpleGraph.pathGraph_adj]
          exact ⟨fun h ↦ (Bool.false_ne_true h).elim, fun h ↦ by omega⟩
        · have ha' := hmem_hi a haS ha
          have hb' := hmem_hi b hbS hb
          simp only [ha, hb, ↓reduceDIte, SimpleGraph.sum, SimpleGraph.pathGraph_adj]
          constructor <;> (rintro (h | h) <;> [left; right] <;> dsimp at h ⊢ <;> omega) }

private lemma pathPoincarePoly_convolution_all (k : Type) [Field k] (n : ℕ) (hn : 1 ≤ n) :
    poincarePoly k (SimpleGraph.pathGraph n) =
      essentialPoincarePoly k (SimpleGraph.pathGraph n) +
      ∑ j ∈ Finset.Icc 1 n,
        essentialPoincarePoly k (SimpleGraph.pathGraph (n - j)) *
          poincarePoly k (SimpleGraph.pathGraph (j - 1)) := by
  rw [poincarePoly_eq_sum_essential]
  have huniv_eq : ∑ S : Finset (Fin n),
        essentialPoincarePoly k ((SimpleGraph.pathGraph n).induce (S : Set (Fin n))) =
      essentialPoincarePoly k (SimpleGraph.pathGraph n) +
      ∑ S ∈ (Finset.univ.erase (Finset.univ : Finset (Fin n))),
        essentialPoincarePoly k ((SimpleGraph.pathGraph n).induce (S : Set (Fin n))) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Finset.univ : Finset (Fin n)))]
    congr 1
    exact essentialPoincarePoly_congr k _ _
      { toFun := fun ⟨x, _⟩ ↦ x
        invFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
  rw [huniv_eq]; congr 1
  -- Partition `S ≠ univ` by largest missing vertex `m = n - j` (`j ∈ Icc 1 n`).
  let mkS (j : ℕ) (hj : j ∈ Finset.Icc 1 n) (T : Finset (Fin (n - j))) : Finset (Fin n) :=
    T.map ⟨fun i ↦ ⟨i.val, by have := (Finset.mem_Icc.mp hj).1; omega⟩,
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ ∪
    Finset.univ.filter fun x : Fin n ↦ n - j < x.val
  let P (j : ℕ) : Finset (Finset (Fin n)) :=
    (Finset.univ.erase (Finset.univ : Finset (Fin n))).filter fun S ↦
      (∀ x : Fin n, x.val = n - j → x ∉ S) ∧ ∀ x : Fin n, n - j < x.val → x ∈ S
  have hpart : ∀ j₁ ∈ Finset.Icc 1 n, ∀ j₂ ∈ Finset.Icc 1 n, j₁ ≠ j₂ →
      Disjoint (P j₁) (P j₂) := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Finset.disjoint_left]
    intro S h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    have h1m := Finset.mem_Icc.mp hj₁; have h2m := Finset.mem_Icc.mp hj₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h1'.1 ⟨n - j₁, by omega⟩ rfl (h2'.2 ⟨n - j₁, by omega⟩ (by dsimp; omega))
    · exact h2'.1 ⟨n - j₂, by omega⟩ rfl (h1'.2 ⟨n - j₂, by omega⟩ (by dsimp; omega))
  have hcover : (Finset.univ.erase (Finset.univ : Finset (Fin n))) =
      (Finset.Icc 1 n).biUnion P := by
    ext S; constructor
    · intro hS
      have hne : S ≠ Finset.univ := (Finset.mem_erase.mp hS).1
      have hcomp_ne : (Sᶜ : Finset (Fin n)).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        refine hne (Finset.eq_univ_iff_forall.mpr fun x ↦ ?_)
        by_contra hnx
        have : x ∈ (Sᶜ : Finset (Fin n)) := Finset.mem_compl.mpr hnx
        rw [h] at this; exact Finset.notMem_empty x this
      let m : Fin n := Sᶜ.max' hcomp_ne
      have hm_not : m ∉ S := Finset.mem_compl.mp (Finset.max'_mem Sᶜ hcomp_ne)
      have hm_max : ∀ x : Fin n, m.val < x.val → x ∈ S := fun x hx ↦ by
        by_contra hnx
        have := Finset.le_max' Sᶜ x (Finset.mem_compl.mpr hnx)
        exact not_lt_of_ge this hx
      let j := n - m.val
      have hj : j ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hS,
        fun x hx ↦ by
          have : x = m := Fin.ext (by dsimp [j] at hx; omega)
          exact this ▸ hm_not,
        fun x hx ↦ hm_max x (by dsimp [j] at hx; omega)⟩⟩
    · intro h; obtain ⟨_, _, hS⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_filter.mp hS).1
  rw [hcover, Finset.sum_biUnion hpart]
  have hsum_j : ∀ j ∈ Finset.Icc 1 n,
      ∑ S ∈ P j, essentialPoincarePoly k ((SimpleGraph.pathGraph n).induce (S : Set (Fin n))) =
        poincarePoly k (SimpleGraph.pathGraph (n - j)) *
          essentialPoincarePoly k (SimpleGraph.pathGraph (j - 1)) := by
    intro j hj
    have hjm := Finset.mem_Icc.mp hj
    have hbij : P j = Finset.univ.image (mkS j hj) := by
      ext S; constructor
      · intro hS
        have ⟨hm_not, hm_max⟩ := (Finset.mem_filter.mp hS).2
        let T : Finset (Fin (n - j)) :=
          Finset.univ.filter fun i ↦ (⟨i.val, by omega⟩ : Fin n) ∈ S
        refine Finset.mem_image.mpr ⟨T, Finset.mem_univ T, ?_⟩
        ext x; simp only [mkS, Finset.mem_union, Finset.mem_map,
          Finset.mem_filter, Finset.mem_univ, true_and, T]
        constructor
        · rintro (⟨i, hi, rfl⟩ | hhi)
          · exact hi
          · exact hm_max x hhi
        · intro hx
          by_cases hlt : x.val < n - j
          · left; exact ⟨⟨x.val, hlt⟩, hx, rfl⟩
          · right
            have hne : x.val ≠ n - j := fun he ↦ hm_not x he hx
            omega
      · rintro hS
        obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_, ?_⟩
        · intro hun
          have hmem : (⟨n - j, by omega⟩ : Fin n) ∈ mkS j hj T := hun ▸ Finset.mem_univ _
          simp only [mkS, Finset.mem_union, Finset.mem_map,
            Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          rcases hmem with ⟨i, _, hi⟩ | hhi
          · have := congrArg Fin.val hi; change i.val = n - j at this; omega
          · omega
        · intro x hx hmem
          simp only [mkS, Finset.mem_union, Finset.mem_map,
            Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          rcases hmem with ⟨i, _, hi⟩ | hhi
          · have := congrArg Fin.val hi; change i.val = x.val at this; omega
          · omega
        · intro x hx
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
    have hinj : Function.Injective (mkS j hj) := fun T₁ T₂ h ↦ by
      ext i
      have hi := Finset.ext_iff.mp h ⟨i.val, by omega⟩
      simp only [mkS, Finset.mem_union, Finset.mem_map,
        Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hno : ¬(n - j < i.val) := by omega
      simp only [hno, or_false] at hi
      constructor
      · intro h1; obtain ⟨i', hi', hval⟩ := hi.mp ⟨i, h1, rfl⟩
        have heq : i' = i := Fin.ext (by have := congrArg Fin.val hval; dsimp at this; exact this)
        exact heq ▸ hi'
      · intro h2; obtain ⟨i', hi', hval⟩ := hi.mpr ⟨i, h2, rfl⟩
        have heq : i' = i := Fin.ext (by have := congrArg Fin.val hval; dsimp at this; exact this)
        exact heq ▸ hi'
    rw [hbij, Finset.sum_image (fun _ _ _ _ h ↦ hinj h), poincarePoly_eq_sum_essential,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [essentialPoincarePoly_congr k _ _ (pathGraph_split_iso hjm.1 hjm.2 T),
      essentialPoincarePoly_sum]
  rw [Finset.sum_congr rfl hsum_j]
  -- Reindex `j ↦ n + 1 - j` and commute factors.
  refine Finset.sum_nbij' (fun j ↦ n + 1 - j) (fun j ↦ n + 1 - j) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
  · intro j hj; simp only [Finset.mem_Icc] at hj; omega
  · intro j hj; simp only [Finset.mem_Icc] at hj; omega
  · intro j hj; simp only [Finset.mem_Icc] at hj
    rw [show n - j = n + 1 - j - 1 by omega,
      show j - 1 = n - (n + 1 - j) by omega, mul_comm]

section Theorems

variable (k : Type) [Field k]

/-- Convolution recurrence relating `b(P_n, x)` and `β(P_m, x)` (`arXiv:2611.17014v2`,
Lem. 5.2). -/
theorem pathPoincarePoly_convolution (n : ℕ) (hn : 2 ≤ n) :
    poincarePoly k (SimpleGraph.pathGraph n) =
      essentialPoincarePoly k (SimpleGraph.pathGraph n) +
      ∑ j ∈ Finset.Icc 1 n,
        essentialPoincarePoly k (SimpleGraph.pathGraph (n - j)) *
          poincarePoly k (SimpleGraph.pathGraph (j - 1)) :=
  pathPoincarePoly_convolution_all k n (by omega)

/-! ### Lemma 5.3 — Order-2 recurrence for total Poincaré polynomials -/

private lemma pathPoincarePoly_conv_rev (m : ℕ) (hm : 1 ≤ m) :
    poincarePoly k (SimpleGraph.pathGraph m) =
      essentialPoincarePoly k (SimpleGraph.pathGraph m) +
      ∑ j ∈ Finset.Icc 1 m,
        essentialPoincarePoly k (SimpleGraph.pathGraph (m - j)) *
          poincarePoly k (SimpleGraph.pathGraph (j - 1)) :=
  pathPoincarePoly_convolution_all k m hm

private lemma sum_Icc_peel {R : Type} [AddCommMonoid R] (f : ℕ → R) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc a b, f j = (∑ j ∈ Finset.Icc a (b - 1), f j) + f b := by
  rcases eq_or_lt_of_le hab with heq | hlt
  · subst heq
    have : Finset.Icc a (a - 1) = ∅ := by ext x; simp; omega
    simp [this]
  · conv_lhs => rw [show b = (b - 1) + 1 by omega]
    rw [Finset.sum_Icc_succ_top (by omega), show (b - 1) + 1 = b by omega]

/-- Recurrence for total Poincaré polynomials of path graphs (`arXiv:2611.17014v2`,
Lem. 5.3). -/
theorem pathPoincarePoly_rec (n : ℕ) (hn : 1 ≤ n) :
    poincarePoly k (SimpleGraph.pathGraph (n + 2)) =
      (1 + Polynomial.X ^ 2) * poincarePoly k (SimpleGraph.pathGraph (n + 1)) +
      Polynomial.X * (1 + Polynomial.X) ^ 2 * poincarePoly k (SimpleGraph.pathGraph n) := by
  by_cases hn1 : n = 1
  · subst hn1
    have h2 : poincarePoly k (SimpleGraph.pathGraph 2) =
        1 + Polynomial.monomial 1 2 + Polynomial.monomial 2 2 + Polynomial.monomial 3 1 := by
      rw [pathPoincarePoly_conv_rev k 2 (by omega), Finset.sum_Icc_succ_top (by omega),
        Finset.Icc_self, Finset.sum_singleton,
        essentialPoincarePoly_pathGraph_eq_rec k 2, essentialPoincarePoly_pathGraph_eq_rec k 1,
        essentialPoincarePoly_pathGraph_eq_rec k 0, poincarePoly_pathGraph_zero k,
        poincarePoly_pathGraph_one k]
      simp only [pathEssPolyRec, ← Polynomial.C_mul_X_pow_eq_monomial, map_one, map_ofNat]; ring
    have h3 := pathPoincarePoly_conv_rev k 3 (by omega)
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      Finset.Icc_self, Finset.sum_singleton] at h3
    simp only [essentialPoincarePoly_pathGraph_eq_rec k 3,
      essentialPoincarePoly_pathGraph_eq_rec k 2, essentialPoincarePoly_pathGraph_eq_rec k 1,
      essentialPoincarePoly_pathGraph_eq_rec k 0, poincarePoly_pathGraph_zero k,
      poincarePoly_pathGraph_one k, h2] at h3
    rw [h3, h2, poincarePoly_pathGraph_one k]
    simp only [pathEssPolyRec, ← Polynomial.C_mul_X_pow_eq_monomial, map_one, map_ofNat]; ring
  · apply Polynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
    let φ : Polynomial ℕ →+* Polynomial ℤ := Polynomial.mapRingHom (Nat.castRingHom ℤ)
    let E (r : ℕ) : Polynomial ℤ := φ (essentialPoincarePoly k (SimpleGraph.pathGraph r))
    let P (r : ℕ) : Polynomial ℤ := φ (poincarePoly k (SimpleGraph.pathGraph r))
    have hE0 : E 0 = 1 := by
      simp [E, φ, essentialPoincarePoly_pathGraph_eq_rec k 0, pathEssPolyRec]
    have hE1 : E 1 = Polynomial.X := by
      simp [E, φ, essentialPoincarePoly_pathGraph_eq_rec k 1, pathEssPolyRec]
    have hE2 : E 2 = 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
      dsimp only [E, φ]
      rw [essentialPoincarePoly_pathGraph_eq_rec k 2, pathEssPolyRec]
      simp [← Polynomial.C_mul_X_pow_eq_monomial]
    have hE3 : E 3 = Polynomial.X ^ 2 + 4 * Polynomial.X ^ 3 +
        3 * Polynomial.X ^ 4 + Polynomial.X ^ 5 := by
      dsimp only [E, φ]
      rw [essentialPoincarePoly_pathGraph_eq_rec k 3, pathEssPolyRec]
      simp [← Polynomial.C_mul_X_pow_eq_monomial]
    have hErec : ∀ r : ℕ, 4 ≤ r →
        E r - Polynomial.X ^ 2 * E (r - 1) -
          Polynomial.X ^ 2 * (3 + Polynomial.X) * E (r - 2) -
          Polynomial.X ^ 2 * (1 + Polynomial.X) * E (r - 3) = 0 := fun r hr ↦ by
      have h := congrArg φ (pathEssPoincarePoly_rec k r hr)
      simp only [map_add, map_mul, map_pow, map_ofNat, map_one] at h
      have hX : φ Polynomial.X = Polynomial.X := Polynomial.map_X _
      rw [hX] at h
      change E r = Polynomial.X ^ 2 * E (r - 1) +
        Polynomial.X ^ 2 * (3 + Polynomial.X) * E (r - 2) +
        Polynomial.X ^ 2 * (1 + Polynomial.X) * E (r - 3) at h
      rw [h]; ring
    have hconv : ∀ r : ℕ, 1 ≤ r →
        P r = E r + ∑ j ∈ Finset.Icc 1 r, E (r - j) * P (j - 1) := fun r hr ↦ by
      have h := congrArg φ (pathPoincarePoly_conv_rev k r hr)
      simpa only [map_add, map_sum, map_mul, E, P] using h
    let c1 : Polynomial ℤ := Polynomial.X ^ 2
    let c2 : Polynomial ℤ := Polynomial.X ^ 2 * (3 + Polynomial.X)
    let c3 : Polynomial ℤ := Polynomial.X ^ 2 * (1 + Polynomial.X)
    have hsplit : ∀ r : ℕ, 4 ≤ r →
        ∑ j ∈ Finset.Icc 1 r, E (r - j) * P (j - 1) =
          (∑ j ∈ Finset.Icc 1 (r - 4), E (r - j) * P (j - 1)) +
          E 3 * P (r - 4) + E 2 * P (r - 3) + E 1 * P (r - 2) + E 0 * P (r - 1) := fun r hr ↦ by
      rw [sum_Icc_peel _ (by omega) (by omega), sum_Icc_peel _ (by omega) (by omega),
        sum_Icc_peel _ (by omega) (by omega), sum_Icc_peel _ (by omega) (by omega)]
      simp only [show r - (r - 3) = 3 by omega, show r - 3 - 1 = r - 4 by omega,
        show r - (r - 2) = 2 by omega, show r - 2 - 1 = r - 3 by omega,
        show r - (r - 1) = 1 by omega, show r - 1 - 1 = r - 2 by omega,
        show r - r = 0 by omega]
    have hsplit1 : ∀ s : ℕ, 3 ≤ s →
        ∑ j ∈ Finset.Icc 1 s, E (s - j) * P (j - 1) =
          (∑ j ∈ Finset.Icc 1 (s - 3), E (s - j) * P (j - 1)) +
          E 2 * P (s - 3) + E 1 * P (s - 2) + E 0 * P (s - 1) := fun s hs ↦ by
      rw [sum_Icc_peel _ (by omega) (by omega), sum_Icc_peel _ (by omega) (by omega),
        sum_Icc_peel _ (by omega) (by omega)]
      simp only [show s - (s - 2) = 2 by omega, show s - 2 - 1 = s - 3 by omega,
        show s - (s - 1) = 1 by omega, show s - 1 - 1 = s - 2 by omega,
        show s - s = 0 by omega]
    have hsplit2 : ∀ s : ℕ, 2 ≤ s →
        ∑ j ∈ Finset.Icc 1 s, E (s - j) * P (j - 1) =
          (∑ j ∈ Finset.Icc 1 (s - 2), E (s - j) * P (j - 1)) +
          E 1 * P (s - 2) + E 0 * P (s - 1) := fun s hs ↦ by
      rw [sum_Icc_peel _ (by omega) (by omega), sum_Icc_peel _ (by omega) (by omega)]
      simp only [show s - (s - 1) = 1 by omega, show s - 1 - 1 = s - 2 by omega,
        show s - s = 0 by omega]
    have hsplit3 : ∀ s : ℕ, 1 ≤ s →
        ∑ j ∈ Finset.Icc 1 s, E (s - j) * P (j - 1) =
          (∑ j ∈ Finset.Icc 1 (s - 1), E (s - j) * P (j - 1)) +
          E 0 * P (s - 1) := fun s hs ↦ by
      rw [sum_Icc_peel _ (by omega) hs, show s - s = 0 by omega]
    have hsum0 : ∑ j ∈ Finset.Icc 1 (n - 2),
        (E (n + 2 - j) - c1 * E (n + 1 - j) - c2 * E (n - j) - c3 * E (n - 1 - j)) *
          P (j - 1) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjm := Finset.mem_Icc.mp hj
      have hz := hErec (n + 2 - j) (by omega)
      simp only [show n + 2 - j - 1 = n + 1 - j by omega,
        show n + 2 - j - 2 = n - j by omega,
        show n + 2 - j - 3 = n - 1 - j by omega] at hz
      rw [hz, zero_mul]
    have hL : P (n + 2) - c1 * P (n + 1) - c2 * P n - c3 * P (n - 1) =
        E 0 * P (n + 1) + (E 1 - c1 * E 0) * P n +
          (E 2 - c1 * E 1 - c2 * E 0) * P (n - 1) +
          (E 3 - c1 * E 2 - c2 * E 1 - c3 * E 0) * P (n - 2) := by
      conv_lhs =>
        rw [hconv (n + 2) (by omega), hconv (n + 1) (by omega), hconv n (by omega),
          hconv (n - 1) (by omega),
          hsplit (n + 2) (by omega), hsplit1 (n + 1) (by omega),
          hsplit2 n (by omega), hsplit3 (n - 1) (by omega)]
      simp only [show n + 2 - 4 = n - 2 by omega, show n + 2 - 3 = n - 1 by omega,
        show n + 2 - 2 = n by omega, show n + 2 - 1 = n + 1 by omega,
        show n + 1 - 3 = n - 2 by omega, show n + 1 - 2 = n - 1 by omega,
        show n + 1 - 1 = n by omega, show n - 1 - 1 = n - 2 by omega]
      have hEr : E (n + 2) - c1 * E (n + 1) - c2 * E n - c3 * E (n - 1) = 0 := by
        have h := hErec (n + 2) (by omega)
        simp only [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega,
          show n + 2 - 3 = n - 1 by omega] at h
        exact h
      have hcomb : (∑ j ∈ Finset.Icc 1 (n - 2), E (n + 2 - j) * P (j - 1)) -
          c1 * (∑ j ∈ Finset.Icc 1 (n - 2), E (n + 1 - j) * P (j - 1)) -
          c2 * (∑ j ∈ Finset.Icc 1 (n - 2), E (n - j) * P (j - 1)) -
          c3 * (∑ j ∈ Finset.Icc 1 (n - 2), E (n - 1 - j) * P (j - 1)) = 0 := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        rw [← hsum0]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hdiff : (E (n + 2) + ((∑ j ∈ Finset.Icc 1 (n - 2), E (n + 2 - j) * P (j - 1)) +
            E 3 * P (n - 2) + E 2 * P (n - 1) + E 1 * P n + E 0 * P (n + 1))) -
          c1 * (E (n + 1) + ((∑ j ∈ Finset.Icc 1 (n - 2), E (n + 1 - j) * P (j - 1)) +
            E 2 * P (n - 2) + E 1 * P (n - 1) + E 0 * P n)) -
          c2 * (E n + ((∑ j ∈ Finset.Icc 1 (n - 2), E (n - j) * P (j - 1)) +
            E 1 * P (n - 2) + E 0 * P (n - 1))) -
          c3 * (E (n - 1) + ((∑ j ∈ Finset.Icc 1 (n - 2), E (n - 1 - j) * P (j - 1)) +
            E 0 * P (n - 2))) =
          (E (n + 2) - c1 * E (n + 1) - c2 * E n - c3 * E (n - 1)) +
          ((∑ j ∈ Finset.Icc 1 (n - 2), E (n + 2 - j) * P (j - 1)) -
            c1 * (∑ j ∈ Finset.Icc 1 (n - 2), E (n + 1 - j) * P (j - 1)) -
            c2 * (∑ j ∈ Finset.Icc 1 (n - 2), E (n - j) * P (j - 1)) -
            c3 * (∑ j ∈ Finset.Icc 1 (n - 2), E (n - 1 - j) * P (j - 1))) +
          (E 0 * P (n + 1) + (E 1 - c1 * E 0) * P n +
            (E 2 - c1 * E 1 - c2 * E 0) * P (n - 1) +
            (E 3 - c1 * E 2 - c2 * E 1 - c3 * E 0) * P (n - 2)) := by ring
      rw [hdiff, hEr, hcomb, zero_add, zero_add]
    have hgoal : P (n + 2) =
        (1 + Polynomial.X ^ 2) * P (n + 1) +
          Polynomial.X * (1 + Polynomial.X) ^ 2 * P n := by
      have : P (n + 2) = c1 * P (n + 1) + c2 * P n + c3 * P (n - 1) +
          (E 0 * P (n + 1) + (E 1 - c1 * E 0) * P n +
            (E 2 - c1 * E 1 - c2 * E 0) * P (n - 1) +
            (E 3 - c1 * E 2 - c2 * E 1 - c3 * E 0) * P (n - 2)) := by
        rw [← hL]; ring
      rw [this, hE0, hE1, hE2, hE3]
      dsimp only [c1, c2, c3]; ring
    have hX : φ Polynomial.X = Polynomial.X := Polynomial.map_X _
    change φ (poincarePoly k (SimpleGraph.pathGraph (n + 2))) =
      φ ((1 + Polynomial.X ^ 2) * poincarePoly k (SimpleGraph.pathGraph (n + 1)) +
        Polynomial.X * (1 + Polynomial.X) ^ 2 * poincarePoly k (SimpleGraph.pathGraph n))
    simp only [map_add, map_mul, map_pow, map_one, hX]
    exact hgoal

/-- Exact agreement between `poincarePoly k (SimpleGraph.pathGraph n)` and `pathPolyRec n`
for all `n : ℕ` over any field `k`. -/
lemma poincarePoly_pathGraph_eq_rec (n : ℕ) :
    poincarePoly k (SimpleGraph.pathGraph n) = pathPolyRec n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact poincarePoly_pathGraph_zero k
    | 1 => exact poincarePoly_pathGraph_one k
    | 2 =>
      rw [pathPoincarePoly_conv_rev k 2 (by omega), Finset.sum_Icc_succ_top (by omega),
        Finset.Icc_self, Finset.sum_singleton,
        essentialPoincarePoly_pathGraph_eq_rec k 2, essentialPoincarePoly_pathGraph_eq_rec k 1,
        essentialPoincarePoly_pathGraph_eq_rec k 0, poincarePoly_pathGraph_zero k,
        poincarePoly_pathGraph_one k]
      simp only [pathEssPolyRec, pathPolyRec, ← Polynomial.C_mul_X_pow_eq_monomial,
        map_one, map_ofNat]
      ring
    | m + 3 =>
      rw [show m + 3 = (m + 1) + 2 by omega, pathPoincarePoly_rec k (m + 1) (by omega),
        ih (m + 2) (by omega), ih (m + 1) (by omega), pathPolyRec]

/-! ### Theorem 5.4 — Explicit formula via `Ψ_ℓ` -/

private lemma pathPolyRec_explicit_aux (n : ℕ) (hn : 1 ≤ n) :
    pathPolyRec (n + 1) =
      (1 + Polynomial.X) * (psiPoly n + Polynomial.X * psiPoly (n - 1)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      rw [pathPolyRec, PathGraphs.psiPoly_one, PathGraphs.psiPoly_zero]
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_one, map_ofNat]; ring
    | 2 =>
      rw [show (2 : ℕ) + 1 = 0 + 3 by rfl, pathPolyRec,
        show pathPolyRec 2 = 1 + Polynomial.monomial 1 2 + Polynomial.monomial 2 2 +
          Polynomial.monomial 3 1 from rfl,
        show pathPolyRec 1 = 1 + Polynomial.X from rfl,
        PathGraphs.psiPoly_add_two 0, PathGraphs.psiPoly_one, PathGraphs.psiPoly_zero]
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_one, map_ofNat]
      ring
    | m + 3 =>
      rw [show m + 3 + 1 = (m + 1) + 3 by omega, pathPolyRec,
        show m + 1 + 2 = (m + 2) + 1 by omega, show m + 1 + 1 = (m + 1) + 1 by omega,
        ih (m + 2) (by omega) (by omega), ih (m + 1) (by omega) (by omega)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega,
        show m + 3 - 1 = m + 2 by omega]
      rw [PathGraphs.psiPoly_add_two (m + 1), PathGraphs.psiPoly_add_two m]
      ring

/-- Explicit formula for total Poincaré polynomials of path graphs (`arXiv:2611.17014v2`,
Thm. 5.4). -/
theorem pathPoincarePoly_explicit (n : ℕ) (hn : 1 ≤ n) :
    poincarePoly k (SimpleGraph.pathGraph (n + 1)) =
      (1 + Polynomial.X) * (psiPoly n + Polynomial.X * psiPoly (n - 1)) := by
  rw [poincarePoly_pathGraph_eq_rec k (n + 1)]
  exact pathPolyRec_explicit_aux n hn

/-! ### Proposition 5.6 — Strict unimodality -/

private lemma coeff_pathPolyRec_add_three (n q : ℕ) :
    (pathPolyRec (n + 3)).coeff q =
      (pathPolyRec (n + 2)).coeff q +
      (if 2 ≤ q then (pathPolyRec (n + 2)).coeff (q - 2) else 0) +
      (if 1 ≤ q then (pathPolyRec (n + 1)).coeff (q - 1) else 0) +
      2 * (if 2 ≤ q then (pathPolyRec (n + 1)).coeff (q - 2) else 0) +
      (if 3 ≤ q then (pathPolyRec (n + 1)).coeff (q - 3) else 0) := by
  rw [pathPolyRec, show (1 + Polynomial.X ^ 2) * pathPolyRec (n + 2) +
        Polynomial.X * (1 + Polynomial.X) ^ 2 * pathPolyRec (n + 1) =
      pathPolyRec (n + 2) + Polynomial.X ^ 2 * pathPolyRec (n + 2) +
        Polynomial.X ^ 1 * pathPolyRec (n + 1) +
        Polynomial.C 2 * (Polynomial.X ^ 2 * pathPolyRec (n + 1)) +
        Polynomial.X ^ 3 * pathPolyRec (n + 1) by simp; ring]
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', Polynomial.coeff_C_mul]

private lemma coeff_pathPolyRec_zero (n : ℕ) : (pathPolyRec n).coeff 0 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [pathPolyRec]
    | 1 => simp [pathPolyRec]
    | 2 => simp [pathPolyRec]
    | m + 3 => rw [coeff_pathPolyRec_add_three]; simp [ih (m + 2) (by omega)]

private lemma coeff_pathPolyRec_one (n : ℕ) (hn : 1 ≤ n) : (pathPolyRec n).coeff 1 = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => simp [pathPolyRec, Polynomial.coeff_one, Polynomial.coeff_X]
    | 2 => simp [pathPolyRec, Polynomial.coeff_one, Polynomial.coeff_monomial]
    | m + 3 =>
      rw [coeff_pathPolyRec_add_three]
      simp [ih (m + 2) (by omega) (by omega), coeff_pathPolyRec_zero]

private lemma coeff_pathPolyRec_two (n : ℕ) (hn : 2 ≤ n) :
    2 * (pathPolyRec n).coeff 2 + 6 = n ^ 2 + 3 * n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 => omega
    | 2 => simp [pathPolyRec, Polynomial.coeff_one, Polynomial.coeff_monomial]
    | 3 =>
      rw [coeff_pathPolyRec_add_three]
      simp [pathPolyRec, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_monomial]
    | m + 4 =>
      rw [show m + 4 = (m + 1) + 3 by omega, coeff_pathPolyRec_add_three]
      have h1 := ih (m + 3) (by omega) (by omega)
      have h2 := coeff_pathPolyRec_zero (m + 3)
      have h3 := coeff_pathPolyRec_one (m + 2) (by omega)
      have h4 := coeff_pathPolyRec_zero (m + 2)
      simp only [show 2 ≤ (2 : ℕ) by omega, show 1 ≤ (2 : ℕ) by omega,
        show ¬(3 ≤ (2 : ℕ)) by omega, ite_true, ite_false, show 2 - 2 = 0 by rfl,
        show 2 - 1 = 1 by rfl, add_zero]
      nlinarith

private lemma coeff_pathPolyRec_eq_zero_of_gt (n q : ℕ) (hq : 2 * n - 1 < q) :
    (pathPolyRec n).coeff q = 0 := by
  induction n using Nat.strongRecOn generalizing q with
  | ind n ih =>
    match n with
    | 0 => cases q with | zero => omega | succ r => simp [pathPolyRec, Polynomial.coeff_one]
    | 1 =>
      simp [pathPolyRec, Polynomial.coeff_one, Polynomial.coeff_X,
        show q ≠ 1 by omega, show q ≠ 0 by omega]
    | 2 =>
      simp [pathPolyRec, Polynomial.coeff_one, Polynomial.coeff_monomial,
        show 1 ≠ q by omega, show 2 ≠ q by omega, show 3 ≠ q by omega, show q ≠ 0 by omega]
    | m + 3 =>
      rw [coeff_pathPolyRec_add_three]
      have h1 := ih (m + 2) (by omega) q (by omega)
      have h2 := ih (m + 2) (by omega) (q - 2) (by omega)
      have h3 := ih (m + 1) (by omega) (q - 1) (by omega)
      have h4 := ih (m + 1) (by omega) (q - 2) (by omega)
      have h5 := ih (m + 1) (by omega) (q - 3) (by omega)
      simp [h1, h2, h3, h4, h5]

private lemma coeff_pathPolyRec_symm (n q : ℕ) (hn : 1 ≤ n) (hq : q ≤ 2 * n - 1) :
    (pathPolyRec n).coeff q = (pathPolyRec n).coeff (2 * n - 1 - q) := by
  induction n using Nat.strongRecOn generalizing q with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      match q with
      | 0 => simp [pathPolyRec, Polynomial.coeff_one, Polynomial.coeff_X]
      | 1 => simp [pathPolyRec, Polynomial.coeff_one, Polynomial.coeff_X]
    | 2 =>
      match q with
      | 0 | 1 | 2 | 3 => simp [pathPolyRec, Polynomial.coeff_one, Polynomial.coeff_monomial]
    | m + 3 =>
      have hd : 2 * (m + 3) - 1 = 2 * m + 5 := by omega
      rw [hd, coeff_pathPolyRec_add_three, coeff_pathPolyRec_add_three]
      have hs1 : (pathPolyRec (m + 2)).coeff q =
          if 2 ≤ 2 * m + 5 - q then (pathPolyRec (m + 2)).coeff (2 * m + 5 - q - 2) else 0 := by
        by_cases h2 : 2 ≤ 2 * m + 5 - q
        · rw [ite_eq_left h2]
          by_cases hle : q ≤ 2 * m + 3
          · rw [ih (m + 2) (by omega) q (by omega) (by omega)]
            congr 1; omega
          · rw [coeff_pathPolyRec_eq_zero_of_gt (m + 2) q (by omega),
              coeff_pathPolyRec_eq_zero_of_gt (m + 2) (2 * m + 5 - q - 2) (by omega)]
        · rw [ite_eq_right h2]
          exact coeff_pathPolyRec_eq_zero_of_gt (m + 2) q (by omega)
      have hs2 : (if 2 ≤ q then (pathPolyRec (m + 2)).coeff (q - 2) else 0) =
          (pathPolyRec (m + 2)).coeff (2 * m + 5 - q) := by
        by_cases h2 : 2 ≤ q
        · rw [ite_eq_left h2]
          rw [ih (m + 2) (by omega) (q - 2) (by omega) (by omega)]
          congr 1; omega
        · rw [ite_eq_right h2]
          exact (coeff_pathPolyRec_eq_zero_of_gt (m + 2) (2 * m + 5 - q) (by omega)).symm
      have hs3 : (if 1 ≤ q then (pathPolyRec (m + 1)).coeff (q - 1) else 0) =
          (if 3 ≤ 2 * m + 5 - q then (pathPolyRec (m + 1)).coeff (2 * m + 5 - q - 3) else 0) := by
        by_cases h1 : 1 ≤ q <;> by_cases h3 : 3 ≤ 2 * m + 5 - q
        · simp only [h1, h3, ite_true]
          by_cases hle : q ≤ 2 * m + 2
          · rw [ih (m + 1) (by omega) (q - 1) (by omega) (by omega)]
            congr 1; omega
          · rw [coeff_pathPolyRec_eq_zero_of_gt (m + 1) (q - 1) (by omega),
              coeff_pathPolyRec_eq_zero_of_gt (m + 1) (2 * m + 5 - q - 3) (by omega)]
        · simp only [h1, h3, ite_true, ite_false]
          exact coeff_pathPolyRec_eq_zero_of_gt (m + 1) (q - 1) (by omega)
        · simp only [h1, h3, ite_true, ite_false]
          exact (coeff_pathPolyRec_eq_zero_of_gt (m + 1) (2 * m + 5 - q - 3) (by omega)).symm
        · simp only [h1, h3, ite_false]
      have hs4 : (if 2 ≤ q then (pathPolyRec (m + 1)).coeff (q - 2) else 0) =
          (if 2 ≤ 2 * m + 5 - q then (pathPolyRec (m + 1)).coeff (2 * m + 5 - q - 2) else 0) := by
        by_cases h2 : 2 ≤ q <;> by_cases h2' : 2 ≤ 2 * m + 5 - q
        · simp only [h2, h2', ite_true]
          by_cases hle : q ≤ 2 * m + 3
          · rw [ih (m + 1) (by omega) (q - 2) (by omega) (by omega)]
            congr 1; omega
          · rw [coeff_pathPolyRec_eq_zero_of_gt (m + 1) (q - 2) (by omega),
              coeff_pathPolyRec_eq_zero_of_gt (m + 1) (2 * m + 5 - q - 2) (by omega)]
        · simp only [h2, h2', ite_true, ite_false]
          exact coeff_pathPolyRec_eq_zero_of_gt (m + 1) (q - 2) (by omega)
        · simp only [h2, h2', ite_true, ite_false]
          exact (coeff_pathPolyRec_eq_zero_of_gt (m + 1) (2 * m + 5 - q - 2) (by omega)).symm
        · simp only [h2, h2', ite_false]
      have hs5 : (if 3 ≤ q then (pathPolyRec (m + 1)).coeff (q - 3) else 0) =
          (if 1 ≤ 2 * m + 5 - q then (pathPolyRec (m + 1)).coeff (2 * m + 5 - q - 1) else 0) := by
        by_cases h3 : 3 ≤ q <;> by_cases h1 : 1 ≤ 2 * m + 5 - q
        · simp only [h3, h1, ite_true]
          by_cases hle : q ≤ 2 * m + 4
          · rw [ih (m + 1) (by omega) (q - 3) (by omega) (by omega)]
            congr 1; omega
          · rw [coeff_pathPolyRec_eq_zero_of_gt (m + 1) (q - 3) (by omega),
              coeff_pathPolyRec_eq_zero_of_gt (m + 1) (2 * m + 5 - q - 1) (by omega)]
        · simp only [h3, h1, ite_true, ite_false]
          exact coeff_pathPolyRec_eq_zero_of_gt (m + 1) (q - 3) (by omega)
        · simp only [h3, h1, ite_true, ite_false]
          exact (coeff_pathPolyRec_eq_zero_of_gt (m + 1) (2 * m + 5 - q - 1) (by omega)).symm
        · simp only [h3, h1, ite_false]
      omega

private lemma pathPolyRec_unimodal_aux (n p : ℕ) (hp₁ : 1 ≤ p) (hp₂ : p ≤ n - 1) :
    (pathPolyRec n).coeff (p - 1) < (pathPolyRec n).coeff p := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    match n with
    | 0 | 1 => omega
    | 2 =>
      have : p = 1 := by omega
      subst this; simp [pathPolyRec, Polynomial.coeff_one, Polynomial.coeff_monomial]
    | 3 =>
      match p with
      | 1 =>
        rw [show (3 : ℕ) = 0 + 3 by rfl, coeff_pathPolyRec_add_three, coeff_pathPolyRec_add_three]
        simp [pathPolyRec, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_monomial]
      | 2 =>
        rw [show (3 : ℕ) = 0 + 3 by rfl, coeff_pathPolyRec_add_three, coeff_pathPolyRec_add_three]
        simp [pathPolyRec, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_monomial]
    | m + 4 =>
      match p with
      | 1 =>
        rw [coeff_pathPolyRec_zero, coeff_pathPolyRec_one (m + 4) (by omega)]; omega
      | 2 =>
        have h1 := coeff_pathPolyRec_one (m + 4) (by omega)
        have h2 := coeff_pathPolyRec_two (m + 4) (by omega)
        change (pathPolyRec (m + 4)).coeff 1 < (pathPolyRec (m + 4)).coeff 2
        nlinarith
      | 3 =>
        cases m with
        | zero =>
          change (pathPolyRec 4).coeff 2 < (pathPolyRec 4).coeff 3
          have h30 : (pathPolyRec 3).coeff 0 = 1 := coeff_pathPolyRec_zero 3
          have h31 : (pathPolyRec 3).coeff 1 = 3 := coeff_pathPolyRec_one 3 (by omega)
          have h32 : (pathPolyRec 3).coeff 2 = 6 := by
            rw [show (3 : ℕ) = 0 + 3 by rfl, coeff_pathPolyRec_add_three 0 2]
            simp [pathPolyRec, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_monomial]
          have h33 : (pathPolyRec 3).coeff 3 = 6 := by
            rw [show (3 : ℕ) = 0 + 3 by rfl, coeff_pathPolyRec_add_three 0 3]
            simp [pathPolyRec, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_monomial]
          rw [show (4 : ℕ) = 1 + 3 by rfl, coeff_pathPolyRec_add_three 1 2,
            coeff_pathPolyRec_add_three 1 3, show (1 : ℕ) + 2 = 3 by rfl,
            show (1 : ℕ) + 1 = 2 by rfl, h30, h31, h32, h33]
          simp [pathPolyRec, Polynomial.coeff_one, Polynomial.coeff_monomial]
        | succ j =>
          rw [show j + 1 + 4 = (j + 2) + 3 by omega,
            coeff_pathPolyRec_add_three (j + 2) 2, coeff_pathPolyRec_add_three (j + 2) 3]
          have ha := ih (j + 4) (by omega) 3 (by omega) (by omega)
          have hb := ih (j + 4) (by omega) 1 (by omega) (by omega)
          have hc := ih (j + 3) (by omega) 2 (by omega) (by omega)
          have hd := ih (j + 3) (by omega) 1 (by omega) (by omega)
          have he := coeff_pathPolyRec_zero (j + 3)
          rw [show j + 2 + 2 = j + 4 by omega, show j + 2 + 1 = j + 3 by omega]
          norm_num at ha hb hc hd ⊢; omega
      | q + 4 =>
        rw [show m + 4 = (m + 1) + 3 by omega, show q + 4 - 1 = q + 3 by omega,
          coeff_pathPolyRec_add_three (m + 1) (q + 3),
          coeff_pathPolyRec_add_three (m + 1) (q + 4)]
        simp only [show 2 ≤ q + 3 by omega, show 1 ≤ q + 3 by omega, show 3 ≤ q + 3 by omega,
          show 2 ≤ q + 4 by omega, show 1 ≤ q + 4 by omega, show 3 ≤ q + 4 by omega,
          ite_true, show q + 4 - 1 = q + 3 by omega, show q + 4 - 2 = q + 2 by omega,
          show q + 4 - 3 = q + 1 by omega, show q + 3 - 1 = q + 2 by omega,
          show q + 3 - 2 = q + 1 by omega, show q + 3 - 3 = q by omega,
          show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega]
        have hqle : q + 4 ≤ m + 3 := by omega
        have hb := ih (m + 3) (by omega) (q + 2) (by omega) (by omega)
        have hd := ih (m + 2) (by omega) (q + 2) (by omega) (by omega)
        have he := ih (m + 2) (by omega) (q + 1) (by omega) (by omega)
        simp only [show q + 2 - 1 = q + 1 by omega, show q + 1 - 1 = q by omega] at hb hd he
        by_cases htop : q + 4 = m + 3
        · have ha : (pathPolyRec (m + 3)).coeff (q + 3) =
              (pathPolyRec (m + 3)).coeff (q + 4) := by
            rw [coeff_pathPolyRec_symm (m + 3) (q + 3) (by omega) (by omega)]
            congr 1; omega
          have hc : (pathPolyRec (m + 2)).coeff (q + 2) =
              (pathPolyRec (m + 2)).coeff (q + 3) := by
            rw [coeff_pathPolyRec_symm (m + 2) (q + 2) (by omega) (by omega)]
            congr 1; omega
          omega
        · have ha := ih (m + 3) (by omega) (q + 4) (by omega) (by omega)
          have hc := ih (m + 2) (by omega) (q + 3) (by omega) (by omega)
          simp only [show q + 4 - 1 = q + 3 by omega, show q + 3 - 1 = q + 2 by omega] at ha hc
          omega

/-- Strict unimodality of the Betti numbers of `N(P_n)` (`arXiv:2611.17014v2`, Prop. 5.6):
`b_{p-1}(P_n) < b_p(P_n)` for `1 ≤ p ≤ n - 1`. -/
theorem pathBetti_unimodal (n p : ℕ) (hp₁ : 1 ≤ p) (hp₂ : p ≤ n - 1) :
    bettiNumber k (SimpleGraph.pathGraph n) (p - 1) <
      bettiNumber k (SimpleGraph.pathGraph n) p := by
  rw [← coeff_poincarePoly k (SimpleGraph.pathGraph n) (p - 1),
    ← coeff_poincarePoly k (SimpleGraph.pathGraph n) p,
    poincarePoly_pathGraph_eq_rec k n]
  exact pathPolyRec_unimodal_aux n p hp₁ hp₂

/-! ### Theorem 6.1 — Total cohomology dimension via Fibonacci numbers -/

/-- Exact total cohomology dimension of `N(P_n)` (`arXiv:2611.17014v2`, Thm. 6.1):
`b(P_n, 1) = 2^{n-1} * F_{n+2}`, where `F_0 = 0, F_1 = 1` (`Nat.fib`). -/
theorem pathTotalBetti_eq_fib (n : ℕ) (hn : 1 ≤ n) :
    (poincarePoly k (SimpleGraph.pathGraph n)).eval 1 = 2 ^ (n - 1) * Nat.fib (n + 2) := by
  rw [poincarePoly_pathGraph_eq_rec k n]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => simp [pathPolyRec, Nat.fib]
    | 2 =>
      simp only [pathPolyRec, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_monomial,
        Nat.add_one_sub_one, pow_one, Nat.reduceAdd]; decide
    | m + 3 =>
      rw [pathPolyRec, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
        ih (m + 2) (by omega) (by omega), ih (m + 1) (by omega) (by omega)]
      have hfib : Nat.fib (m + 5) = Nat.fib (m + 4) + Nat.fib (m + 3) := by
        have h := Nat.fib_add_two (n := m + 3)
        rw [show m + 3 + 2 = m + 5 by omega, show m + 3 + 1 = m + 4 by omega] at h
        omega
      rw [show m + 3 + 2 = m + 5 by omega, show m + 2 + 2 = m + 4 by omega,
        show m + 1 + 2 = m + 3 by omega, hfib,
        show m + 3 - 1 = m + 2 by omega, show m + 2 - 1 = m + 1 by omega,
        show m + 1 - 1 = m by omega,
        show 2 ^ (m + 2) = 2 * 2 ^ (m + 1) by ring,
        show 2 ^ (m + 1) = 2 * 2 ^ m by ring]
      ring

/-! ### Corollary 6.3 — Sharp diameter lower bound -/

private lemma walk_dist_getVert {V : Type} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (hlen : w.length = G.dist u v) (i : ℕ) (hi : i ≤ w.length) :
    G.dist u (w.getVert i) = i := by
  have h1 : G.dist u (w.getVert i) ≤ i := by
    have h := G.dist_le (w.take i)
    rwa [SimpleGraph.Walk.take_length, min_eq_left hi] at h
  have h2 : G.dist (w.getVert i) v ≤ w.length - i := by
    have h := G.dist_le (w.drop i)
    rwa [SimpleGraph.Walk.drop_length] at h
  have htri : G.dist u v ≤ G.dist u (w.getVert i) + G.dist (w.getVert i) v :=
    (SimpleGraph.Walk.reachable (w.take i)).dist_triangle_left v
  omega

/-- Sharp diameter lower bound on total cohomology (`arXiv:2611.17014v2`, Cor. 6.3):
for every finite simple graph `G` with finite diameter,
`b(G, 1) ≥ 2^{diam G} * F_{diam G + 3}`. -/
theorem totalBetti_ge_diam_fib {V : Type} [Fintype V] [LinearOrder V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hd : G.Connected) :
    2 ^ G.diam * Nat.fib (G.diam + 3) ≤ (poincarePoly k G).eval 1 := by
  obtain ⟨u, v, huv⟩ := SimpleGraph.exists_dist_eq_diam (G := G)
  obtain ⟨w, hw_path, hw_len⟩ := (hd u v).exists_path_of_dist
  let S : Finset V := w.support.toFinset
  have hdist : ∀ i, i ≤ w.length → G.dist u (w.getVert i) = i :=
    walk_dist_getVert w hw_len
  let φ : SimpleGraph.pathGraph (w.length + 1) ≃g G.induce (S : Set V) :=
    { toFun := fun i ↦ ⟨w.getVert i.val, List.mem_toFinset.mpr (w.getVert_mem_support i.val)⟩
      invFun := fun x ↦ ⟨w.support.idxOf x.val, by
        have hlt : w.support.idxOf x.val < w.support.length :=
          List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp x.property)
        rw [w.length_support] at hlt; exact hlt⟩
      left_inv := fun i ↦ Fin.ext <| by
        dsimp only
        have hi : i.val < w.support.length := by rw [w.length_support]; exact i.isLt
        rw [← w.support_getElem_eq_getVert hi]
        exact List.Nodup.idxOf_getElem hw_path.support_nodup i.val hi
      right_inv := fun x ↦ Subtype.ext <| by
        dsimp only
        have hx : x.val ∈ w.support := List.mem_toFinset.mp x.property
        have hlt : w.support.idxOf x.val < w.support.length :=
          List.idxOf_lt_length_iff.mpr hx
        rw [← w.support_getElem_eq_getVert hlt]
        exact List.getElem_idxOf hlt
      map_rel_iff' := fun {a b} ↦ by
        rw [SimpleGraph.induce_adj, SimpleGraph.pathGraph_adj]
        constructor
        · intro hadj
          have h1 : G.dist (w.getVert a.val) (w.getVert b.val) = 1 :=
            SimpleGraph.dist_eq_one_iff_adj.mpr hadj
          have hda := hdist a.val (by omega)
          have hdb := hdist b.val (by omega)
          have hne : a.val ≠ b.val := fun he ↦ by
            have h' : G.Adj (w.getVert a.val) (w.getVert b.val) := hadj
            exact G.loopless.irrefl (w.getVert b.val) (he ▸ h')
          have ht1 : G.dist u (w.getVert b.val) ≤
              G.dist u (w.getVert a.val) + G.dist (w.getVert a.val) (w.getVert b.val) :=
            (hd u (w.getVert a.val)).dist_triangle_left (w.getVert b.val)
          have ht2 : G.dist u (w.getVert a.val) ≤
              G.dist u (w.getVert b.val) + G.dist (w.getVert b.val) (w.getVert a.val) :=
            (hd u (w.getVert b.val)).dist_triangle_left (w.getVert a.val)
          rw [SimpleGraph.dist_comm (G := G) (u := w.getVert b.val)] at ht2
          omega
        · rintro (h | h)
          · have := w.adj_getVert_succ (by omega : a.val < w.length)
            rwa [show a.val + 1 = b.val from h] at this
          · have := w.adj_getVert_succ (by omega : b.val < w.length)
            rw [show b.val + 1 = a.val from h] at this
            exact this.symm }
  have hle_sum : ∀ (V' : Type) [Fintype V'] [LinearOrder V'] (H : SimpleGraph V')
      [DecidableRel H.Adj],
      (poincarePoly k H).eval 1 =
        ∑ p ∈ Finset.range (Fintype.card V' + Fintype.card (OrderedEdge H) + 1),
          bettiNumber k H p := fun V' _ _ H _ ↦ by
    rw [poincarePoly, show ∀ q : Polynomial ℕ, q.eval 1 = Polynomial.evalRingHom 1 q from
      fun _ ↦ rfl, map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [Polynomial.eval_monomial]
  have heval_mono : (poincarePoly k (G.induce (S : Set V))).eval 1 ≤ (poincarePoly k G).eval 1 := by
    rw [hle_sum _ (G.induce (S : Set V)), hle_sum V G]
    have hcard : Fintype.card (S : Set V) + Fintype.card (OrderedEdge (G.induce (S : Set V))) ≤
        Fintype.card V + Fintype.card (OrderedEdge G) := by
      have hv : Fintype.card (S : Set V) ≤ Fintype.card V := Fintype.card_subtype_le _
      let emb : OrderedEdge (G.induce (S : Set V)) ↪ OrderedEdge G :=
        ⟨fun e ↦ ⟨(e.val.1.val, e.val.2.val), e.property.1, e.property.2⟩,
         fun e₁ e₂ h ↦ Subtype.ext (Prod.ext
           (Subtype.ext (congrArg (fun x : OrderedEdge G ↦ x.val.1) h))
           (Subtype.ext (congrArg (fun x : OrderedEdge G ↦ x.val.2) h)))⟩
      have he : Fintype.card (OrderedEdge (G.induce (S : Set V))) ≤
          Fintype.card (OrderedEdge G) := Fintype.card_le_of_embedding emb
      omega
    calc ∑ p ∈ Finset.range (Fintype.card (S : Set V) +
            Fintype.card (OrderedEdge (G.induce (S : Set V))) + 1),
            bettiNumber k (G.induce (S : Set V)) p
        ≤ ∑ p ∈ Finset.range (Fintype.card (S : Set V) +
            Fintype.card (OrderedEdge (G.induce (S : Set V))) + 1),
            bettiNumber k G p :=
          Finset.sum_le_sum fun p _ ↦ bettiNumber_mono_of_induce k G S p
      _ ≤ ∑ p ∈ Finset.range (Fintype.card V + Fintype.card (OrderedEdge G) + 1),
            bettiNumber k G p :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hfib := pathTotalBetti_eq_fib k (w.length + 1) (Nat.succ_pos _)
  rw [show w.length = G.diam from hw_len.trans huv] at hfib φ
  rw [show G.diam + 1 - 1 = G.diam by omega, show G.diam + 1 + 2 = G.diam + 3 by omega] at hfib
  rw [← hfib, poincarePoly_congr k _ _ φ]
  exact heval_mono

end Theorems

end DaniMainkar
