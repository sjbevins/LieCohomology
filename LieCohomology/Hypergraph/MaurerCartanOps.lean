/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.Hypergraph.MaurerCartan

/-!
# Vertex-deletion operators on the hypergraph Maurer–Cartan algebra

Defines the three vertex-deletion operators `mcMulVert` (`Δ_v`), `mcContractVert` (`θ_v`), and
`mcMulSingletonEdge` (`φ_v`) on `C^•(L(G))` and proves all six algebraic identities required by
Lemma 13 and Example 15 of Aldi–Bevins (2024) (`arXiv:2212.13608`).
-/

@[expose] public section

universe u

namespace Hypergraph

open DaniMainkarHypergraph

section VertexDeletionOps

variable (k : Type u) [Field k] {V : Type u} [LinearOrder V] (G : SimpleHypergraph V)

/-- Left multiplication `Δ_v : C^p(L(G)) → C^{p+1}(L(G))` by the odd generator `x_v^*`. -/
noncomputable def mcMulVert (v : V) (p : ℕ) : MCCochain k G p →ₗ[k] MCCochain k G (p + 1) :=
  Finsupp.lsum k fun m ↦ LinearMap.toSpanSingleton k _ <|
    if hv : v ∉ m.val.verts then
      (-1 : k) ^ (ltCount m.val.verts v) •
        Finsupp.single ⟨⟨insert v m.val.verts, m.val.edges, m.val.even_le_one⟩, by
          dsimp only [MCMonomial.deg]
          rw [Finset.card_insert_of_notMem hv]
          have := m.property; dsimp only [MCMonomial.deg] at this; omega⟩ 1
    else 0

/-- Evaluation of `mcMulVert` on a basis element. -/
@[simp] lemma mcMulVert_single (v : V) {p : ℕ} (m : MCCochainIdx G p) (c : k) :
    mcMulVert k G v p (Finsupp.single m c) =
      if hv : v ∉ m.val.verts then
        (c * (-1 : k) ^ (ltCount m.val.verts v)) •
          Finsupp.single ⟨⟨insert v m.val.verts, m.val.edges, m.val.even_le_one⟩, by
            dsimp only [MCMonomial.deg]
            rw [Finset.card_insert_of_notMem hv]
            have := m.property; dsimp only [MCMonomial.deg] at this; omega⟩ 1
      else 0 := by
  simp only [mcMulVert, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
  split_ifs <;> simp

/-- Left contraction `θ_v = ∂/∂x_v^* : C^{p+1}(L(G)) → C^p(L(G))`. -/
noncomputable def mcContractVert (v : V) (p : ℕ) :
    MCCochain k G (p + 1) →ₗ[k] MCCochain k G p :=
  Finsupp.lsum k fun m ↦ LinearMap.toSpanSingleton k _ <|
    if hv : v ∈ m.val.verts then
      (-1 : k) ^ (ltCount (m.val.verts.erase v) v) •
        Finsupp.single ⟨⟨m.val.verts.erase v, m.val.edges, m.val.even_le_one⟩, by
          dsimp only [MCMonomial.deg]
          have hpos : 1 ≤ m.val.verts.card := Finset.card_pos.mpr ⟨v, hv⟩
          rw [Finset.card_erase_of_mem hv]
          have := m.property; dsimp only [MCMonomial.deg] at this; omega⟩ 1
    else 0

/-- Evaluation of `mcContractVert` on a basis element. -/
@[simp] lemma mcContractVert_single (v : V) {p : ℕ} (m : MCCochainIdx G (p + 1)) (c : k) :
    mcContractVert k G v p (Finsupp.single m c) =
      if hv : v ∈ m.val.verts then
        (c * (-1 : k) ^ (ltCount (m.val.verts.erase v) v)) •
          Finsupp.single ⟨⟨m.val.verts.erase v, m.val.edges, m.val.even_le_one⟩, by
            dsimp only [MCMonomial.deg]
            have hpos : 1 ≤ m.val.verts.card := Finset.card_pos.mpr ⟨v, hv⟩
            rw [Finset.card_erase_of_mem hv]
            have := m.property; dsimp only [MCMonomial.deg] at this; omega⟩ 1
      else 0 := by
  simp only [mcContractVert, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
  split_ifs <;> simp

/-- Multiplication `φ_v : C^p(L(G)) → C^p(L(G))` by the even degree-`0` variable `x_{ {v} }^*`. -/
noncomputable def mcMulSingletonEdge (v : V) (hv : ({v} : Finset V) ∈ G.edges) (p : ℕ) :
    MCCochain k G p →ₗ[k] MCCochain k G p := by
  classical
  let ev : G.Edge := ⟨{v}, hv⟩
  refine Finsupp.lsum k fun m ↦ LinearMap.toSpanSingleton k _ ?_
  exact Finsupp.single ⟨⟨m.val.verts, m.val.edges + Finsupp.single ev 1, fun e he ↦ by
    have hne : e ≠ ev := fun h ↦ by
      have : Even (1 : ℕ) := by
        rw [← Finset.card_singleton v]; change Even ev.val.card; rwa [← h]
      exact Nat.not_even_one this
    simp [add_apply, Finsupp.single_eq_of_ne hne, m.val.even_le_one e he]⟩, by
    dsimp only [MCMonomial.deg]
    rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      Finsupp.sum_single_index (zero_mul _)]
    have h1 : (ev.val.card - 1) = 0 := by simp [ev]
    rw [h1, mul_zero, add_zero]
    exact m.property⟩ 1

omit [LinearOrder V] in
/-- Evaluation of `mcMulSingletonEdge` on a basis element. -/
@[simp] lemma mcMulSingletonEdge_single (v : V) (hv : ({v} : Finset V) ∈ G.edges) {p : ℕ}
    (m : MCCochainIdx G p) (c : k) :
    mcMulSingletonEdge k G v hv p (Finsupp.single m c) =
      c • Finsupp.single ⟨⟨m.val.verts, m.val.edges + Finsupp.single ⟨{v}, hv⟩ 1, fun e he ↦ by
        classical
        have hne : e ≠ ⟨{v}, hv⟩ := fun h ↦ by
          have : Even (1 : ℕ) := by
            rw [← Finset.card_singleton v]; change Even (⟨{v}, hv⟩ : G.Edge).val.card; rwa [← h]
          exact Nat.not_even_one this
        simp [add_apply, Finsupp.single_eq_of_ne hne, m.val.even_le_one e he]⟩, by
        classical
        dsimp only [MCMonomial.deg]
        rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
          Finsupp.sum_single_index (zero_mul _)]
        simp only [Finset.card_singleton, Nat.sub_self, mul_zero, add_zero]
        exact m.property⟩ 1 := by
  simp [mcMulSingletonEdge]

/-- Identity 1b: `θ_v p ∘ θ_v (p+1) = 0`. -/
lemma mcContractVert_comp_mcContractVert (v : V) (p : ℕ) :
    (mcContractVert k G v p).comp (mcContractVert k G v (p + 1)) = 0 := by
  refine Finsupp.lhom_ext' fun m ↦ LinearMap.ext fun c ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply,
    mcContractVert_single]
  split_ifs with hv
  · rw [map_smul, mcContractVert_single, dite_eq_right (by simp)]
    exact smul_zero _
  · rw [map_zero]

/-- Identity 1: `Δ_v ∘ Δ_v = 0`. -/
lemma mcMulVert_comp_mcMulVert (v : V) (p : ℕ) :
    (mcMulVert k G v (p + 1)).comp (mcMulVert k G v p) = 0 := by
  refine Finsupp.lhom_ext' fun m ↦ LinearMap.ext fun c ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply, mcMulVert_single]
  split_ifs with hv
  · rw [map_zero]
  · rw [map_smul, mcMulVert_single, dite_eq_right (by simp)]
    exact smul_zero _

/-- Identity 2a: `θ_v 0 ∘ Δ_v 0 = id`. -/
lemma mcContractVert_comp_mcMulVert_zero (v : V) :
    (mcContractVert k G v 0).comp (mcMulVert k G v 0) = LinearMap.id := by
  refine Finsupp.lhom_ext' fun m ↦ LinearMap.ext fun c ↦ ?_
  have hemp : m.val.verts = ∅ := by
    have := m.property; dsimp only [MCMonomial.deg] at this
    exact Finset.card_eq_zero.mp (by omega)
  have hnot : v ∉ m.val.verts := by simp [hemp]
  simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply, mcMulVert_single,
    dite_eq_left hnot, map_smul, mcContractVert_single,
    dite_eq_left (Finset.mem_insert_self v m.val.verts), smul_smul]
  have hpow : (-1 : k) ^ ltCount m.val.verts v *
      (-1 : k) ^ ltCount ((insert v m.val.verts).erase v) v = 1 := by
    rw [Finset.erase_insert hnot, ← pow_add, ← two_mul, pow_mul]; norm_num
  have hcoef : c * (-1 : k) ^ ltCount m.val.verts v *
      (1 * (-1 : k) ^ ltCount ((insert v m.val.verts).erase v) v) = c := by
    rw [one_mul, mul_assoc, hpow, mul_one]
  rw [hcoef]
  have hidx : ∀ hp, (⟨⟨(insert v m.val.verts).erase v, m.val.edges, m.val.even_le_one⟩, hp⟩ :
      MCCochainIdx G 0) = m := fun _ ↦ Subtype.ext (MCMonomial.ext (Finset.erase_insert hnot) rfl)
  rw [hidx _, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Identity 2b: `θ_v (p+1) ∘ Δ_v (p+1) + Δ_v p ∘ θ_v p = id`. -/
lemma mcContractVert_comp_mcMulVert_add (v : V) (p : ℕ) :
    (mcContractVert k G v (p + 1)).comp (mcMulVert k G v (p + 1)) +
      (mcMulVert k G v p).comp (mcContractVert k G v p) = LinearMap.id := by
  refine Finsupp.lhom_ext' fun m ↦ LinearMap.ext fun c ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply,
    mcMulVert_single, mcContractVert_single]
  by_cases hv : v ∈ m.val.verts
  · have hnot : ¬(v ∉ m.val.verts) := not_not.mpr hv
    rw [dite_eq_right hnot, dite_eq_left hv, map_zero, zero_add, map_smul, mcMulVert_single,
      dite_eq_left (Finset.notMem_erase v m.val.verts), smul_smul]
    have hpow : (-1 : k) ^ ltCount (m.val.verts.erase v) v *
        (-1 : k) ^ ltCount (m.val.verts.erase v) v = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hcoef : c * (-1 : k) ^ ltCount (m.val.verts.erase v) v *
        (1 * (-1 : k) ^ ltCount (m.val.verts.erase v) v) = c := by
      rw [one_mul, mul_assoc, hpow, mul_one]
    have hidx : ∀ hp, (⟨⟨insert v (m.val.verts.erase v), m.val.edges, m.val.even_le_one⟩, hp⟩ :
        MCCochainIdx G (p + 1)) = m :=
      fun _ ↦ Subtype.ext (MCMonomial.ext (Finset.insert_erase hv) rfl)
    rw [hcoef, hidx _, Finsupp.smul_single, smul_eq_mul, mul_one]
  · rw [dite_eq_left hv, dite_eq_right hv, map_zero, add_zero, map_smul, mcContractVert_single,
      dite_eq_left (Finset.mem_insert_self v m.val.verts), smul_smul]
    have hpow : (-1 : k) ^ ltCount m.val.verts v *
        (-1 : k) ^ ltCount ((insert v m.val.verts).erase v) v = 1 := by
      rw [Finset.erase_insert hv, ← pow_add, ← two_mul, pow_mul]; norm_num
    have hcoef : c * (-1 : k) ^ ltCount m.val.verts v *
        (1 * (-1 : k) ^ ltCount ((insert v m.val.verts).erase v) v) = c := by
      rw [one_mul, mul_assoc, hpow, mul_one]
    have hidx : ∀ hp, (⟨⟨(insert v m.val.verts).erase v, m.val.edges, m.val.even_le_one⟩, hp⟩ :
        MCCochainIdx G (p + 1)) = m :=
      fun _ ↦ Subtype.ext (MCMonomial.ext (Finset.erase_insert hv) rfl)
    rw [hcoef, hidx _, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Identity 3: `d (p+1) ∘ Δ_v p + Δ_v (p+1) ∘ d p = 0`. -/
lemma mcDiff_comp_mcMulVert_add (v : V) (p : ℕ) :
    (mcDiff k G (p + 1)).comp (mcMulVert k G v p) +
      (mcMulVert k G v (p + 1)).comp (mcDiff k G p) = 0 := by
  classical
  refine Finsupp.lhom_ext' fun m ↦ LinearMap.ext fun c ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply,
    mcMulVert_single, mcDiff_single]
  by_cases hv : v ∈ m.val.verts
  · rw [dite_eq_right (not_not.mpr hv), map_zero, zero_add, map_smul, smul_eq_zero]
    right; unfold mcDiffBasis; rw [map_sum]
    refine Finset.sum_eq_zero fun ⟨e, he⟩ _ ↦ ?_
    dsimp only
    split_ifs with hd
    · rw [map_smul, mcMulVert_single, dite_eq_right (by simp [hv]), smul_zero]
    · rw [map_zero]
  · rw [dite_eq_left hv, map_smul, map_smul, mcDiff_single, one_smul,
      mul_smul, ← smul_add, smul_eq_zero]
    right; unfold mcDiffBasis; rw [Finset.smul_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ⟨e, he⟩ _ ↦ ?_
    dsimp only
    by_cases hve : v ∈ e.val
    · have hnd : ¬Disjoint (insert v m.val.verts) e.val := fun hd ↦
        Finset.disjoint_left.mp hd (Finset.mem_insert_self v _) hve
      rw [dite_eq_right hnd, smul_zero, zero_add]
      split_ifs with hd
      · rw [map_smul, mcMulVert_single, dite_eq_right (by simp [hve]), smul_zero]
      · rw [map_zero]
    · by_cases hd : Disjoint m.val.verts e.val
      · have hd' : Disjoint (insert v m.val.verts) e.val :=
          Finset.disjoint_insert_left.mpr ⟨hve, hd⟩
        rw [dite_eq_left hd', dite_eq_left hd, map_smul, mcMulVert_single,
          dite_eq_left (by simp [hv, hve]), smul_smul, smul_smul]
        have hidx : ∀ hp₁ hp₂,
            (⟨⟨insert v (m.val.verts ∪ e.val), edgeDec m.val.edges e,
              fun e' he' ↦ le_trans (Nat.sub_le _ _) (m.val.even_le_one e' he')⟩, hp₁⟩ :
              MCCochainIdx G (p + 2)) =
            ⟨⟨insert v m.val.verts ∪ e.val, edgeDec m.val.edges e,
              fun e' he' ↦ le_trans (Nat.sub_le _ _) (m.val.even_le_one e' he')⟩, hp₂⟩ :=
          fun _ _ ↦ Subtype.ext (MCMonomial.ext (by ext w; simp [or_comm]) rfl)
        have hdeg1 : (⟨insert v (m.val.verts ∪ e.val), edgeDec m.val.edges e,
            fun e' he' ↦ le_trans (Nat.sub_le _ _) (m.val.even_le_one e' he')⟩ :
            MCMonomial G).deg = p + 2 := by
          dsimp only [MCMonomial.deg]
          rw [Finset.card_insert_of_notMem (by simp [hv, hve])]
          have hst := deg_diff_step m.val e he hd
          have hm_deg := m.property
          dsimp only [MCMonomial.deg] at hst hm_deg; omega
        have hdeg2 : (⟨insert v m.val.verts ∪ e.val, edgeDec m.val.edges e,
            fun e' he' ↦ le_trans (Nat.sub_le _ _) (m.val.even_le_one e' he')⟩ :
            MCMonomial G).deg = p + 2 := by
          rw [show insert v m.val.verts ∪ e.val = insert v (m.val.verts ∪ e.val) by
            ext w; simp [or_comm]]
          exact hdeg1
        rw [hidx hdeg1 hdeg2, ← add_smul]
        have hlt_u : ltCount (m.val.verts ∪ e.val) v = ltCount m.val.verts v + ltCount e.val v := by
          unfold ltCount; rw [Finset.filter_union, Finset.card_union_of_disjoint]
          exact Finset.disjoint_left.mpr fun a h1 h2 ↦
            Finset.disjoint_left.mp hd (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
        have hinv_i : invCount (insert v m.val.verts) e.val =
            invCount m.val.verts e.val + ltCount e.val v := by
          rw [show insert v m.val.verts = {v} ∪ m.val.verts by ext; simp,
            invCount_union_left (by simp [hv]), add_comm]
          congr 1; unfold invCount ltCount
          refine Finset.card_bij (fun p _ ↦ p.2)
            (fun ⟨a, b⟩ hp ↦ by
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp ⊢
              exact ⟨hp.1.2, hp.1.1 ▸ hp.2⟩)
            (fun ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hb ↦ by
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at h1 h2
              exact Prod.ext (h1.1.1.trans h2.1.1.symm) hb)
            (fun b hb ↦ by
              simp only [Finset.mem_filter] at hb
              exact ⟨(v, b), Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self v, hb.1⟩, hb.2⟩, rfl⟩)
        have hsucc : ltCount m.val.verts v +
            diffSignExp ⟨insert v m.val.verts, m.val.edges, m.val.even_le_one⟩ e =
            (diffSignExp m.val e + ltCount (m.val.verts ∪ e.val) v) + 1 := by
          dsimp only [diffSignExp]
          rw [Finset.card_insert_of_notMem hv, hinv_i, hlt_u]; omega
        have hfac : (-1 : k) ^ ltCount m.val.verts v *
            ((m.val.edges e : k) * (-1 : k) ^
              diffSignExp ⟨insert v m.val.verts, m.val.edges, m.val.even_le_one⟩ e) +
            (m.val.edges e : k) * (-1 : k) ^ diffSignExp m.val e *
              (1 * (-1 : k) ^ ltCount (m.val.verts ∪ e.val) v) = 0 := by
          rw [one_mul]
          have hsum_pow : (-1 : k) ^ (ltCount m.val.verts v +
              diffSignExp ⟨insert v m.val.verts, m.val.edges, m.val.even_le_one⟩ e) +
              (-1 : k) ^ (diffSignExp m.val e + ltCount (m.val.verts ∪ e.val) v) = 0 := by
            rw [hsucc, pow_succ]; ring
          calc (-1 : k) ^ ltCount m.val.verts v *
                ((m.val.edges e : k) * (-1 : k) ^
                  diffSignExp ⟨insert v m.val.verts, m.val.edges, m.val.even_le_one⟩ e) +
                (m.val.edges e : k) * (-1 : k) ^ diffSignExp m.val e *
                  (-1 : k) ^ ltCount (m.val.verts ∪ e.val) v
              = (m.val.edges e : k) * ((-1 : k) ^ (ltCount m.val.verts v +
                  diffSignExp ⟨insert v m.val.verts, m.val.edges, m.val.even_le_one⟩ e) +
                  (-1 : k) ^ (diffSignExp m.val e + ltCount (m.val.verts ∪ e.val) v)) := by
                rw [pow_add, pow_add]; ring
            _ = 0 := by rw [hsum_pow, mul_zero]
        rw [hfac, zero_smul]
      · have hnd' : ¬Disjoint (insert v m.val.verts) e.val := fun h ↦
          hd (Finset.disjoint_insert_left.mp h).2
        rw [dite_eq_right hnd', dite_eq_right hd, smul_zero, map_zero, add_zero]

omit [LinearOrder V] in
/-- Removing one copy of `e` after adding one copy of `e` gives back the multiplicity vector. -/
private lemma edgeDec_add_single_self (μ : G.Edge →₀ ℕ) (e : G.Edge) :
    edgeDec (μ + Finsupp.single e 1) e = μ := by
  ext e'; simp

omit [LinearOrder V] in
/-- Adding a copy of `ev` commutes with removing a copy of a different edge `e`. -/
private lemma edgeDec_add_single_comm (μ : G.Edge →₀ ℕ) {e ev : G.Edge} (hne : e ≠ ev) :
    edgeDec μ e + Finsupp.single ev 1 = edgeDec (μ + Finsupp.single ev 1) e := by
  classical
  ext e'; by_cases h1 : e' = ev
  · subst h1
    simp [edgeDec_apply, add_apply, Finsupp.single_eq_of_ne hne.symm]
  · by_cases h2 : e' = e
    · subst h2
      simp [edgeDec_apply, add_apply, Finsupp.single_eq_of_ne h1]
    · simp [edgeDec_apply, add_apply, h1, h2]

/-- Adding a copy of an odd-sized edge `ev` does not change the sign exponent `diffSignExp`. -/
private lemma diffSignExp_add_single_odd (m : MCMonomial G) (ev : G.Edge)
    (hodd : ¬Even ev.val.card)
    (h : ∀ e : G.Edge, Even e.val.card → (m.edges + Finsupp.single ev 1 : G.Edge →₀ ℕ) e ≤ 1)
    (e : G.Edge) :
    diffSignExp ⟨m.verts, m.edges + Finsupp.single ev 1, h⟩ e = diffSignExp m e := by
  classical
  have hsupp_eq : (m.edges + Finsupp.single ev 1).support = insert ev m.edges.support := by
    ext e; simp only [Finsupp.mem_support_iff, Finset.mem_insert, add_apply]
    by_cases h : e = ev
    · subst h; simp
    · simp [h]
  dsimp only [diffSignExp]
  congr 1; split_ifs with hev
  · unfold evenLtCount; congr 1; ext e'
    simp only [Finset.mem_filter, hsupp_eq, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hm, h1, h2⟩
      · exact (hodd h1).elim
      · exact ⟨hm, h1, h2⟩
    · rintro ⟨hm, h1, h2⟩; exact ⟨Or.inr hm, h1, h2⟩
  · rfl

/-- For `v ∉ m.verts`, the sign `(-1) ^ diffSignExp m {v}` equals `(-1) ^ ltCount m.verts v`. -/
private lemma neg_one_pow_diffSignExp_singleton (m : MCMonomial G) {v : V}
    (hv : ({v} : Finset V) ∈ G.edges) (hvm : v ∉ m.verts) :
    (-1 : k) ^ diffSignExp m ⟨{v}, hv⟩ = (-1 : k) ^ ltCount m.verts v := by
  have hodd : ¬Even (⟨{v}, hv⟩ : G.Edge).val.card := by simp
  have hpar := invCount_singleton_right hvm
  have hsum_par : (diffSignExp m ⟨{v}, hv⟩ + ltCount m.verts v) % 2 = 0 := by
    dsimp only [diffSignExp]; rw [ite_eq_right hodd]; omega
  have hmod : diffSignExp m ⟨{v}, hv⟩ % 2 = ltCount m.verts v % 2 := by omega
  rw [← Nat.div_add_mod (diffSignExp m ⟨{v}, hv⟩) 2, ← Nat.div_add_mod (ltCount m.verts v) 2,
    hmod, pow_add, pow_add, pow_mul, pow_mul]; norm_num

/-- Identity 4: `d p ∘ φ_v p - φ_v (p+1) ∘ d p = Δ_v p` when `{v} ∈ G.edges`. -/
lemma mcDiff_comp_mcMulSingletonEdge_sub (v : V) (hv : ({v} : Finset V) ∈ G.edges) (p : ℕ) :
    (mcDiff k G p).comp (mcMulSingletonEdge k G v hv p) -
      (mcMulSingletonEdge k G v hv (p + 1)).comp (mcDiff k G p) = mcMulVert k G v p := by
  classical
  let ev : G.Edge := ⟨{v}, hv⟩
  have hodd_ev : ¬Even ev.val.card := by simp [ev]
  refine Finsupp.lhom_ext' fun m ↦ LinearMap.ext fun c ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
    mcMulSingletonEdge_single, map_smul, mcDiff_single, one_smul, mcMulVert_single]
  let m' : MCMonomial G := ⟨m.val.verts, m.val.edges + Finsupp.single ev 1, fun e he ↦ by
    have hne : e ≠ ev := fun h ↦ hodd_ev (h ▸ he)
    simp [add_apply, Finsupp.single_eq_of_ne hne, m.val.even_le_one e he]⟩
  have m'Deg : m'.deg = p := by
    dsimp only [m', MCMonomial.deg]
    rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      Finsupp.sum_single_index (zero_mul _)]
    simp only [ev, Finset.card_singleton, Nat.sub_self, mul_zero, add_zero]
    exact m.property
  have hcore : mcDiffBasis k G ⟨m', m'Deg⟩ -
      mcMulSingletonEdge k G v hv (p + 1) (mcDiffBasis k G m) =
      if hv' : v ∉ m.val.verts then
        (-1 : k) ^ ltCount m.val.verts v •
          Finsupp.single ⟨⟨insert v m.val.verts, m.val.edges, m.val.even_le_one⟩, by
            dsimp only [MCMonomial.deg]
            rw [Finset.card_insert_of_notMem hv']
            have := m.property; dsimp only [MCMonomial.deg] at this; omega⟩ 1
      else 0 := by
    unfold mcDiffBasis; rw [map_sum]
    have hsupp_eq : m'.edges.support = insert ev m.val.edges.support := by
      ext e; simp only [Finsupp.mem_support_iff, Finset.mem_insert, m', add_apply]
      by_cases h : e = ev
      · subst h; simp
      · simp [h]
    have hsign_eq : ∀ e : G.Edge, diffSignExp m' e = diffSignExp m.val e :=
      diffSignExp_add_single_odd G m.val ev hodd_ev _
    have hsub_add : ∀ e : G.Edge, e ≠ ev →
        edgeDec m.val.edges e + Finsupp.single ev 1 =
        edgeDec (m.val.edges + Finsupp.single ev 1) e := fun _ hne ↦
      edgeDec_add_single_comm G m.val.edges hne
    have hdiff_tail : ∀ (e : G.Edge) (he : e ∈ m.val.edges.support) (hne : e ≠ ev),
        ∀ (he' : e ∈ m'.edges.support),
        (if hd : Disjoint m'.verts e.val then
          ((m'.edges e : k) * (-1 : k) ^ diffSignExp m' e) •
            Finsupp.single ⟨⟨m'.verts ∪ e.val, edgeDec m'.edges e, fun e' h ↦
              le_trans (Nat.sub_le _ _) (m'.even_le_one e' h)⟩,
              (deg_diff_step m' e he' hd).trans (congrArg (· + 1) m'Deg)⟩ 1 else 0) =
        mcMulSingletonEdge k G v hv (p + 1)
          (if hd : Disjoint m.val.verts e.val then
            ((m.val.edges e : k) * (-1 : k) ^ diffSignExp m.val e) •
              Finsupp.single ⟨⟨m.val.verts ∪ e.val, edgeDec m.val.edges e, fun e' h ↦
                le_trans (Nat.sub_le _ _) (m.val.even_le_one e' h)⟩,
                (deg_diff_step m.val e he hd).trans (congrArg (· + 1) m.property)⟩ 1 else 0) :=
      fun e _ hne _ ↦ by
        split_ifs with hd
        · rw [map_smul, mcMulSingletonEdge_single, one_smul]
          have hme : m'.edges e = m.val.edges e := by
            simp [m', add_apply, Finsupp.single_eq_of_ne hne]
          rw [hme, hsign_eq e]
          congr 1; congr 1; apply Subtype.ext; apply MCMonomial.ext
          · rfl
          · exact (hsub_add e hne).symm
        · rw [map_zero]
    let f1 : G.Edge → MCCochain k G (p + 1) := fun e ↦
      if he' : e ∈ m'.edges.support then
        if hd : Disjoint m'.verts e.val then
          ((m'.edges e : k) * (-1 : k) ^ diffSignExp m' e) •
            Finsupp.single ⟨⟨m'.verts ∪ e.val, edgeDec m'.edges e, fun e' h ↦
              le_trans (Nat.sub_le _ _) (m'.even_le_one e' h)⟩,
              (deg_diff_step m' e he' hd).trans (congrArg (· + 1) m'Deg)⟩ 1
        else 0
      else 0
    let f2 : G.Edge → MCCochain k G (p + 1) := fun e ↦
      if he : e ∈ m.val.edges.support then
        mcMulSingletonEdge k G v hv (p + 1)
          (if hd : Disjoint m.val.verts e.val then
            ((m.val.edges e : k) * (-1 : k) ^ diffSignExp m.val e) •
              Finsupp.single ⟨⟨m.val.verts ∪ e.val, edgeDec m.val.edges e, fun e' h ↦
                le_trans (Nat.sub_le _ _) (m.val.even_le_one e' h)⟩,
                (deg_diff_step m.val e he hd).trans (congrArg (· + 1) m.property)⟩ 1
          else 0)
      else 0
    have hsum1 : (∑ x ∈ m'.edges.support.attach,
        if hd : Disjoint m'.verts x.val.val then
          ((m'.edges x.val : k) * (-1 : k) ^ diffSignExp m' x.val) •
            Finsupp.single ⟨⟨m'.verts ∪ x.val.val, edgeDec m'.edges x.val, fun e' h ↦
              le_trans (Nat.sub_le _ _) (m'.even_le_one e' h)⟩,
              (deg_diff_step m' x.val x.property hd).trans (congrArg (· + 1) m'Deg)⟩ (1 : k)
        else 0) = ∑ e ∈ m'.edges.support, f1 e := by
      refine Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ x.property)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ ⟨⟨e, he⟩, Finset.mem_attach _ _, rfl⟩)
        (fun x _ ↦ by dsimp only [f1]; rw [dite_eq_left x.property])
    have hsum2 : (∑ x ∈ m.val.edges.support.attach,
        mcMulSingletonEdge k G v hv (p + 1)
          (if hd : Disjoint m.val.verts x.val.val then
            ((m.val.edges x.val : k) * (-1 : k) ^ diffSignExp m.val x.val) •
              Finsupp.single ⟨⟨m.val.verts ∪ x.val.val, edgeDec m.val.edges x.val, fun e' h ↦
                le_trans (Nat.sub_le _ _) (m.val.even_le_one e' h)⟩,
                (deg_diff_step m.val x.val x.property hd).trans
                  (congrArg (· + 1) m.property)⟩ (1 : k)
          else 0)) = ∑ e ∈ m.val.edges.support, f2 e := by
      refine Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ x.property)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ ⟨⟨e, he⟩, Finset.mem_attach _ _, rfl⟩)
        (fun x _ ↦ by dsimp only [f2]; rw [dite_eq_left x.property])
    have hrew : (∑ x ∈ m'.edges.support.attach,
        match x with
        | ⟨e, he⟩ => if hd : Disjoint m'.verts e.val then
            ((m'.edges e : k) * (-1 : k) ^ diffSignExp m' e) •
              Finsupp.single ⟨⟨m'.verts ∪ e.val, edgeDec m'.edges e, fun e' h ↦
                le_trans (Nat.sub_le _ _) (m'.even_le_one e' h)⟩,
                (deg_diff_step m' e he hd).trans (congrArg (· + 1) m'Deg)⟩ (1 : k)
          else 0) -
        (∑ x ∈ m.val.edges.support.attach,
        mcMulSingletonEdge k G v hv (p + 1)
          (match x with
          | ⟨e, he⟩ => if hd : Disjoint m.val.verts e.val then
              ((m.val.edges e : k) * (-1 : k) ^ diffSignExp m.val e) •
                Finsupp.single ⟨⟨m.val.verts ∪ e.val, edgeDec m.val.edges e, fun e' h ↦
                  le_trans (Nat.sub_le _ _) (m.val.even_le_one e' h)⟩,
                  (deg_diff_step m.val e he hd).trans (congrArg (· + 1) m.property)⟩ (1 : k)
            else 0)) =
        (∑ e ∈ m'.edges.support, f1 e) - (∑ e ∈ m.val.edges.support, f2 e) := by
      rw [← hsum1, ← hsum2]
    change (∑ x ∈ m'.edges.support.attach, _) - (∑ x ∈ m.val.edges.support.attach, _) = _
    rw [hrew]
    have hidx1 : ∀ hp₁ hp₂, (⟨⟨m.val.verts ∪ ev.val, edgeDec m'.edges ev,
        fun e' h ↦ le_trans (Nat.sub_le _ _) (m'.even_le_one e' h)⟩, hp₁⟩ :
        MCCochainIdx G (p + 1)) =
        ⟨⟨insert v m.val.verts, m.val.edges, m.val.even_le_one⟩, hp₂⟩ := fun _ _ ↦
      Subtype.ext (MCMonomial.ext (by ext w; simp [ev]) (edgeDec_add_single_self G _ _))
    have hp_ins (hv_not : v ∉ m.val.verts) :
        (⟨insert v m.val.verts, m.val.edges, m.val.even_le_one⟩ : MCMonomial G).deg = p + 1 := by
      dsimp only [MCMonomial.deg]; rw [Finset.card_insert_of_notMem hv_not]
      have := m.property; dsimp only [MCMonomial.deg] at this; omega
    by_cases hev_in : ev ∈ m.val.edges.support
    · have heq_s : m'.edges.support = m.val.edges.support := by
        rw [hsupp_eq, Finset.insert_eq_of_mem hev_in]
      rw [heq_s, ← Finset.sum_sub_distrib, Finset.sum_eq_single ev]
      · dsimp only [f1, f2]
        rw [dite_eq_left (heq_s.symm ▸ hev_in), dite_eq_left hev_in]
        by_cases hdisj : Disjoint m.val.verts ev.val
        · have hv_not : v ∉ m.val.verts := by simpa [ev] using hdisj
          rw [dite_eq_left hdisj, dite_eq_left hdisj, dite_eq_left hv_not,
            map_smul, mcMulSingletonEdge_single, one_smul]
          have hidx2 : ∀ hp₁ hp₂, (⟨⟨m.val.verts ∪ ev.val,
                edgeDec m.val.edges ev + Finsupp.single ev 1,
                fun e' h ↦ by
                  have hne : e' ≠ ev := fun heq ↦ hodd_ev (heq ▸ h)
                  simp [edgeDec_apply, add_apply, Finsupp.single_eq_of_ne hne,
                    m.val.even_le_one e' h]⟩, hp₁⟩ :
              MCCochainIdx G (p + 1)) =
              ⟨⟨insert v m.val.verts, m.val.edges, m.val.even_le_one⟩, hp₂⟩ := fun _ _ ↦
            Subtype.ext (MCMonomial.ext (by ext w; simp [ev]) (by
              ext e'; by_cases h : e' = ev
              · subst h
                have hpos : 1 ≤ m.val.edges ev :=
                  Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hev_in)
                simp only [edgeDec_apply, add_apply, Finsupp.single_eq_same]; omega
              · simp [edgeDec_apply, add_apply, h]))
          rw [hidx1 _ (hp_ins hv_not), hidx2 _ (hp_ins hv_not), ← sub_smul, hsign_eq ev]
          have hcoef : (m'.edges ev : k) - (m.val.edges ev : k) = 1 := by
            simp [m', add_apply, Nat.cast_add]
          have hpow : (-1 : k) ^ diffSignExp m.val ev = (-1 : k) ^ ltCount m.val.verts v :=
            neg_one_pow_diffSignExp_singleton k G m.val hv hv_not
          rw [show (m'.edges ev : k) * (-1 : k) ^ diffSignExp m.val ev -
              (m.val.edges ev : k) * (-1 : k) ^ diffSignExp m.val ev =
              ((m'.edges ev : k) - (m.val.edges ev : k)) * (-1 : k) ^ diffSignExp m.val ev by ring,
            hcoef, one_mul, hpow]
        · have hv_in : v ∈ m.val.verts := by simpa [ev] using hdisj
          rw [dite_eq_right hdisj, dite_eq_right hdisj, dite_eq_right (not_not.mpr hv_in),
            map_zero, sub_self]
      · intro e he hne
        dsimp only [f1, f2]
        rw [dite_eq_left (heq_s.symm ▸ he), dite_eq_left he]
        exact sub_eq_zero.mpr (hdiff_tail e he hne (heq_s.symm ▸ he))
      · intro h; exact absurd hev_in h
    · have hnotin : ev ∉ m.val.edges.support := hev_in
      rw [hsupp_eq, Finset.sum_insert hnotin, add_sub_assoc]
      have htail : (∑ e ∈ m.val.edges.support, f1 e) - (∑ e ∈ m.val.edges.support, f2 e) = 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun e he ↦ ?_
        have he' : e ∈ m'.edges.support := by rw [hsupp_eq]; exact Finset.mem_insert_of_mem he
        dsimp only [f1, f2]; rw [dite_eq_left he', dite_eq_left he]
        exact sub_eq_zero.mpr (hdiff_tail e he (fun h ↦ hnotin (h ▸ he)) he')
      rw [htail, add_zero]
      have hev' : ev ∈ m'.edges.support := by rw [hsupp_eq]; exact Finset.mem_insert_self _ _
      dsimp only [f1]; rw [dite_eq_left hev']
      by_cases hdisj : Disjoint m.val.verts ev.val
      · have hv_not : v ∉ m.val.verts := by simpa [ev] using hdisj
        rw [dite_eq_left hdisj, dite_eq_left hv_not]
        have hm_ev0 : m.val.edges ev = 0 := Finsupp.notMem_support_iff.mp hnotin
        have hm'_ev1 : m'.edges ev = 1 := by simp [m', add_apply, hm_ev0]
        have hpow : (-1 : k) ^ diffSignExp m' ev = (-1 : k) ^ ltCount m.val.verts v :=
          (congrArg _ (hsign_eq ev)).trans
            (neg_one_pow_diffSignExp_singleton k G m.val hv hv_not)
        rw [hidx1 _ (hp_ins hv_not), hm'_ev1, Nat.cast_one, one_mul, hpow]
      · have hv_in : v ∈ m.val.verts := by simpa [ev] using hdisj
        rw [dite_eq_right hdisj, dite_eq_right (not_not.mpr hv_in)]
  rw [← smul_sub, hcore]
  split_ifs <;> simp [mul_smul]

/-- Identity 5: `θ_v p ∘ φ_v (p+1) = φ_v p ∘ θ_v p`. -/
lemma mcContractVert_comp_mcMulSingletonEdge (v : V) (hv : ({v} : Finset V) ∈ G.edges) (p : ℕ) :
    (mcContractVert k G v p).comp (mcMulSingletonEdge k G v hv (p + 1)) =
      (mcMulSingletonEdge k G v hv p).comp (mcContractVert k G v p) := by
  refine Finsupp.lhom_ext' fun m ↦ LinearMap.ext fun c ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mcMulSingletonEdge_single, map_smul,
    mcContractVert_single]
  split_ifs <;> simp

/-- Identity 6: `Δ_v p ∘ φ_v p = φ_v (p+1) ∘ Δ_v p`. -/
lemma mcMulVert_comp_mcMulSingletonEdge (v : V) (hv : ({v} : Finset V) ∈ G.edges) (p : ℕ) :
    (mcMulVert k G v p).comp (mcMulSingletonEdge k G v hv p) =
      (mcMulSingletonEdge k G v hv (p + 1)).comp (mcMulVert k G v p) := by
  refine Finsupp.lhom_ext' fun m ↦ LinearMap.ext fun c ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mcMulSingletonEdge_single, map_smul,
    mcMulVert_single]
  split_ifs <;> simp

end VertexDeletionOps

end Hypergraph
