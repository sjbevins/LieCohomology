/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.PathGraphs.Diff

/-!
# Top-generator decomposition and exterior-algebra helpers for path graphs

Provides the algebraic toolkit for the essential Dixmier decomposition of `HEss k n p`:
* evaluation formulas `derivGen_apply_eq`, `noGen_apply_eq`, and support preservation lemmas;
* exact 4-way decomposition `split_top_gen` and uniqueness `top_four_eq_zero_iff` with respect to
  the top vertex `vert (n - 1)` and top edge `edge (n - 2)`;
* differential identities `Q_mulGen_edge_eq`, `Q_mulGen_B`, `Q_mulGen_D`, `Q_top_four_eq`;
* multiplicity separation (`mult_of_mulVert_ess_pred`, `mult_of_mulVert_ess_pred2`) and
  predecessor support splitting (`split_ess_pred`);
* exactness descent `exact_of_mulB_exact`.
-/

@[expose] public section

namespace DaniMainkar.PathGraphs

variable {k : Type} [Field k]

lemma extAlg_eq_sum_support (α : ExtAlg k) :
    α = ∑ S ∈ α.support, α S • mono S := by
  conv_lhs => rw [← Finsupp.sum_single α]
  exact Finset.sum_congr rfl fun S _ ↦ by simp [mono]

lemma mulGen_mem_PathSub {n m p : ℕ} {U : Finset ℕ} {g : PathGen}
    (hm : m ≤ n) (hg : g.inPath n) {α : ExtAlg k} (hα : α ∈ PathSub k m U p) :
    mulGen g α ∈ PathSub k n (U ∪ g.verts) (p + 1) := by
  rw [extAlg_eq_sum_support α, map_sum]
  refine Submodule.sum_mem _ fun S hS ↦ ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  have ⟨hin, hsupp, hcard⟩ := hα S (Finsupp.mem_support_iff.mp hS)
  rw [mulGen_mono]
  by_cases hgS : g ∈ S
  · simp [hgS]
  · rw [ite_eq_right hgS]
    refine Submodule.smul_mem _ _ fun T hT ↦ ?_
    have hTeq : T = insert g S := by
      by_contra hne; apply hT; simp [mono, Ne.symm hne]
    subst hTeq
    refine ⟨fun x hx ↦ ?_, ?_, by rw [Finset.card_insert_of_notMem hgS, hcard]⟩
    · rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact hg
      · exact PathGen.inPath_mono hm (hin x hxS)
    · rw [monoSupp, Finset.biUnion_insert, ← monoSupp, hsupp, Finset.union_comm]

lemma mulGen_preserves_inPath {n : ℕ} {g : PathGen} (hg : g.inPath n) {α : ExtAlg k}
    (hα : ∀ S, α S ≠ 0 → monoInPath n S) :
    ∀ T, mulGen g α T ≠ 0 → monoInPath n T := by
  rw [extAlg_eq_sum_support α, map_sum]
  intro T hT
  rw [extAlg_sum_apply] at hT
  obtain ⟨S, hS, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
  rw [map_smul, mulGen_mono] at hnz
  split_ifs at hnz with hgS
  · simp at hnz
  · simp only [smul_apply, smul_eq_mul, mono, Finsupp.single_apply] at hnz
    split_ifs at hnz with heq
    · subst heq
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact hg
      · exact hα S (Finsupp.mem_support_iff.mp hS) x hxS
    · simp at hnz

lemma derivGen_apply_eq (g : PathGen) (α : ExtAlg k) (T : Finset PathGen) :
    derivGen g α T =
      if g ∈ T then 0 else (-1 : k) ^ (T.filter (· < g)).card * α (insert g T) := by
  conv_lhs => rw [extAlg_eq_sum_support α]
  rw [map_sum, extAlg_sum_apply]
  by_cases hgT : g ∈ T
  · rw [ite_eq_left hgT]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    rw [map_smul, derivGen_mono]
    split_ifs with hgS
    · simp only [smul_apply, smul_eq_mul, mono, Finsupp.single_apply]
      split_ifs with heq
      · exact absurd (heq ▸ hgT) (Finset.notMem_erase g S)
      · simp
    · simp
  · rw [ite_eq_right hgT]
    by_cases hins : insert g T ∈ α.support
    · rw [Finset.sum_eq_single (insert g T)]
      · rw [map_smul, derivGen_mono, ite_eq_left (Finset.mem_insert_self g T),
          Finset.erase_insert hgT]
        have hf : (insert g T).filter (· < g) = T.filter (· < g) := by
          rw [Finset.filter_insert, ite_eq_right (lt_irrefl g)]
        rw [hf]; simp [mono, mul_comm]
      · intro S _ hne
        rw [map_smul, derivGen_mono]
        split_ifs with hgS
        · simp only [smul_apply, smul_eq_mul, mono, Finsupp.single_apply]
          split_ifs with heq
          · exact absurd (Eq.symm (by rw [heq, Finset.insert_erase hgS])) hne
          · simp
        · simp
      · intro h; exact absurd hins h
    · rw [Finsupp.notMem_support_iff.mp hins, mul_zero]
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      rw [map_smul, derivGen_mono]
      split_ifs with hgS
      · simp only [smul_apply, smul_eq_mul, mono, Finsupp.single_apply]
        split_ifs with heq
        · exfalso; apply hins; rw [heq, Finset.insert_erase hgS]; exact hS
        · simp
      · simp

lemma noGen_apply_eq (g : PathGen) (α : ExtAlg k) (T : Finset PathGen) :
    noGen g α T = if g ∈ T then 0 else α T := by
  conv_lhs => rw [extAlg_eq_sum_support α]
  rw [map_sum, extAlg_sum_apply]
  by_cases hgT : g ∈ T
  · rw [ite_eq_left hgT]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    rw [map_smul, noGen_mono]
    split_ifs with hgS
    · simp
    · simp only [smul_apply, smul_eq_mul, mono, Finsupp.single_apply]
      split_ifs with heq
      · exact absurd (heq ▸ hgT) hgS
      · simp
  · rw [ite_eq_right hgT]
    by_cases hT : T ∈ α.support
    · rw [Finset.sum_eq_single T]
      · rw [map_smul, noGen_mono, ite_eq_right hgT]
        simp [mono]
      · intro S _ hne
        rw [map_smul, noGen_mono]
        split_ifs <;> simp [mono, hne]
      · intro h; exact absurd hT h
    · rw [Finsupp.notMem_support_iff.mp hT]
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      rw [map_smul, noGen_mono]
      split_ifs with hgS
      · simp
      · have hne : S ≠ T := fun h ↦ hT (h ▸ hS)
        simp [mono, hne]

lemma projMult_mem_PathSub {n p v m : ℕ} {U : Finset ℕ} {α : ExtAlg k}
    (hα : α ∈ PathSub k n U p) : projMult v m α ∈ PathSub k n U p := fun S hS ↦ by
  rw [projMult, projPred_apply] at hS
  split_ifs at hS
  · exact hα S hS
  · exact (hS rfl).elim

lemma noGen_eq_self_of_not_inPath {n : ℕ} {g : PathGen} (hg : ¬ g.inPath n)
    {α : ExtAlg k} (hα : ∀ S, α S ≠ 0 → monoInPath n S) : noGen g α = α := by
  ext T; rw [noGen_apply_eq]
  split_ifs with hT
  · symm; by_contra hne; exact hg (hα T hne g hT)
  · rfl

lemma derivGen_eq_zero_of_not_inPath {n : ℕ} {g : PathGen} (hg : ¬ g.inPath n)
    {α : ExtAlg k} (hα : ∀ S, α S ≠ 0 → monoInPath n S) : derivGen g α = 0 :=
  derivGen_of_noGen g α (noGen_eq_self_of_not_inPath hg hα)

lemma noGen_eq_self_of_not_in_supp {n p : ℕ} {U : Finset ℕ} {g : PathGen}
    (hg : ∃ v ∈ g.verts, v ∉ U) {α : ExtAlg k} (hα : α ∈ PathSub k n U p) :
    noGen g α = α := by
  obtain ⟨v, hvg, hvU⟩ := hg
  ext T; rw [noGen_apply_eq]
  split_ifs with hT
  · symm; by_contra hne
    exact hvU ((hα T hne).2.1 ▸ Finset.mem_biUnion.mpr ⟨g, hT, hvg⟩)
  · rfl

lemma Q_apply_card_zero (α : ExtAlg k) {T : Finset PathGen} (hT : T.card = 0) :
    Q α T = 0 := by
  rw [extAlg_eq_sum_support α, map_sum, extAlg_sum_apply]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  rw [map_smul, smul_apply, smul_eq_mul]
  suffices (Q (k := k) (mono S)) T = 0 by rw [this, mul_zero]
  by_contra hne
  have := (Q_mono_support_props hne).1
  omega

lemma noGen_inPath_pred {n : ℕ} (hn : 2 ≤ n) {α : ExtAlg k}
    (hα : ∀ S, α S ≠ 0 → monoInPath n S) :
    ∀ T, noGen (.vert (n - 1)) (noGen (.edge (n - 2)) α) T ≠ 0 → monoInPath (n - 1) T := by
  intro T hT
  rw [noGen_apply_eq] at hT; split_ifs at hT with hvT; · exact (hT rfl).elim
  rw [noGen_apply_eq] at hT; split_ifs at hT with heT; · exact (hT rfl).elim
  intro g hg
  have hgp := hα T hT g hg
  cases g with
  | vert i =>
    simp only [PathGen.inPath] at hgp ⊢
    have : i ≠ n - 1 := fun hi ↦ hvT (hi ▸ hg); omega
  | edge i =>
    simp only [PathGen.inPath] at hgp ⊢
    have : i ≠ n - 2 := fun hi ↦ heT (hi ▸ hg); omega

lemma noGen_derivGen_inPath_pred {n : ℕ} (hn : 2 ≤ n) {α : ExtAlg k}
    (hα : ∀ S, α S ≠ 0 → monoInPath n S) :
    (∀ T, noGen (.vert (n - 1)) (noGen (.edge (n - 2)) α) T ≠ 0 → monoInPath (n - 1) T) ∧
    (∀ T, derivGen (.vert (n - 1)) (noGen (.edge (n - 2)) α) T ≠ 0 → monoInPath (n - 1) T) ∧
    (∀ T, noGen (.vert (n - 1)) (derivGen (.edge (n - 2)) α) T ≠ 0 → monoInPath (n - 1) T) ∧
    (∀ T, derivGen (.edge (n - 2)) (derivGen (.vert (n - 1)) α) T ≠ 0 → monoInPath (n - 1) T) := by
  have hne : PathGen.vert (n - 1) ≠ PathGen.edge (n - 2) := fun h ↦ by cases h
  refine ⟨noGen_inPath_pred hn hα, ?_, ?_, ?_⟩
  · intro T hT
    have hvT : PathGen.vert (n - 1) ∉ T := fun h ↦ by
      rw [derivGen_apply_eq] at hT; simp [h] at hT
    have heT : PathGen.edge (n - 2) ∉ T := fun h ↦ by
      rw [derivGen_apply_eq, ite_eq_right hvT, noGen_apply_eq] at hT
      simp [Finset.mem_insert_of_mem h] at hT
    have hnz : α (insert (.vert (n - 1)) T) ≠ 0 := by
      rw [derivGen_apply_eq, ite_eq_right hvT, noGen_apply_eq,
        ite_eq_right (by simp [hne.symm, heT])] at hT
      exact fun hz ↦ hT (by rw [hz, mul_zero])
    intro g hg; have hgp := hα _ hnz g (Finset.mem_insert_of_mem hg)
    cases g with
    | vert i =>
      simp only [PathGen.inPath] at hgp ⊢; have : i ≠ n - 1 := fun hi ↦ hvT (hi ▸ hg); omega
    | edge i =>
      simp only [PathGen.inPath] at hgp ⊢; have : i ≠ n - 2 := fun hi ↦ heT (hi ▸ hg); omega
  · intro T hT
    have h1 := noGen_inPath_pred (k := k) hn (fun S hS ↦ by
      rw [derivGen_apply_eq] at hS; split_ifs at hS with he; · exact (hS rfl).elim
      have hnz : α (insert (.edge (n - 2)) S) ≠ 0 := fun hz ↦ hS (by rw [hz, mul_zero])
      intro x hx; exact hα _ hnz x (Finset.mem_insert_of_mem hx)) T
    refine h1 ?_
    rwa [derivGen_noGen_self]
  · intro T hT
    have h1 := noGen_inPath_pred (k := k) hn (fun S hS ↦ by
      rw [derivGen_apply_eq] at hS; split_ifs at hS with he; · exact (hS rfl).elim
      have hnz : derivGen (.vert (n - 1)) α (insert (.edge (n - 2)) S) ≠ 0 :=
        fun hz ↦ hS (by rw [hz, mul_zero])
      rw [derivGen_apply_eq] at hnz; split_ifs at hnz with hv; · exact (hnz rfl).elim
      have hnz' : α (insert (.vert (n - 1)) (insert (.edge (n - 2)) S)) ≠ 0 :=
        fun hz ↦ hnz (by rw [hz, mul_zero])
      intro x hx; exact hα _ hnz' x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))) T
    refine h1 ?_
    rwa [derivGen_noGen_self, noGen_derivGen_comm hne, derivGen_noGen_self]

/-- Exact 4-way decomposition of `α` with respect to `v = vert (n - 1)` and `e = edge (n - 2)`. -/
lemma split_top_gen (n : ℕ) (_hn : 2 ≤ n) (α : ExtAlg k) :
    let v := PathGen.vert (n - 1)
    let e := PathGen.edge (n - 2)
    α = noGen v (noGen e α) +
      mulGen v (derivGen v (noGen e α)) +
      mulGen e (noGen v (derivGen e α)) +
      mulGen v (mulGen e (derivGen e (derivGen v α))) := by
  intro v e
  have hne : v ≠ e := by simp [v, e]
  have h1 := noGen_add_mulGen_derivGen e α
  have h2 := noGen_add_mulGen_derivGen v (noGen e α)
  have h3 := noGen_add_mulGen_derivGen v (derivGen e α)
  calc α = noGen e α + mulGen e (derivGen e α) := h1.symm
    _ = (noGen v (noGen e α) + mulGen v (derivGen v (noGen e α))) +
          mulGen e (noGen v (derivGen e α) + mulGen v (derivGen v (derivGen e α))) := by
        rw [h2, h3]
    _ = noGen v (noGen e α) + mulGen v (derivGen v (noGen e α)) +
          mulGen e (noGen v (derivGen e α)) +
          mulGen e (mulGen v (derivGen v (derivGen e α))) := by
        rw [map_add]; abel
    _ = _ := by
        rw [mulGen_anticomm hne.symm, derivGen_anticomm hne, map_neg, map_neg, neg_neg]

/-- Uniqueness of the 4-way `(v, e)` decomposition when all 4 coefficients lack `v` and `e`. -/
lemma top_four_eq_zero_iff {v e : PathGen} (hne : v ≠ e)
    {β₀ βA βC βB : ExtAlg k}
    (hv₀ : noGen v β₀ = β₀) (he₀ : noGen e β₀ = β₀)
    (hvA : noGen v βA = βA) (heA : noGen e βA = βA)
    (hvC : noGen v βC = βC) (heC : noGen e βC = βC)
    (hvB : noGen v βB = βB) (heB : noGen e βB = βB) :
    β₀ + mulGen v βA + mulGen e βC + mulGen v (mulGen e βB) = 0 ↔
      β₀ = 0 ∧ βA = 0 ∧ βC = 0 ∧ βB = 0 := by
  constructor
  · intro h
    have h0 : β₀ = 0 := by
      have := congrArg (fun x ↦ noGen v (noGen e x)) h
      simp only [map_add, map_zero, noGen_mulGen_self, noGen_mulGen_of_ne hne.symm,
        he₀, hv₀, heA, add_zero] at this
      exact this
    have hA : βA = 0 := by
      have := congrArg (fun x ↦ derivGen v (noGen e x)) h
      simp only [map_add, map_zero, noGen_mulGen_self, noGen_mulGen_of_ne hne.symm,
        he₀, heA, derivGen_of_noGen v β₀ hv₀,
        derivGen_mulGen_of_noGen v βA hvA, zero_add, add_zero] at this
      exact this
    have hC : βC = 0 := by
      have := congrArg (fun x ↦ noGen v (derivGen e x)) h
      simp only [map_add, map_zero, derivGen_of_noGen e β₀ he₀,
        derivGen_mulGen_of_ne hne.symm, derivGen_of_noGen e βA heA,
        derivGen_mulGen_of_noGen e βC heC, derivGen_mulGen_of_noGen e βB heB,
        map_neg, noGen_mulGen_self, neg_zero, hvC, zero_add, add_zero] at this
      exact this
    have hB : βB = 0 := by
      have := congrArg (fun x ↦ derivGen e (derivGen v x)) h
      simp only [map_add, map_zero, derivGen_of_noGen v β₀ hv₀,
        derivGen_mulGen_of_noGen v βA hvA, derivGen_of_noGen e βA heA,
        derivGen_mulGen_of_ne hne, derivGen_of_noGen v βC hvC,
        derivGen_mulGen_of_noGen v (mulGen e βB) (by rw [noGen_mulGen_of_ne hne, hvB]),
        derivGen_mulGen_of_noGen e βB heB, neg_zero, zero_add] at this
      exact this
    exact ⟨h0, hA, hC, hB⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; simp

lemma extMul_edgeQuad_eq (i : ℕ) (α : ExtAlg k) :
    extMul (edgeQuad i) α = - mulGen (.vert (i + 1)) (mulGen (.vert i) α) := by
  have hne : PathGen.vert i ≠ PathGen.vert (i + 1) := fun h ↦ by cases h
  change extMul (extMul (gen (.vert i)) (gen (.vert (i + 1)))) α = _
  rw [extMul_assoc]
  exact mulGen_anticomm hne α

lemma Q_mulGen_edge_eq (i : ℕ) (α : ExtAlg k) :
    Q (mulGen (.edge i) α) =
      - mulGen (.vert (i + 1)) (mulGen (.vert i) α) - mulGen (.edge i) (Q α) := by
  rw [Q_mulGen_edge, extMul_edgeQuad_eq]

lemma Q_mulGen_B (i : ℕ) (α : ExtAlg k) :
    Q (mulGen (.vert (i + 1)) (mulGen (.edge i) α)) =
      mulGen (.vert (i + 1)) (mulGen (.edge i) (Q α)) := by
  rw [Q_mulGen_vert, Q_mulGen_edge_eq, map_sub, map_neg, mulGen_mulGen_self,
    neg_zero, zero_sub, neg_neg]

lemma Q_mulGen_D (i : ℕ) (α : ExtAlg k) :
    Q (mulGen (.edge i) (mulGen (.vert i) α)) =
      mulGen (.edge i) (mulGen (.vert i) (Q α)) := by
  rw [Q_mulGen_edge_eq, mulGen_mulGen_self, map_zero, neg_zero, zero_sub,
    Q_mulGen_vert, map_neg, neg_neg]

lemma Q_top_four_eq (n : ℕ) (hn : 2 ≤ n) (α₀ αA αC αB : ExtAlg k) :
    let v := PathGen.vert (n - 1)
    let v' := PathGen.vert (n - 2)
    let e := PathGen.edge (n - 2)
    Q (α₀ + mulGen v αA + mulGen e αC + mulGen v (mulGen e αB)) =
      Q α₀ + mulGen v (-Q αA - mulGen v' αC) + mulGen e (-Q αC) +
        mulGen v (mulGen e (Q αB)) := by
  intro v v' e
  have hv_eq : n - 2 + 1 = n - 1 := by omega
  have hA : Q (mulGen v αA) = - mulGen v (Q αA) := Q_mulGen_vert (n - 1) αA
  have hB : Q (mulGen v (mulGen e αB)) = mulGen v (mulGen e (Q αB)) := by
    have := Q_mulGen_B (n - 2) αB; rwa [hv_eq] at this
  have hC : Q (mulGen e αC) = - mulGen v (mulGen v' αC) - mulGen e (Q αC) := by
    have := Q_mulGen_edge_eq (n - 2) αC; rwa [hv_eq] at this
  simp only [map_add, hA, hB, hC, map_sub, map_neg]
  abel

/-- Support restriction for `PathE k n p` when removing `v_top` and `e_top` (`n ≥ 2`):
each surviving monomial has support either `range (n - 1)` or `range (n - 2)`. -/
lemma supp_of_inPath_pred_sub {n : ℕ} (hn : 2 ≤ n) {S : Finset PathGen}
    (h1 : monoInPath (n - 1) S) (hsub : Finset.range (n - 2) ⊆ monoSupp S) :
    monoSupp S = Finset.range (n - 1) ∨ monoSupp S = Finset.range (n - 2) := by
  have hle := monoSupp_subset_range h1
  by_cases hm : n - 2 ∈ monoSupp S
  · left; apply Finset.Subset.antisymm hle
    intro x hx
    simp only [Finset.mem_range] at hx
    by_cases hxe : x = n - 2
    · exact hxe ▸ hm
    · exact hsub (Finset.mem_range.mpr (by omega))
  · right; apply Finset.Subset.antisymm _ hsub
    intro x hx
    have hlt := Finset.mem_range.mp (hle hx)
    have hne : x ≠ n - 2 := fun h ↦ hm (h ▸ hx)
    exact Finset.mem_range.mpr (by omega)

lemma inPath_pred_two_of_supp {n : ℕ} (_hn : 2 ≤ n) {S : Finset PathGen}
    (h1 : monoInPath (n - 1) S) (hsupp : monoSupp S = Finset.range (n - 2)) :
    monoInPath (n - 2) S := by
  intro g hg
  have hgp := h1 g hg
  cases g with
  | vert i =>
    have hm : i ∈ Finset.range (n - 2) :=
      hsupp ▸ Finset.mem_biUnion.mpr ⟨.vert i, hg, by simp [PathGen.verts]⟩
    exact Finset.mem_range.mp hm
  | edge i =>
    have hm : i + 1 ∈ Finset.range (n - 2) :=
      hsupp ▸ Finset.mem_biUnion.mpr ⟨.edge i, hg, by simp [PathGen.verts]⟩
    exact Finset.mem_range.mp hm

/-- In `PathE k n p` (`n ≥ 2`), the `(no v, no e)` component vanishes because `n - 1` must be
covered. -/
lemma noGen_top_pair_eq_zero_of_PathE {n p : ℕ} (hn : 2 ≤ n) {α : ExtAlg k}
    (hα : α ∈ PathE k n p) :
    noGen (.vert (n - 1)) (noGen (.edge (n - 2)) α) = 0 := by
  ext T
  rw [zero_apply, noGen_apply_eq]
  split_ifs with hvT; · rfl
  rw [noGen_apply_eq]
  split_ifs with heT; · rfl
  by_contra hne
  have ⟨hin, hsupp, _⟩ := hα T hne
  have hm : n - 1 ∈ monoSupp T := by rw [hsupp]; exact Finset.mem_range.mpr (by omega)
  obtain ⟨g, hg, hgv⟩ := Finset.mem_biUnion.mp hm
  have hgp := hin g hg
  cases g with
  | vert i =>
    simp only [PathGen.verts, Finset.mem_singleton] at hgv
    exact hvT (hgv ▸ hg)
  | edge i =>
    simp only [PathGen.verts, Finset.mem_insert, Finset.mem_singleton] at hgv
    simp only [PathGen.inPath] at hgp
    have hi : i = n - 2 := by omega
    exact heT (hi ▸ hg)

/-- Multiplicity separation for `mulGen (vert (n - 2))` on `PathE (n - 1)` vs `PathE (n - 2)`. -/
lemma mult_of_mulVert_ess_pred {n p : ℕ} (hn : 2 ≤ n) {α : ExtAlg k}
    (hα : α ∈ PathE k (n - 1) p) :
    ∀ S, (mulGen (.vert (n - 2)) α) S ≠ 0 → monoMult (n - 2) S = 2 := by
  intro S hS
  rw [extAlg_eq_sum_support α, map_sum, extAlg_sum_apply] at hS
  obtain ⟨T, hT, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
  rw [map_smul, mulGen_mono] at hnz
  split_ifs at hnz with hvT
  · simp at hnz
  · simp only [smul_apply, smul_eq_mul, mono, Finsupp.single_apply] at hnz
    split_ifs at hnz with heq
    · subst heq
      have ⟨hin, hsupp, _⟩ := hα T (Finsupp.mem_support_iff.mp hT)
      have hmult_T : monoMult (n - 2) T = 1 := by
        have hm : n - 2 ∈ monoSupp T := by rw [hsupp]; exact Finset.mem_range.mpr (by omega)
        obtain ⟨g, hg, hgv⟩ := Finset.mem_biUnion.mp hm
        have hgp := hin g hg
        have hge : g = .edge (n - 3) := by
          cases g with
          | vert i =>
            simp only [PathGen.verts, Finset.mem_singleton] at hgv
            exact absurd (hgv ▸ hg) hvT
          | edge i =>
            simp only [PathGen.verts, Finset.mem_insert, Finset.mem_singleton] at hgv
            simp only [PathGen.inPath] at hgp
            have hi : i = n - 3 := by omega
            simp [hi]
        have huniq : ∀ x ∈ T, x.mult (n - 2) ≠ 0 → x = .edge (n - 3) := fun x hx hnzx ↦ by
          have hxp := hin x hx
          cases x with
          | vert i =>
            simp only [PathGen.mult] at hnzx
            split_ifs at hnzx with hi
            · exact absurd (hi ▸ hx) hvT
            · exact (hnzx rfl).elim
          | edge i =>
            simp only [PathGen.mult] at hnzx
            simp only [PathGen.inPath] at hxp
            split_ifs at hnzx with h1 h2
            · omega
            · omega
            · congr 1; omega
            · exact (hnzx rfl).elim
        rw [monoMult, Finset.sum_eq_single (.edge (n - 3))
          (fun x hx hne ↦ by by_contra hz; exact hne (huniq x hx hz))
          (fun h ↦ absurd (hge ▸ hg) h)]
        have hn3 : n - 3 + 1 = n - 2 := by
          have : 3 ≤ n := by
            have := hge ▸ hgp
            simp only [PathGen.inPath] at this; omega
          omega
        have hne3 : n - 3 ≠ n - 2 := by omega
        simp [PathGen.mult, hn3, hne3]
      rw [monoMult, Finset.sum_insert hvT, ← monoMult, hmult_T]
      simp [PathGen.mult]
    · simp at hnz

lemma mult_of_mulVert_ess_pred2 {n p : ℕ} (_hn : 2 ≤ n) {α : ExtAlg k}
    (hα : α ∈ PathE k (n - 2) p) :
    ∀ S, (mulGen (.vert (n - 2)) α) S ≠ 0 → monoMult (n - 2) S = 1 := by
  intro S hS
  rw [extAlg_eq_sum_support α, map_sum, extAlg_sum_apply] at hS
  obtain ⟨T, hT, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
  rw [map_smul, mulGen_mono] at hnz
  split_ifs at hnz with hvT
  · simp at hnz
  · simp only [smul_apply, smul_eq_mul, mono, Finsupp.single_apply] at hnz
    split_ifs at hnz with heq
    · subst heq
      have hsupp := (hα T (Finsupp.mem_support_iff.mp hT)).2.1
      have hm0 : monoMult (n - 2) T = 0 := by
        by_contra hpos
        have hm : n - 2 ∈ monoSupp T := mem_monoSupp_iff_pos_mult.mpr (Nat.pos_of_ne_zero hpos)
        rw [hsupp, Finset.mem_range] at hm; omega
      rw [monoMult, Finset.sum_insert hvT, ← monoMult, hm0]
      simp [PathGen.mult]
    · simp at hnz

/-- Splitting a cochain `α ∈ PathSub k n (range n) p` (`n ≥ 2`) with `v_top, e_top` removed
yields two pieces in `PathE (n - 1)` and `PathE (n - 2)`. -/
lemma split_ess_pred {n q : ℕ} (hn : 2 ≤ n) {γ : ExtAlg k}
    (hlev : ∀ S, γ S ≠ 0 → monoInPath (n - 1) S)
    (hsub : ∀ S, γ S ≠ 0 → Finset.range (n - 2) ⊆ monoSupp S)
    (hdeg : ∀ S, γ S ≠ 0 → S.card = q) :
    projSupp (Finset.range (n - 1)) γ ∈ PathE k (n - 1) q ∧
    projSupp (Finset.range (n - 2)) γ ∈ PathE k (n - 2) q ∧
    γ = projSupp (Finset.range (n - 1)) γ + projSupp (Finset.range (n - 2)) γ := by
  refine ⟨fun S hS ↦ ?_, fun S hS ↦ ?_, ?_⟩
  · rw [projSupp, projPred_apply] at hS
    split_ifs at hS with hs
    · exact ⟨hlev S hS, hs, hdeg S hS⟩
    · exact (hS rfl).elim
  · rw [projSupp, projPred_apply] at hS
    split_ifs at hS with hs
    · exact ⟨inPath_pred_two_of_supp hn (hlev S hS) hs, hs, hdeg S hS⟩
    · exact (hS rfl).elim
  · ext S
    rw [add_apply, projSupp, projSupp, projPred_apply, projPred_apply]
    by_cases hS : γ S = 0
    · simp [hS]
    · rcases supp_of_inPath_pred_sub hn (hlev S hS) (hsub S hS) with h1 | h2
      · have hne : monoSupp S ≠ Finset.range (n - 2) := by
          rw [h1]; intro heq
          have := congrArg Finset.card heq
          simp only [Finset.card_range] at this; omega
        rw [ite_eq_left h1, ite_eq_right hne, add_zero]
      · have hne : monoSupp S ≠ Finset.range (n - 1) := by
          rw [h2]; intro heq
          have := congrArg Finset.card heq
          simp only [Finset.card_range] at this; omega
        rw [ite_eq_right hne, ite_eq_left h2, zero_add]

lemma exact_of_mulB_exact {n p : ℕ} {U : Finset ℕ} (hn : 2 ≤ n)
    {ω : ExtAlg k} (hω : ω ∈ PathSub k (n - 1) U p)
    {ψ : ExtAlg k} (hψ : ∀ S, ψ S ≠ 0 → monoInPath n S)
    (heq : mulGen (.vert (n - 1)) (mulGen (.edge (n - 2)) ω) = Q ψ) :
    match p with
    | 0 => ω = 0
    | q + 1 => ∃ η : PathSub k (n - 1) U q, Q η.val = ω := by
  let v := PathGen.vert (n - 1)
  let e := PathGen.edge (n - 2)
  have hne : v ≠ e := by simp [v, e]
  have hsplit := split_top_gen n hn ψ
  dsimp only at hsplit
  have hlev := noGen_derivGen_inPath_pred hn hψ
  let ψ₀ := noGen v (noGen e ψ)
  let ψA := derivGen v (noGen e ψ)
  let ψC := noGen v (derivGen e ψ)
  let ψB := derivGen e (derivGen v ψ)
  have hQeq := Q_top_four_eq n hn ψ₀ ψA ψC ψB
  dsimp only at hQeq
  rw [← hsplit, ← heq] at hQeq
  have hv_no : ∀ {γ : ExtAlg k}, (∀ S, γ S ≠ 0 → monoInPath (n - 1) S) → noGen v γ = γ :=
    fun h ↦ noGen_eq_self_of_not_inPath (by simp [v, PathGen.inPath]) h
  have he_no : ∀ {γ : ExtAlg k}, (∀ S, γ S ≠ 0 → monoInPath (n - 1) S) → noGen e γ = γ :=
    fun h ↦ noGen_eq_self_of_not_inPath (by simp [e, PathGen.inPath]; omega) h
  have hA_in : ∀ S, (-Q ψA - mulGen (.vert (n - 2)) ψC) S ≠ 0 → monoInPath (n - 1) S := by
    intro S hS
    by_cases h1 : (-Q ψA) S = 0
    · have h2 : (mulGen (.vert (n - 2)) ψC) S ≠ 0 := by simpa [h1] using hS
      exact mulGen_preserves_inPath (by simp [PathGen.inPath]; omega) hlev.2.2.1 S h2
    · exact Q_preserves_inPath hlev.2.1 S (by simpa using h1)
  have hB_in : ∀ S, (Q ψB - ω) S ≠ 0 → monoInPath (n - 1) S := fun S hS ↦ by
    by_cases h1 : Q ψB S = 0
    · exact (hω S (by simpa [h1] using hS)).1
    · exact Q_preserves_inPath hlev.2.2.2 S h1
  have hzero : Q ψ₀ + mulGen v (-Q ψA - mulGen (.vert (n - 2)) ψC) +
      mulGen e (-Q ψC) + mulGen v (mulGen e (Q ψB - ω)) = 0 := by
    rw [map_sub, map_sub, map_sub, ← sub_eq_zero.mpr hQeq.symm]
    dsimp only [v, e]; simp only [map_sub]; abel
  have hQψB : Q ψB = ω := sub_eq_zero.mp
    ((top_four_eq_zero_iff hne
      (hv_no (Q_preserves_inPath hlev.1)) (he_no (Q_preserves_inPath hlev.1))
      (hv_no hA_in) (he_no hA_in)
      (hv_no fun S hS ↦ Q_preserves_inPath hlev.2.2.1 S (by simpa using hS))
      (he_no fun S hS ↦ Q_preserves_inPath hlev.2.2.1 S (by simpa using hS))
      (hv_no hB_in) (he_no hB_in)).mp hzero).2.2.2
  cases p with
  | zero =>
    ext T
    by_cases hT : T.card = 0
    · rw [← hQψB]; exact Q_apply_card_zero ψB hT
    · by_contra hne'; exact hT (hω T hne').2.2
  | succ q =>
    refine ⟨⟨projLevel (n - 1) (projSupp U (projDeg q ψB)), fun T hT ↦ ?_⟩, ?_⟩
    · rw [projLevel, projPred_apply] at hT
      split_ifs at hT with hl
      · rw [projSupp, projPred_apply] at hT
        split_ifs at hT with hs
        · rw [projDeg, projPred_apply] at hT
          split_ifs at hT with hd
          · exact ⟨hl, hs, hd⟩
          · exact (hT rfl).elim
        · exact (hT rfl).elim
      · exact (hT rfl).elim
    · rw [Q_projLevel, Q_projSupp, Q_projDeg, hQψB]
      have h1 : projDeg (q + 1) ω = ω := (projPred_eq_self_iff _ _).mpr fun S hS ↦ (hω S hS).2.2
      have h2 : projSupp U ω = ω := (projPred_eq_self_iff _ _).mpr fun S hS ↦ (hω S hS).2.1
      have h3 : projLevel (n - 1) ω = ω := (projPred_eq_self_iff _ _).mpr fun S hS ↦ (hω S hS).1
      rw [h1, h2, h3]

end DaniMainkar.PathGraphs
