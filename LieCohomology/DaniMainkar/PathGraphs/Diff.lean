/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.PathGraphs.Exterior

/-!
# Differential `Q`, grading projections, and subcomplex cohomology

Defines the Chevalley–Eilenberg differential `Q` on `ExtAlg k` (matching `-d` in
`LieCohomology`), proves its graded Leibniz rule and `Q² = 0`, establishes commutation with
`projDeg`, `projSupp`, `projLevel`, and `projMult`, and defines `PathSub`, `PathE`, `QSub`,
`prevImg`, `HSub`, and `HEss`, along with the `n = 0` base dimensions.
-/

@[expose] public section

namespace DaniMainkar.PathGraphs

section Differential

variable {k : Type} [Field k]

/-- Edge coboundary quadratic monomial `x_i^* ∧ x_{i+1}^*`. -/
noncomputable def edgeQuad (i : ℕ) : ExtAlg k :=
  extMul (gen (.vert i)) (gen (.vert (i + 1)))

lemma edgeQuad_eq_mono (i : ℕ) :
    edgeQuad (k := k) i = mono {PathGen.vert i, PathGen.vert (i + 1)} := by
  have hlt : PathGen.vert i < PathGen.vert (i + 1) := by
    rw [PathGen.lt_iff_rank_lt]; simp [PathGen.rank]
  have hne : PathGen.vert i ≠ PathGen.vert (i + 1) := ne_of_lt hlt
  have hinv : invCount {PathGen.vert i} {PathGen.vert (i + 1)} = 0 := by
    rw [invCount_singleton_left, Finset.filter_singleton, ite_eq_right (not_lt_of_gt hlt)]
    simp
  simp [edgeQuad, gen, extMul_mono, monoMul, hne, hinv]

lemma edgeQuad_comm (i : ℕ) (α : ExtAlg k) :
    extMul (edgeQuad i) α = extMul α (edgeQuad i) := by
  rw [edgeQuad_eq_mono]
  have hne : PathGen.vert i ≠ PathGen.vert (i + 1) := fun h ↦ by cases h
  exact extMul_comm_of_even_left _ (by rw [Finset.card_pair hne]) α

/-- Chevalley–Eilenberg differential `Q = ∑_i (x_i^* ∧ x_{i+1}^*) ∂/∂x_{i,i+1}^*`. -/
noncomputable def Q : ExtAlg k →ₗ[k] ExtAlg k :=
  extLift fun S ↦
    ∑ g ∈ S, match g with
      | .vert _ => 0
      | .edge i => extMul (edgeQuad i) (derivGen (.edge i) (mono S))

@[simp]
lemma Q_mono (S : Finset PathGen) :
    Q (k := k) (mono S) =
      ∑ g ∈ S, match g with
        | .vert _ => 0
        | .edge i => extMul (edgeQuad i) (derivGen (.edge i) (mono S)) := by
  simp [Q]

/-- Extracts the index `i` from `PathGen.edge i`, or `none` for vertices. -/
private def edgeIdxOf : PathGen → Option ℕ
  | .vert _ => none
  | .edge i => some i

/-- Finite set of edge indices appearing in `S`. -/
private def edgeIndices (S : Finset PathGen) : Finset ℕ :=
  S.biUnion fun g ↦ match g with | .vert _ => ∅ | .edge i => {i}

private lemma mem_edgeIndices_iff (S : Finset PathGen) (i : ℕ) :
    i ∈ edgeIndices S ↔ PathGen.edge i ∈ S := by
  simp only [edgeIndices, Finset.mem_biUnion]
  constructor
  · rintro ⟨g, hg, hi⟩
    cases g with
    | vert _ => simp at hi
    | edge j => simp only [Finset.mem_singleton] at hi; subst hi; exact hg
  · intro h; exact ⟨.edge i, h, by simp⟩

lemma Q_eq_sum_edges (α : ExtAlg k) (M : Finset ℕ)
    (hM : ∀ S ∈ α.support, ∀ i, PathGen.edge i ∈ S → i ∈ M) :
    Q α = ∑ i ∈ M, extMul (edgeQuad i) (derivGen (.edge i) α) := by
  have hterm : ∀ S ∈ α.support,
      Q (mono (k := k) S) = ∑ i ∈ M, extMul (edgeQuad i) (derivGen (.edge i) (mono S)) :=
    fun S hS ↦ by
      rw [Q_mono]
      have h1 : ∑ g ∈ S, (match g with
          | .vert _ => (0 : ExtAlg k)
          | .edge i => extMul (edgeQuad i) (derivGen (.edge i) (mono S))) =
          ∑ i ∈ edgeIndices S, extMul (edgeQuad i) (derivGen (.edge i) (mono S)) := by
        let isEdge : PathGen → Prop := fun g ↦ match g with | .vert _ => False | .edge _ => True
        let _ : DecidablePred isEdge := fun g ↦ by
          cases g <;> dsimp [isEdge] <;> infer_instance
        rw [← Finset.sum_filter_of_ne (p := isEdge) (fun g _ hne ↦ by
          cases g with
          | vert _ => simp at hne
          | edge _ => trivial)]
        refine Finset.sum_bij (fun g _ ↦ match g with | .vert _ => 0 | .edge i => i)
          (fun g hg ↦ by
            have ⟨hgS, hp⟩ := Finset.mem_filter.mp hg
            cases g with
            | vert _ => exact hp.elim
            | edge i => exact (mem_edgeIndices_iff S i).mpr hgS)
          (fun g₁ hg₁ g₂ hg₂ heq ↦ by
            have hp1 := (Finset.mem_filter.mp hg₁).2
            have hp2 := (Finset.mem_filter.mp hg₂).2
            cases g₁ <;> cases g₂ <;> simp_all [isEdge])
          (fun i hi ↦ ⟨.edge i, Finset.mem_filter.mpr
            ⟨(mem_edgeIndices_iff S i).mp hi, trivial⟩, rfl⟩)
          (fun g hg ↦ by
            have hp := (Finset.mem_filter.mp hg).2
            cases g <;> simp_all [isEdge])
      rw [h1]
      refine Finset.sum_subset (fun i hi ↦ hM S hS i ((mem_edgeIndices_iff S i).mp hi))
        (fun i _ hnot ↦ ?_)
      have hne : PathGen.edge i ∉ S := fun he ↦ hnot ((mem_edgeIndices_iff S i).mpr he)
      simp [derivGen_mono, hne]
  have hα : α = ∑ S ∈ α.support, α S • mono S := by
    conv_lhs => rw [← Finsupp.sum_single α]
    exact Finset.sum_congr rfl fun S _ ↦ by simp [mono]
  conv_lhs => rw [hα]
  conv_rhs => rw [hα]
  simp only [map_sum, map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [hterm S hS, Finset.smul_sum]

lemma Q_gen_vert (i : ℕ) : Q (k := k) (gen (.vert i)) = 0 := by
  simp [gen, Q_mono]

lemma Q_gen_edge (i : ℕ) : Q (k := k) (gen (.edge i)) = edgeQuad i := by
  simp [gen, Q_mono, extMul_one_right, Finset.filter_singleton]

lemma Q_one : Q (k := k) (mono ∅) = 0 := by
  simp [Q_mono]

/-- Graded Leibniz rule for `Q` over any field `k`. -/
lemma Q_extMul (α β : ExtAlg k) :
    Q (extMul α β) = extMul (Q α) β + extMul (parityFlip α) (Q β) := by
  let suppSet : Finset (Finset PathGen) := α.support ∪ β.support ∪ (extMul α β).support
  let M : Finset ℕ := suppSet.biUnion edgeIndices
  have hmem : ∀ γ : ExtAlg k, γ.support ⊆ suppSet →
      ∀ S ∈ γ.support, ∀ i, PathGen.edge i ∈ S → i ∈ M := fun _ hγ S hS i hi ↦
    Finset.mem_biUnion.mpr ⟨S, hγ hS, (mem_edgeIndices_iff S i).mpr hi⟩
  have hαs : α.support ⊆ suppSet := fun _ h ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have hβs : β.support ⊆ suppSet := fun _ h ↦
    Finset.mem_union_left _ (Finset.mem_union_right _ h)
  have habs : (extMul α β).support ⊆ suppSet := fun _ h ↦ Finset.mem_union_right _ h
  rw [Q_eq_sum_edges (extMul α β) M (hmem _ habs),
    Q_eq_sum_edges α M (hmem _ hαs),
    Q_eq_sum_edges β M (hmem _ hβs)]
  rw [map_sum, map_sum, LinearMap.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [derivGen_extMul, map_add, extMul_assoc, ← extMul_assoc (edgeQuad i) (parityFlip α),
    edgeQuad_comm i (parityFlip α), extMul_assoc]

lemma Q_mulGen_vert (i : ℕ) (α : ExtAlg k) :
    Q (mulGen (.vert i) α) = - mulGen (.vert i) (Q α) := by
  have hp : parityFlip (k := k) (gen (.vert i)) = - gen (.vert i) := by
    simp [gen]
  simp only [mulGen, Q_extMul, Q_gen_vert, map_zero, LinearMap.zero_apply, zero_add, hp,
    map_neg, LinearMap.neg_apply]

lemma Q_mulGen_edge (i : ℕ) (α : ExtAlg k) :
    Q (mulGen (.edge i) α) = extMul (edgeQuad i) α - mulGen (.edge i) (Q α) := by
  have hp : parityFlip (k := k) (gen (.edge i)) = - gen (.edge i) := by
    simp [gen]
  simp only [mulGen, Q_extMul, Q_gen_edge, hp, map_neg, LinearMap.neg_apply, sub_eq_add_neg]

/-- `Q² = 0` on `ExtAlg k`. -/
lemma Q_comp_Q (α : ExtAlg k) : Q (Q α) = 0 := by
  have hmono : ∀ S : Finset PathGen, Q (k := k) (Q (mono S)) = 0 := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert g S hg ih =>
      have hins : mono (k := k) (insert g S) =
          (-1 : k) ^ (S.filter (· < g)).card • mulGen g (mono S) := by
        rw [mulGen_mono, ite_eq_right hg, smul_smul, ← pow_add,
          neg_one_pow_eq_of_mod_two (b := 0) (by omega), pow_zero, one_smul]
      rw [hins, map_smul, map_smul]
      suffices Q (Q (mulGen g (mono S))) = 0 by rw [this, smul_zero]
      cases g with
      | vert i => rw [Q_mulGen_vert, map_neg, Q_mulGen_vert, ih, map_zero, neg_zero, neg_zero]
      | edge i =>
        rw [Q_mulGen_edge, map_sub, Q_extMul]
        have hq : Q (k := k) (edgeQuad i) = 0 := by
          rw [edgeQuad, Q_extMul, Q_gen_vert, Q_gen_vert]; simp
        have hpe : parityFlip (k := k) (edgeQuad i) = edgeQuad i := by
          rw [edgeQuad_eq_mono, parityFlip_mono]
          have hne : PathGen.vert i ≠ PathGen.vert (i + 1) := fun h ↦ by cases h
          rw [Finset.card_pair hne]; simp
        rw [hq, hpe, map_zero, LinearMap.zero_apply, zero_add, Q_mulGen_edge, ih,
          map_zero, sub_zero, sub_self]
  exact extAlg_eq_of_eq_on_mono (f := (Q (k := k)).comp Q) (g := 0) hmono α

end Differential

section Projections

variable {k : Type} [Field k]

/-- Generic basis-monomial filter projection on `ExtAlg k`. -/
noncomputable def projPred (P : Finset PathGen → Prop) [DecidablePred P] :
    ExtAlg k →ₗ[k] ExtAlg k :=
  extLift fun S ↦ if P S then mono S else 0

@[simp]
lemma projPred_mono (P : Finset PathGen → Prop) [DecidablePred P] (S : Finset PathGen) :
    projPred (k := k) P (mono S) = if P S then mono S else 0 := by
  simp [projPred]

lemma projPred_apply (P : Finset PathGen → Prop) [DecidablePred P] (α : ExtAlg k)
    (S : Finset PathGen) :
    projPred P α S = if P S then α S else 0 := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp only [map_add, add_apply, hx, hy]; split_ifs <;> simp
  | single T c =>
    have hc : Finsupp.single T c = c • mono T := by simp [mono]
    rw [hc, map_smul, projPred_mono]
    by_cases hST : T = S
    · subst hST; split_ifs <;> simp [mono]
    · split_ifs <;> simp [mono, hST]

lemma projPred_eq_self_iff (P : Finset PathGen → Prop) [DecidablePred P] (α : ExtAlg k) :
    projPred P α = α ↔ ∀ S, α S ≠ 0 → P S := by
  constructor
  · intro h S hne
    have := congrArg (fun x : ExtAlg k ↦ x S) h
    rw [projPred_apply] at this
    by_contra hnot; rw [ite_eq_right hnot] at this; exact hne this.symm
  · intro h; ext S; rw [projPred_apply]
    by_cases hS : α S = 0
    · simp [hS]
    · exact ite_eq_left (h S hS)

lemma Q_mono_support_props {S T : Finset PathGen}
    (hT : (Q (k := k) (mono S)) T ≠ 0) :
    T.card = S.card + 1 ∧
    monoSupp T = monoSupp S ∧
    (∀ v, monoMult v T = monoMult v S) ∧
    (∀ n, monoInPath n S → monoInPath n T) := by
  rw [Q_mono, extAlg_sum_apply] at hT
  obtain ⟨g, hg, hgnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
  cases g with
  | vert _ => simp at hgnz
  | edge i =>
    have hT_eq : T = insert (.vert i) (insert (.vert (i + 1)) (S.erase (.edge i))) ∧
        PathGen.vert i ∉ S.erase (.edge i) ∧
        PathGen.vert (i + 1) ∉ S.erase (.edge i) := by
      simp only [derivGen_mono, hg, ↓reduceIte, map_smul, smul_apply, smul_eq_mul] at hgnz
      have hne0 : (extMul (edgeQuad (k := k) i) (mono (S.erase (.edge i)))) T ≠ 0 :=
        fun hz ↦ hgnz (by rw [hz, mul_zero])
      rw [edgeQuad_eq_mono (k := k), extMul_mono, monoMul] at hne0
      split_ifs at hne0 with hD
      · simp only [smul_apply, smul_eq_mul, mono, Finsupp.single_apply] at hne0
        split_ifs at hne0 with heq
        · refine ⟨by simpa using heq, ?_, ?_⟩
          · exact Finset.disjoint_left.mp hD (by simp)
          · exact Finset.disjoint_left.mp hD (by simp)
        · simp at hne0
      · simp [zero_apply] at hne0
    rcases hT_eq with ⟨rfl, hv1, hv2⟩
    have hvne : PathGen.vert i ≠ PathGen.vert (i + 1) := fun h ↦ by cases h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [hvne, hv1]),
        Finset.card_insert_of_notMem hv2, Finset.card_erase_of_mem hg]
      have : 1 ≤ S.card := Finset.card_pos.mpr ⟨_, hg⟩
      omega
    · ext v; simp only [monoSupp, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨x, hx, hxv⟩
        rcases hx with rfl | rfl | ⟨_, hxS⟩
        · simp only [PathGen.verts, Finset.mem_singleton] at hxv
          exact ⟨.edge i, hg, by simp [PathGen.verts, hxv]⟩
        · simp only [PathGen.verts, Finset.mem_singleton] at hxv
          exact ⟨.edge i, hg, by simp [PathGen.verts, hxv]⟩
        · exact ⟨x, hxS, hxv⟩
      · rintro ⟨x, hxS, hxv⟩
        by_cases hxe : x = .edge i
        · subst hxe
          simp only [PathGen.verts, Finset.mem_insert, Finset.mem_singleton] at hxv
          rcases hxv with h | h
          · exact ⟨.vert i, Or.inl rfl, by simp [PathGen.verts, h]⟩
          · exact ⟨.vert (i + 1), Or.inr (Or.inl rfl), by simp [PathGen.verts, h]⟩
        · exact ⟨x, Or.inr (Or.inr ⟨hxe, hxS⟩), hxv⟩
    · intro v
      simp only [monoMult]
      rw [Finset.sum_insert (by simp [hvne, hv1]), Finset.sum_insert hv2,
        ← Finset.sum_erase_add S _ hg]
      simp only [PathGen.mult]; omega
    · intro n hSn x hx
      simp only [Finset.mem_insert, Finset.mem_erase] at hx
      have he := hSn (.edge i) hg
      simp only [PathGen.inPath] at he
      rcases hx with rfl | rfl | ⟨_, hxS⟩
      · simp only [PathGen.inPath]; omega
      · simp only [PathGen.inPath]; omega
      · exact hSn x hxS

/-- Degree projection keeping monomials of cardinality `p`. -/
noncomputable def projDeg (p : ℕ) : ExtAlg k →ₗ[k] ExtAlg k :=
  projPred fun S ↦ S.card = p

/-- Support projection keeping monomials with vertex support `U`. -/
noncomputable def projSupp (U : Finset ℕ) : ExtAlg k →ₗ[k] ExtAlg k :=
  projPred fun S ↦ monoSupp S = U

/-- Level projection keeping monomials in `L(P_n)`. -/
noncomputable def projLevel (n : ℕ) : ExtAlg k →ₗ[k] ExtAlg k :=
  projPred (monoInPath n)

/-- Vertex-multiplicity projection keeping monomials with `monoMult v S = m`. -/
noncomputable def projMult (v m : ℕ) : ExtAlg k →ₗ[k] ExtAlg k :=
  projPred fun S ↦ monoMult v S = m

lemma Q_projDeg (p : ℕ) (α : ExtAlg k) : Q (projDeg p α) = projDeg (p + 1) (Q α) :=
  extAlg_eq_of_eq_on_mono (f := (Q (k := k)).comp (projDeg p))
    (g := (projDeg (p + 1)).comp Q) (fun S ↦ by
    simp only [LinearMap.comp_apply, projDeg, projPred_mono]
    ext T
    by_cases hS : S.card = p
    · rw [ite_eq_left hS, projPred_apply]
      by_cases hT : (Q (k := k) (mono S)) T = 0
      · rw [hT]; split_ifs <;> rfl
      · rw [ite_eq_left (by rw [(Q_mono_support_props hT).1, hS])]
    · rw [ite_eq_right hS, map_zero, zero_apply, projPred_apply]
      split_ifs with hT
      · by_contra hne
        exact hS (by have := (Q_mono_support_props (Ne.symm hne)).1; omega)
      · rfl) α

lemma Q_projSupp (U : Finset ℕ) (α : ExtAlg k) : Q (projSupp U α) = projSupp U (Q α) :=
  extAlg_eq_of_eq_on_mono (f := (Q (k := k)).comp (projSupp U))
    (g := (projSupp U).comp Q) (fun S ↦ by
    simp only [LinearMap.comp_apply, projSupp, projPred_mono]
    ext T
    by_cases hS : monoSupp S = U
    · rw [ite_eq_left hS, projPred_apply]
      by_cases hT : (Q (k := k) (mono S)) T = 0
      · rw [hT]; split_ifs <;> rfl
      · rw [ite_eq_left (by rw [(Q_mono_support_props hT).2.1, hS])]
    · rw [ite_eq_right hS, map_zero, zero_apply, projPred_apply]
      split_ifs with hT
      · by_contra hne
        exact hS (by rw [← (Q_mono_support_props (Ne.symm hne)).2.1, hT])
      · rfl) α

lemma Q_projMult (v m : ℕ) (α : ExtAlg k) : Q (projMult v m α) = projMult v m (Q α) :=
  extAlg_eq_of_eq_on_mono (f := (Q (k := k)).comp (projMult v m))
    (g := (projMult v m).comp Q) (fun S ↦ by
    simp only [LinearMap.comp_apply, projMult, projPred_mono]
    ext T
    by_cases hS : monoMult v S = m
    · rw [ite_eq_left hS, projPred_apply]
      by_cases hT : (Q (k := k) (mono S)) T = 0
      · rw [hT]; split_ifs <;> rfl
      · rw [ite_eq_left (by rw [(Q_mono_support_props hT).2.2.1 v, hS])]
    · rw [ite_eq_right hS, map_zero, zero_apply, projPred_apply]
      split_ifs with hT
      · by_contra hne
        exact hS (by rw [← (Q_mono_support_props (Ne.symm hne)).2.2.1 v, hT])
      · rfl) α

lemma Q_projLevel (n : ℕ) (α : ExtAlg k) : Q (projLevel n α) = projLevel n (Q α) :=
  extAlg_eq_of_eq_on_mono (f := (Q (k := k)).comp (projLevel n))
    (g := (projLevel n).comp Q) (fun S ↦ by
    simp only [LinearMap.comp_apply, projLevel, projPred_mono]
    ext T
    by_cases hS : monoInPath n S
    · rw [ite_eq_left hS, projPred_apply]
      by_cases hT : (Q (k := k) (mono S)) T = 0
      · rw [hT]; split_ifs <;> rfl
      · rw [ite_eq_left ((Q_mono_support_props hT).2.2.2 n hS)]
    · rw [ite_eq_right hS, map_zero, zero_apply, projPred_apply]
      split_ifs with hT
      · by_contra hne
        rw [Q_mono, extAlg_sum_apply] at hne
        obtain ⟨g, hg, hgnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Ne.symm hne)
        cases g with
        | vert _ => simp at hgnz
        | edge i =>
          have hT_eq : PathGen.vert (i + 1) ∈ T ∧ ∀ x ∈ S, x ≠ .edge i → x ∈ T := by
            simp only [derivGen_mono, hg, ↓reduceIte, map_smul, smul_apply, smul_eq_mul] at hgnz
            have h0 : (extMul (edgeQuad (k := k) i) (mono (S.erase (.edge i)))) T ≠ 0 :=
              fun hz ↦ hgnz (by rw [hz, mul_zero])
            rw [edgeQuad_eq_mono (k := k), extMul_mono, monoMul] at h0
            split_ifs at h0 with hD
            · simp only [smul_apply, smul_eq_mul, mono, Finsupp.single_apply] at h0
              split_ifs at h0 with heq
              · subst heq
                exact ⟨by simp, fun x hx hne' ↦
                  Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne', hx⟩)⟩
              · simp at h0
            · simp [zero_apply] at h0
          apply hS; intro x hx
          by_cases hxe : x = .edge i
          · subst hxe
            have hv := hT (.vert (i + 1)) hT_eq.1
            simpa [PathGen.inPath] using hv
          · exact hT x (hT_eq.2 x hx hxe)
      · rfl) α

lemma Q_preserves_inPath {n : ℕ} {α : ExtAlg k} (h : ∀ S, α S ≠ 0 → monoInPath n S) :
    ∀ T, Q α T ≠ 0 → monoInPath n T := by
  have hfix : projLevel n α = α := (projPred_eq_self_iff _ _).mpr h
  exact (projPred_eq_self_iff _ _).mp (by change projLevel n (Q α) = Q α; rw [← Q_projLevel, hfix])

lemma Q_preserves_supp {U : Finset ℕ} {α : ExtAlg k} (h : ∀ S, α S ≠ 0 → monoSupp S = U) :
    ∀ T, Q α T ≠ 0 → monoSupp T = U := by
  have hfix : projSupp U α = α := (projPred_eq_self_iff _ _).mpr h
  exact (projPred_eq_self_iff _ _).mp (by change projSupp U (Q α) = Q α; rw [← Q_projSupp, hfix])

lemma Q_preserves_deg {p : ℕ} {α : ExtAlg k} (h : ∀ S, α S ≠ 0 → S.card = p) :
    ∀ T, Q α T ≠ 0 → T.card = p + 1 := by
  have hfix : projDeg p α = α := (projPred_eq_self_iff _ _).mpr h
  exact (projPred_eq_self_iff _ _).mp (by
    change projDeg (p + 1) (Q α) = Q α; rw [← Q_projDeg, hfix])

lemma Q_preserves_mult {v m : ℕ} {α : ExtAlg k} (h : ∀ S, α S ≠ 0 → monoMult v S = m) :
    ∀ T, Q α T ≠ 0 → monoMult v T = m := by
  have hfix : projMult v m α = α := (projPred_eq_self_iff _ _).mpr h
  exact (projPred_eq_self_iff _ _).mp (by
    change projMult v m (Q α) = Q α; rw [← Q_projMult, hfix])

end Projections

section Subcomplexes

variable (k : Type) [Field k]

/-- Cochain subspace `C^p(P_n, U) ⊆ ExtAlg k` of level-`n`, support-`U`, degree-`p` cochains. -/
noncomputable def PathSub (n : ℕ) (U : Finset ℕ) (p : ℕ) : Submodule k (ExtAlg k) where
  carrier := { α | ∀ S, α S ≠ 0 → monoInPath n S ∧ monoSupp S = U ∧ S.card = p }
  zero_mem' := fun _ h ↦ (h rfl).elim
  add_mem' := fun {α β} hα hβ S hS ↦ by
    by_cases ha : α S = 0
    · exact hβ S (by simpa [ha] using hS)
    · exact hα S ha
  smul_mem' := fun _ {α} hα S hS ↦ hα S (fun hz ↦ hS (by simp [hz]))

/-- Essential `p`-cochains `C^p(P_n, V(P_n))` of the path graph `P_n`. -/
noncomputable abbrev PathE (n p : ℕ) : Submodule k (ExtAlg k) :=
  PathSub k n (Finset.range n) p

/-- Restriction of `Q` to `PathSub k n U p → PathSub k n U (p + 1)`. -/
noncomputable def QSub (n : ℕ) (U : Finset ℕ) (p : ℕ) :
    PathSub k n U p →ₗ[k] PathSub k n U (p + 1) where
  toFun α := ⟨Q α.val, fun T hT ↦
    ⟨Q_preserves_inPath (fun S hS ↦ (α.property S hS).1) T hT,
     Q_preserves_supp (fun S hS ↦ (α.property S hS).2.1) T hT,
     Q_preserves_deg (fun S hS ↦ (α.property S hS).2.2) T hT⟩⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- Previous-degree coboundary image (`⊥` in degree `0`). -/
def prevImg {C : ℕ → Type} [∀ p, AddCommGroup (C p)] [∀ p, Module k (C p)]
    (d : ∀ p, C p →ₗ[k] C (p + 1)) : (p : ℕ) → Submodule k (C p)
  | 0 => ⊥
  | q + 1 => LinearMap.range (d q)

/-- `PathSub k n U p` carries an `AddCommGroup` instance (avoids pending-depth stall in `HSub`). -/
noncomputable instance (n : ℕ) (U : Finset ℕ) (p : ℕ) : AddCommGroup ↥(PathSub k n U p) :=
  Submodule.addCommGroup (PathSub k n U p)

/-- `PathSub k n U p` carries a `Module k` instance. -/
noncomputable instance (n : ℕ) (U : Finset ℕ) (p : ℕ) : Module k ↥(PathSub k n U p) :=
  Submodule.module (PathSub k n U p)

/-- Cohomology vector space `ker (QSub p) ⧸ im (QSub (p - 1))`. -/
noncomputable abbrev HSub (n : ℕ) (U : Finset ℕ) (p : ℕ) : Type :=
  LinearMap.ker (QSub k n U p) ⧸
    (prevImg k (C := fun q ↦ ↥(PathSub k n U q)) (QSub k n U) p).comap
      (LinearMap.ker (QSub k n U p)).subtype

/-- Essential cohomology `ℋ_n^p` of `P_n` in the universal exterior model. -/
noncomputable abbrev HEss (n p : ℕ) : Type :=
  HSub k n (Finset.range n) p

/-- Finite set of all `PathGen` generators in `L(P_n)`. -/
def pathGenFinset (n : ℕ) : Finset PathGen :=
  (Finset.range n).image PathGen.vert ∪ (Finset.range (n - 1)).image PathGen.edge

lemma mem_pathGenFinset_iff (n : ℕ) (g : PathGen) :
    g ∈ pathGenFinset n ↔ g.inPath n := by
  cases g with
  | vert i => simp [pathGenFinset, PathGen.inPath]
  | edge i =>
    simp only [pathGenFinset, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      PathGen.inPath]
    constructor
    · rintro (⟨_, _, h⟩ | ⟨j, hj, h⟩)
      · cases h
      · cases h; omega
    · intro hi; right; exact ⟨i, by omega, rfl⟩

/-- `PathSub k n U p` is finite-dimensional over `k`. -/
instance (n : ℕ) (U : Finset ℕ) (p : ℕ) : Module.Finite k (PathSub k n U p) := by
  let S₀ : Finset (Finset PathGen) := (pathGenFinset n).powersetCard p
  let f : (S₀ → k) →ₗ[k] ExtAlg k :=
    { toFun := fun g ↦ ∑ s : S₀, g s • mono s.val
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r _ ↦ by simp [Finset.smul_sum, mul_smul] }
  have hle : PathSub k n U p ≤ LinearMap.range f := fun α hα ↦ by
    refine ⟨fun s ↦ α s.val, ?_⟩
    ext T
    rw [show (f fun s ↦ α s.val) T = ∑ s : S₀, α s.val * (if s.val = T then 1 else 0) by
      change (∑ s : S₀, α s.val • mono s.val) T = _
      rw [extAlg_sum_apply]
      exact Finset.sum_congr rfl fun s _ ↦ by simp [mono, Finsupp.single_apply, eq_comm]]
    by_cases hT : T ∈ S₀
    · rw [Finset.sum_eq_single ⟨T, hT⟩
        (fun s _ hs ↦ by simp [show s.val ≠ T from fun h ↦ hs (Subtype.ext h)])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    · rw [Finset.sum_eq_zero fun s _ ↦ by simp [show s.val ≠ T from fun h ↦ hT (h ▸ s.property)]]
      by_contra hne
      have hprop := hα T (Ne.symm hne)
      exact hT (Finset.mem_powersetCard.mpr
        ⟨fun g hg ↦ (mem_pathGenFinset_iff n g).mpr (hprop.1 g hg), hprop.2.2⟩)
  exact Module.Finite.of_injective (Submodule.inclusion hle)
    (Submodule.inclusion_injective hle)

/-- `HSub k n U p` is finite-dimensional over `k`. -/
instance (n : ℕ) (U : Finset ℕ) (p : ℕ) : Module.Finite k (HSub k n U p) :=
  inferInstance

/-- Cocycle constructor into `HSub k n U p`. -/
noncomputable def mkHSub {n : ℕ} {U : Finset ℕ} {p : ℕ}
    (α : PathSub k n U p) (hα : Q α.val = 0) : HSub k n U p :=
  Submodule.Quotient.mk ⟨α, Subtype.ext hα⟩

lemma mkHSub_eq_zero_iff {n : ℕ} {U : Finset ℕ} {p : ℕ}
    (α : PathSub k n U p) (hα : Q α.val = 0) :
    mkHSub k α hα = 0 ↔
      match p with
      | 0 => α.val = 0
      | q + 1 => ∃ β : PathSub k n U q, Q β.val = α.val := by
  rw [mkHSub, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  cases p with
  | zero =>
    simp only [prevImg, Submodule.mem_bot]
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
  | succ q =>
    simp only [prevImg, LinearMap.mem_range]
    exact ⟨fun ⟨β, hβ⟩ ↦ ⟨β, congrArg Subtype.val hβ⟩,
      fun ⟨β, hβ⟩ ↦ ⟨β, Subtype.ext hβ⟩⟩

/-- Essential level `n = 0`: `HEss k 0 0` has dimension `1`. -/
lemma finrank_HEss_zero_zero : Module.finrank k (HEss k 0 0) = 1 := by
  let evalEmpty : LinearMap.ker (QSub k 0 (Finset.range 0) 0) →ₗ[k] k :=
    { toFun := fun x ↦ x.val.val ∅
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hto : ∀ x : LinearMap.ker (QSub k 0 (Finset.range 0) 0),
      x ∈ (prevImg k (C := fun q ↦ ↥(PathSub k 0 (Finset.range 0) q))
        (QSub k 0 (Finset.range 0)) 0).comap
        (LinearMap.ker (QSub k 0 (Finset.range 0) 0)).subtype → evalEmpty x = 0 := by
    intro x hx
    have h0 : x.val.val = 0 := congrArg Subtype.val hx
    change x.val.val ∅ = 0; rw [h0]; rfl
  let fwd : HEss k 0 0 →ₗ[k] k := Submodule.liftQ _ evalEmpty hto
  have heq : HEss k 0 0 ≃ₗ[k] k :=
    LinearEquiv.ofLinearMap fwd
      { toFun := fun c ↦ mkHSub k
          ⟨c • mono ∅, fun S hS ↦ by
            have hS0 : S = ∅ := by
              by_contra hne; apply hS; simp [mono, Ne.symm hne]
            subst hS0; simp [monoInPath, monoSupp]⟩
          (by simp)
        map_add' := fun a b ↦ (Submodule.Quotient.eq _).mpr (by
          rw [Submodule.mem_comap]; change (⟨(a + b) • mono ∅, _⟩ : PathSub k 0 _ 0) -
            (⟨a • mono ∅, _⟩ + ⟨b • mono ∅, _⟩) = 0
          exact Subtype.ext (by
            change (a + b) • mono ∅ - (a • mono ∅ + b • mono ∅) = 0
            rw [add_smul, sub_self]))
        map_smul' := fun r a ↦ (Submodule.Quotient.eq _).mpr (by
          rw [Submodule.mem_comap]; change (⟨(r • a) • mono ∅, _⟩ : PathSub k 0 _ 0) -
            r • ⟨a • mono ∅, _⟩ = 0
          exact Subtype.ext (by
            change (r * a) • mono ∅ - r • (a • mono ∅) = 0
            rw [mul_smul, sub_self])) }
      (LinearMap.ext fun c ↦ by
        change (c • mono (k := k) ∅) ∅ = c
        simp [mono])
      (LinearMap.ext fun q ↦ by
        obtain ⟨⟨α, hα⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        change mkHSub k ⟨α.val ∅ • mono ∅, _⟩ (by simp) = mkHSub k α (congrArg Subtype.val hα)
        apply (Submodule.Quotient.eq _).mpr
        rw [Submodule.mem_comap]
        change (⟨α.val ∅ • mono ∅, _⟩ : PathSub k 0 (Finset.range 0) 0) - α = 0
        apply Subtype.ext; ext S
        by_cases hS : S = ∅
        · subst hS; change (α.val ∅ • mono ∅) ∅ - α.val ∅ = 0; simp [mono]
        · have hαS : α.val S = 0 := by
            by_contra hne
            have hc := (α.property S hne).2.2
            exact hS (Finset.card_eq_zero.mp hc)
          change (α.val ∅ • mono ∅) S - α.val S = 0
          simp [mono, Ne.symm hS, hαS])
  rw [heq.finrank_eq, Module.finrank_self]

/-- Essential level `n = 0`: `HEss k 0 (p + 1)` has dimension `0`. -/
lemma finrank_HEss_zero_succ (p : ℕ) : Module.finrank k (HEss k 0 (p + 1)) = 0 := by
  have hsub : Subsingleton (PathSub k 0 (Finset.range 0) (p + 1)) :=
    ⟨fun α β ↦ Subtype.ext <| by
      ext S
      have h0 : ∀ γ : PathSub k 0 (Finset.range 0) (p + 1), γ.val S = 0 := fun γ ↦ by
        by_contra hne
        have ⟨hin, _, hcard⟩ := γ.property S hne
        obtain ⟨g, hg⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hgp := hin g hg
        cases g <;> simp [PathGen.inPath] at hgp
      rw [h0 α, h0 β]⟩
  exact Module.finrank_zero_of_subsingleton

end Subcomplexes

end DaniMainkar.PathGraphs
