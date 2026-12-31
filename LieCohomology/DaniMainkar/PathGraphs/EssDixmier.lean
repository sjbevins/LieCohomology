/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.PathGraphs.Operators

/-!
# Essential Dixmier decomposition for path graphs

Defines the five canonical subspaces `PSpace`, `BSpace`, `TSpace`, `QSpace`, and `RSpace` of
`HEss k n p` from `arXiv:2611.17014v2`, §3, and proves Lemma 3.2:
* `opCPair_injective`: injectivity of the combined triple Massey operator `opCPair`;
* `ess_dixmier_finrank`: for `n ≥ 2` and `p ≥ 1`,
  `dim HEss k n p = dim PSpace k n p + dim BSpace k n p + dim TSpace k n p`.
-/

@[expose] public section

namespace DaniMainkar.PathGraphs

variable (k : Type) [Field k]

/-- Injectivity helper: if a Dixmier combination `v · (αA + η) + e · (ω₁ + ω₂) + v ∧ e · αB`
is a coboundary in `PathE k n (p + 1)`, then `[ω₁] = 0` and `[ω₂] = 0`. -/
lemma edge_proj_of_dixmier_eq_zero {n p : ℕ} (hn : 2 ≤ n)
    {αA : PathE k (n - 1) p} {αB : ExtAlg k}
    (hαB : ∀ S, αB S ≠ 0 → monoInPath (n - 1) S)
    {u₁ : KEss k (n - 1) (by omega) p} {u₂ : KEssTilde k (n - 2) p}
    {η : PathE k (n - 1) p} {ω₁ : PathE k (n - 1) p} {ω₂ : PathE k (n - 2) p}
    (hQ₁ : Q ω₁.val = 0) (hQ₂ : Q ω₂.val = 0)
    (h₁ : u₁.val = mkHSub k ω₁ hQ₁) (h₂ : u₂.val = mkHSub k ω₂ hQ₂)
    {ψ : PathE k n p}
    (heq : mulGen (.vert (n - 1)) (αA.val + η.val) +
      mulGen (.edge (n - 2)) (ω₁.val + ω₂.val) +
      mulGen (.vert (n - 1)) (mulGen (.edge (n - 2)) αB) = Q ψ.val) :
    u₁ = 0 ∧ u₂ = 0 := by
  let v := PathGen.vert (n - 1); let e := PathGen.edge (n - 2)
  have hne : v ≠ e := by simp [v, e]
  have hlev := noGen_derivGen_inPath_pred hn fun S hS ↦ (ψ.property S hS).1
  have hQ := Q_top_four_eq n hn (noGen v (noGen e ψ.val)) (derivGen v (noGen e ψ.val))
    (noGen v (derivGen e ψ.val)) (derivGen e (derivGen v ψ.val))
  have hsp := split_top_gen n hn ψ.val
  dsimp only at hQ hsp
  rw [← hsp, ← heq] at hQ
  have hv_no : ∀ {γ : ExtAlg k}, (∀ S, γ S ≠ 0 → monoInPath (n - 1) S) → noGen v γ = γ :=
    fun h ↦ noGen_eq_self_of_not_inPath (by simp [v, PathGen.inPath]) h
  have he_no : ∀ {γ : ExtAlg k}, (∀ S, γ S ≠ 0 → monoInPath (n - 1) S) → noGen e γ = γ :=
    fun h ↦ noGen_eq_self_of_not_inPath (by simp [e, PathGen.inPath]; omega) h
  have hω_in : ∀ S, (ω₁.val + ω₂.val) S ≠ 0 → monoInPath (n - 1) S := fun S hS ↦ by
    by_cases h0 : ω₁.val S = 0
    · exact monoInPath_mono (by omega) (ω₂.property S (by simpa [h0] using hS)).1
    · exact (ω₁.property S h0).1
  have hC_in : ∀ S, (-Q (noGen v (derivGen e ψ.val)) - (ω₁.val + ω₂.val)) S ≠ 0 →
      monoInPath (n - 1) S := fun S hS ↦ by
    by_cases h0 : (-Q (noGen v (derivGen e ψ.val))) S = 0
    · exact hω_in S (fun hz ↦ hS (by rw [sub_apply, h0, hz, sub_zero]))
    · exact Q_preserves_inPath hlev.2.2.1 S (by simpa using h0)
  have hA_in : ∀ S, (-Q (derivGen v (noGen e ψ.val)) -
      mulGen (.vert (n - 2)) (noGen v (derivGen e ψ.val)) - (αA.val + η.val)) S ≠ 0 →
      monoInPath (n - 1) S := fun S hS ↦ by
    by_cases h0 : (αA.val + η.val) S = 0
    · rw [sub_apply, h0, sub_zero] at hS
      by_cases h0' : (-Q (derivGen v (noGen e ψ.val))) S = 0
      · exact mulGen_preserves_inPath
          (show (PathGen.vert (n - 2)).inPath (n - 1) by dsimp [PathGen.inPath]; omega)
          hlev.2.2.1 S (fun hz ↦ hS (by rw [sub_apply, h0', hz, sub_zero]))
      · exact Q_preserves_inPath hlev.2.1 S (by simpa using h0')
    · by_cases ha : αA.val S = 0
      · exact (η.property S (by simpa [ha] using h0)).1
      · exact (αA.property S ha).1
  have hB_in : ∀ S, (Q (derivGen e (derivGen v ψ.val)) - αB) S ≠ 0 →
      monoInPath (n - 1) S := fun S hS ↦ by
    by_cases h0 : Q (derivGen e (derivGen v ψ.val)) S = 0
    · exact hαB S (fun hz ↦ hS (by rw [sub_apply, h0, hz, sub_zero]))
    · exact Q_preserves_inPath hlev.2.2.2 S h0
  have hz : Q (noGen v (noGen e ψ.val)) +
      mulGen v (-Q (derivGen v (noGen e ψ.val)) -
        mulGen (.vert (n - 2)) (noGen v (derivGen e ψ.val)) - (αA.val + η.val)) +
      mulGen e (-Q (noGen v (derivGen e ψ.val)) - (ω₁.val + ω₂.val)) +
      mulGen v (mulGen e (Q (derivGen e (derivGen v ψ.val)) - αB)) = 0 := by
    rw [map_sub, map_sub, map_sub, ← sub_eq_zero.mpr hQ.symm]
    dsimp only [v, e]; simp only [map_sub]; abel
  have hCeq : -Q (noGen v (derivGen e ψ.val)) = ω₁.val + ω₂.val :=
    sub_eq_zero.mp ((top_four_eq_zero_iff hne
      (hv_no (Q_preserves_inPath hlev.1)) (he_no (Q_preserves_inPath hlev.1))
      (hv_no hA_in) (he_no hA_in) (hv_no hC_in) (he_no hC_in)
      (hv_no hB_in) (he_no hB_in)).mp hz).2.2.1
  have hQω1 : Q (-projSupp (Finset.range (n - 1)) (noGen v (derivGen e ψ.val))) = ω₁.val := by
    rw [map_neg, Q_projSupp, ← map_neg, hCeq, map_add,
      show projSupp (Finset.range (n - 1)) ω₁.val = ω₁.val from
        (projPred_eq_self_iff _ _).mpr fun S hS ↦ (ω₁.property S hS).2.1]
    have h0 : projSupp (Finset.range (n - 1)) ω₂.val = 0 := by
      ext S; rw [projSupp, projPred_apply, zero_apply]
      split_ifs with hs
      · by_contra hne'
        have := congrArg Finset.card ((ω₂.property S hne').2.1.symm.trans hs)
        simp only [Finset.card_range] at this; omega
      · rfl
    rw [h0, add_zero]
  have hQω2 : Q (-projSupp (Finset.range (n - 2)) (noGen v (derivGen e ψ.val))) = ω₂.val := by
    rw [map_neg, Q_projSupp, ← map_neg, hCeq, map_add,
      show projSupp (Finset.range (n - 2)) ω₂.val = ω₂.val from
        (projPred_eq_self_iff _ _).mpr fun S hS ↦ (ω₂.property S hS).2.1]
    have h0 : projSupp (Finset.range (n - 2)) ω₁.val = 0 := by
      ext S; rw [projSupp, projPred_apply, zero_apply]
      split_ifs with hs
      · by_contra hne'
        have := congrArg Finset.card ((ω₁.property S hne').2.1.symm.trans hs)
        simp only [Finset.card_range] at this; omega
      · rfl
    rw [h0, zero_add]
  have hdegC : ∀ S, (noGen v (derivGen e ψ.val)) S ≠ 0 → S.card = p - 1 := fun S hS ↦ by
    rw [noGen_apply_eq] at hS; split_ifs at hS with hvS; · exact (hS rfl).elim
    rw [derivGen_apply_eq] at hS; split_ifs at hS with heS; · exact (hS rfl).elim
    have hnz : ψ.val (insert e S) ≠ 0 := fun hz ↦ hS (by rw [hz, mul_zero])
    have hc := (ψ.property _ hnz).2.2
    rw [Finset.card_insert_of_notMem heS] at hc; omega
  constructor
  · apply Subtype.ext; rw [h₁]; change mkHSub k ω₁ hQ₁ = 0; rw [mkHSub_eq_zero_iff]
    cases p with
    | zero =>
      ext T; by_cases hT : T.card = 0
      · rw [← hQω1]; exact Q_apply_card_zero _ hT
      · by_contra hne'; exact hT (ω₁.property T hne').2.2
    | succ r =>
      refine ⟨⟨-projSupp (Finset.range (n - 1)) (noGen v (derivGen e ψ.val)), fun T hT ↦ ?_⟩, hQω1⟩
      rw [neg_apply, neg_ne_zero, projSupp, projPred_apply] at hT
      split_ifs at hT with hs
      · exact ⟨hlev.2.2.1 T hT, hs, by simpa using hdegC T hT⟩
      · exact (hT rfl).elim
  · apply Subtype.ext; rw [h₂]; change mkHSub k ω₂ hQ₂ = 0; rw [mkHSub_eq_zero_iff]
    cases p with
    | zero =>
      ext T; by_cases hT : T.card = 0
      · rw [← hQω2]; exact Q_apply_card_zero _ hT
      · by_contra hne'; exact hT (ω₂.property T hne').2.2
    | succ r =>
      refine ⟨⟨-projSupp (Finset.range (n - 2)) (noGen v (derivGen e ψ.val)), fun T hT ↦ ?_⟩, hQω2⟩
      rw [neg_apply, neg_ne_zero, projSupp, projPred_apply] at hT
      split_ifs at hT with hs
      · exact ⟨inPath_pred_two_of_supp hn (hlev.2.2.1 T hT) hs, hs, by simpa using hdegC T hT⟩
      · exact (hT rfl).elim

/-- Image `A_n(ℋ_{n-1}^{p-1}) ⊆ ℋ_n^p` (dimension `p_{n,p}`). -/
noncomputable def PSpace : (n p : ℕ) → Submodule k (HEss k n p)
  | 0, _ => ⊥
  | _, 0 => ⊥
  | n + 1, p + 1 => LinearMap.range (opA k (n + 1) (Nat.succ_pos n) p)

/-- Image `B_n(ℋ_{n-1}^{p-2} ⊕ I_{n-1}(ℋ_{n-2}^{p-2})) ⊆ ℋ_n^p` (dimension `q_{n,p} + r_{n,p}`). -/
noncomputable def BSpace : (n p : ℕ) → Submodule k (HEss k n p)
  | 0, _ => ⊥
  | 1, _ => ⊥
  | _, 0 => ⊥
  | _, 1 => ⊥
  | n + 2, p + 2 => LinearMap.range (opBPair k (n + 2) (by omega) p)

/-- Image `C_n(𝒦_{n-1}^{p-1} ⊕ I_{n-1}(𝒦̃_{n-2}^{p-1})) ⊆ ℋ_n^p` (dimension `t_{n,p}`). -/
noncomputable def TSpace : (n p : ℕ) → Submodule k (HEss k n p)
  | 0, _ => ⊥
  | 1, _ => ⊥
  | _, 0 => ⊥
  | n + 2, p + 1 => LinearMap.range (opCPair k (n + 2) (by omega) p)

/-- Kernel part `Q_n^p = BSpace k n p ⊓ ker(A_{n+1})` (dimension `q_{n,p}`). -/
noncomputable def QSpace (n p : ℕ) : Submodule k (HEss k n p) :=
  BSpace k n p ⊓ LinearMap.ker (opA k (n + 1) (Nat.succ_pos n) p)

/-- Image part `R_n^p = A_{n+1}(BSpace k n p) ⊆ ℋ_{n+1}^{p+1}` (dimension `r_{n,p}`). -/
noncomputable def RSpace (n p : ℕ) : Submodule k (HEss k (n + 1) (p + 1)) :=
  (BSpace k n p).map (opA k (n + 1) (Nat.succ_pos n) p)

/-- Injectivity of `opCPair` (part of Lemma 3.2). -/
theorem opCPair_injective (n : ℕ) (hn : 2 ≤ n) (p : ℕ) :
    Function.Injective (opCPair k n hn p) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨u₁, u₂⟩ h
  obtain ⟨ω₁, η₁, hQ₁, hη₁, hu₁, heq₁⟩ := opC1_spec k hn u₁
  obtain ⟨ω₂, η₂, hQ₂, hη₂, hu₂, heq₂⟩ := opC2_spec k hn u₂
  change opC1 k n hn p u₁ + opC2 k n hn p u₂ = 0 at h
  rw [heq₁, heq₂, ← mkHSub_add] at h
  have hsum_eq : mkHSub k
      ⟨mulGen (.vert (n - 1)) (η₁.val + η₂.val) +
        mulGen (.edge (n - 2)) (ω₁.val + ω₂.val),
        by
          simpa [map_add] using Submodule.add_mem _
            (mulVert_mem_PathE k (by omega) (Submodule.add_mem _ η₁.property η₂.property))
            (Submodule.add_mem _
              (mulEdge1_mem_PathE k hn ω₁.property) (mulEdge2_mem_PathE k hn ω₂.property))⟩
      (by
        have h1 := massey_cocycle k hn hQ₁ hη₁
        have h2 := massey_cocycle k hn hQ₂ hη₂
        simpa [map_add, add_add_add_comm] using congrArg₂ (· + ·) h1 h2) = 0 := by
    rw [← h]; exact mkHSub_congr k (by dsimp only [Submodule.coe_add]; simp only [map_add]; abel)
  rw [mkHSub_eq_zero_iff] at hsum_eq
  obtain ⟨ψ, hψ⟩ := hsum_eq
  have h0 := edge_proj_of_dixmier_eq_zero k hn (αA := 0) (αB := 0) (η := η₁ + η₂)
    (fun _ hz ↦ (hz rfl).elim) hQ₁ hQ₂ hu₁ hu₂ (ψ := ψ)
    (by simpa only [Submodule.coe_add, Submodule.coe_zero, map_add, map_zero,
      add_zero, zero_add] using hψ.symm)
  exact Prod.ext h0.1 h0.2

private lemma sup_dixmier_rem_zero {m : ℕ}
    {α : PathE k (m + 2) 1} {hQ0 : Q α.val = 0}
    {αA αC αB : ExtAlg k}
    (hsplit : α.val = mulGen (.vert (m + 1)) αA + mulGen (.edge m) αC +
      mulGen (.vert (m + 1)) (mulGen (.edge m) αB))
    (hrelA : mulGen (.vert m) αC = -Q αA)
    (hαA_mem : αA ∈ PathE k (m + 1) 0)
    (hB0 : αB = 0)
    {αC1 αC2 : ExtAlg k} (hαC_eq : αC = αC1 + αC2)
    {u₁ : KEss k (m + 1) (Nat.succ_pos m) 0} {u₂ : KEssTilde k m 0}
    {ω₁ η₁ : PathE k (m + 2 - 1) 0} {ω₂ : PathE k (m + 2 - 2) 0} {η₂ : PathE k (m + 2 - 1) 0}
    (hQω₁ : Q ω₁.val = 0) (hη₁ : mulGen (.vert (m + 2 - 2)) ω₁.val = -Q η₁.val)
    (hQω₂ : Q ω₂.val = 0) (hη₂ : mulGen (.vert (m + 2 - 2)) ω₂.val = -Q η₂.val)
    (hη₁' : mulGen (.vert m) ω₁.val = -Q η₁.val)
    (hη₂' : mulGen (.vert m) ω₂.val = -Q η₂.val)
    (he1 : αC1 = ω₁.val) (he2 : αC2 = ω₂.val)
    (hC₁_eq : opC1 k (m + 2) (by omega) 0 u₁ =
      mkHSub k ⟨mulGen (.vert (m + 2 - 1)) η₁.val + mulGen (.edge (m + 2 - 2)) ω₁.val,
        Submodule.add_mem _ (mulVert_mem_PathE k (by omega) η₁.property)
          (mulEdge1_mem_PathE k (by omega) ω₁.property)⟩
        (massey_cocycle k (by omega) hQω₁ hη₁))
    (hC₂_eq : opC2 k (m + 2) (by omega) 0 u₂ =
      mkHSub k ⟨mulGen (.vert (m + 2 - 1)) η₂.val + mulGen (.edge (m + 2 - 2)) ω₂.val,
        Submodule.add_mem _ (mulVert_mem_PathE k (by omega) η₂.property)
          (mulEdge2_mem_PathE k (by omega) ω₂.property)⟩
        (massey_cocycle k (by omega) hQω₂ hη₂)) :
    ∃ (αA' : PathE k (m + 1) 0) (hQA' : Q αA'.val = 0)
      (hB_e : mulGen (.vert (m + 1)) (mulGen (.edge m) αB) ∈ PathE k (m + 2) 1)
      (hQB : Q (mulGen (.vert (m + 1)) (mulGen (.edge m) αB)) = 0),
      mkHSub k ⟨mulGen (.vert (m + 1)) (mulGen (.edge m) αB), hB_e⟩ hQB ∈
        BSpace k (m + 2) 1 ∧
      mkHSub k α hQ0 - opCPair k (m + 2) (by omega) 0 (u₁, u₂) =
        opA k (m + 2) (by omega) 0 (mkHSub k αA' hQA') +
          mkHSub k ⟨mulGen (.vert (m + 1)) (mulGen (.edge m) αB), hB_e⟩ hQB := by
  have hQA' : Q (αA - η₁.val - η₂.val) = 0 := by
    rw [map_sub, map_sub, show Q αA = -mulGen (.vert m) αC by rw [hrelA, neg_neg],
      show Q η₁.val = -mulGen (.vert m) ω₁.val by rw [hη₁', neg_neg],
      show Q η₂.val = -mulGen (.vert m) ω₂.val by rw [hη₂', neg_neg],
      hαC_eq, he1, he2, map_add]; abel
  refine ⟨⟨αA - η₁.val - η₂.val,
      Submodule.sub_mem _ (Submodule.sub_mem _ hαA_mem η₁.property) η₂.property⟩,
    hQA', by simp [hB0], by simp [hB0],
    by
      change mkHSub k ⟨mulGen (.vert (m + 1)) (mulGen (.edge m) αB), _⟩ _ = 0
      rw [mkHSub_eq_zero_iff]
      exact ⟨⟨0, Submodule.zero_mem _⟩, by simp [hB0]⟩, ?_⟩
  change mkHSub k α hQ0 - (opC1 k (m + 2) (by omega) 0 u₁ + opC2 k (m + 2) (by omega) 0 u₂) = _
  rw [hC₁_eq, hC₂_eq, opA_mkHSub, ← mkHSub_add, ← mkHSub_sub, ← mkHSub_add]
  apply mkHSub_congr k
  change α.val - ((mulGen (.vert (m + 2 - 1)) η₁.val + mulGen (.edge (m + 2 - 2)) ω₁.val) +
      (mulGen (.vert (m + 2 - 1)) η₂.val + mulGen (.edge (m + 2 - 2)) ω₂.val)) =
    mulGen (.vert (m + 2 - 1)) (αA - η₁.val - η₂.val) +
      mulGen (.vert (m + 1)) (mulGen (.edge m) αB)
  rw [hsplit, hαC_eq, he1, he2, hB0, map_zero, map_zero, add_zero]
  simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
    map_add, map_sub]; abel

private lemma sup_dixmier_rem_succ {m r : ℕ}
    {α : PathE k (m + 2) (r + 2)} {hQ0 : Q α.val = 0}
    {αA αC : ExtAlg k}
    (hsplit : α.val = mulGen (.vert (m + 1)) αA + mulGen (.edge m) αC +
      mulGen (.vert (m + 1)) (mulGen (.edge m)
        (derivGen (.edge m) (derivGen (.vert (m + 1)) α.val))))
    (hlevB : ∀ T, (derivGen (.edge (m + 2 - 2)) (derivGen (.vert (m + 2 - 1)) α.val)) T ≠ 0 →
      monoInPath (m + 2 - 1) T)
    (hQαB : Q (derivGen (.edge m) (derivGen (.vert (m + 1)) α.val)) = 0)
    (hrelA : mulGen (.vert m) αC = -Q αA)
    (hαA_mem : αA ∈ PathE k (m + 1) (r + 1))
    {αC1 αC2 : ExtAlg k} (hαC_eq : αC = αC1 + αC2)
    {u₁ : KEss k (m + 1) (Nat.succ_pos m) (r + 1)} {u₂ : KEssTilde k m (r + 1)}
    {ω₁ η₁ : PathE k (m + 2 - 1) (r + 1)}
    {ω₂ : PathE k (m + 2 - 2) (r + 1)} {η₂ : PathE k (m + 2 - 1) (r + 1)}
    (hQω₁ : Q ω₁.val = 0) (hη₁ : mulGen (.vert (m + 2 - 2)) ω₁.val = -Q η₁.val)
    (hQω₂ : Q ω₂.val = 0) (hη₂ : mulGen (.vert (m + 2 - 2)) ω₂.val = -Q η₂.val)
    {ξ₁ : PathE k (m + 1) r} (hξ₁ : Q ξ₁.val = αC1 - ω₁.val)
    {ξ₂ : PathE k m r} (hξ₂ : Q ξ₂.val = αC2 - ω₂.val)
    (hC₁_eq : opC1 k (m + 2) (by omega) (r + 1) u₁ =
      mkHSub k ⟨mulGen (.vert (m + 2 - 1)) η₁.val + mulGen (.edge (m + 2 - 2)) ω₁.val,
        Submodule.add_mem _ (mulVert_mem_PathE k (by omega) η₁.property)
          (mulEdge1_mem_PathE k (by omega) ω₁.property)⟩
        (massey_cocycle k (by omega) hQω₁ hη₁))
    (hC₂_eq : opC2 k (m + 2) (by omega) (r + 1) u₂ =
      mkHSub k ⟨mulGen (.vert (m + 2 - 1)) η₂.val + mulGen (.edge (m + 2 - 2)) ω₂.val,
        Submodule.add_mem _ (mulVert_mem_PathE k (by omega) η₂.property)
          (mulEdge2_mem_PathE k (by omega) ω₂.property)⟩
        (massey_cocycle k (by omega) hQω₂ hη₂)) :
    let αB := derivGen (.edge m) (derivGen (.vert (m + 1)) α.val)
    ∃ (αA' : PathE k (m + 1) (r + 1)) (hQA' : Q αA'.val = 0)
      (hB_e : mulGen (.vert (m + 1)) (mulGen (.edge m) αB) ∈ PathE k (m + 2) (r + 2))
      (hQB : Q (mulGen (.vert (m + 1)) (mulGen (.edge m) αB)) = 0),
      mkHSub k ⟨mulGen (.vert (m + 1)) (mulGen (.edge m) αB), hB_e⟩ hQB ∈
        BSpace k (m + 2) (r + 2) ∧
      mkHSub k α hQ0 - opCPair k (m + 2) (by omega) (r + 1) (u₁, u₂) =
        opA k (m + 2) (by omega) (r + 1) (mkHSub k αA' hQA') +
          mkHSub k ⟨mulGen (.vert (m + 1)) (mulGen (.edge m) αB), hB_e⟩ hQB := by
  intro αB
  have hη₁' : mulGen (.vert m) ω₁.val = -Q η₁.val := by
    simpa only [show m + 2 - 2 = m by omega] using hη₁
  have hη₂' : mulGen (.vert m) ω₂.val = -Q η₂.val := by
    simpa only [show m + 2 - 2 = m by omega] using hη₂
  let αA' := αA - η₁.val - η₂.val - mulGen (.vert m) (ξ₁.val + ξ₂.val)
  have hαA'_mem : αA' ∈ PathE k (m + 1) (r + 1) :=
    Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ hαA_mem η₁.property)
      η₂.property) (by
        rw [map_add]; exact Submodule.add_mem _
          (mulTopVert_mem_PathE k (n := m + 1) (by omega) ξ₁.property)
          (mulVert_mem_PathE k (n := m + 1) (by omega) ξ₂.property))
  have hQA' : Q αA' = 0 := by
    have hq1 : Q αA = -mulGen (.vert m) (αC1 + αC2) := by
      rw [← hαC_eq, hrelA, neg_neg]
    rw [show αA' = αA - η₁.val - η₂.val - mulGen (.vert m) (ξ₁.val + ξ₂.val) from rfl,
      map_sub, map_sub, map_sub, hq1,
      show Q η₁.val = -mulGen (.vert m) ω₁.val by rw [hη₁', neg_neg],
      show Q η₂.val = -mulGen (.vert m) ω₂.val by rw [hη₂', neg_neg],
      Q_mulGen_vert, map_add Q, hξ₁, hξ₂]
    simp only [map_add, map_sub]; abel
  have hαB_split := split_ess_pred (show 2 ≤ m + 2 by omega) (q := r) hlevB
    (fun S hS ↦ by
      rw [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega] at hS
      rw [derivGen_apply_eq] at hS; split_ifs at hS with heS; · exact (hS (by simp)).elim
      rw [derivGen_apply_eq] at hS; split_ifs at hS with hvS; · exact (hS (by simp)).elim
      have hnz : α.val (insert (.vert (m + 1)) (insert (.edge m) S)) ≠ 0 := by
        intro hz; apply hS; rw [hz, mul_zero, mul_zero]
      have hsupp := (α.property _ hnz).2.1
      intro x hx
      have hx' : x ∈ monoSupp (insert (PathGen.vert (m + 1)) (insert (PathGen.edge m) S)) := by
        rw [hsupp]; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega)
      obtain ⟨g, hg, hgx⟩ := Finset.mem_biUnion.mp hx'
      rcases Finset.mem_insert.mp hg with rfl | hg'
      · simp [PathGen.verts] at hgx; have := Finset.mem_range.mp hx; omega
      · rcases Finset.mem_insert.mp hg' with rfl | hgS
        · simp [PathGen.verts] at hgx; have := Finset.mem_range.mp hx; omega
        · exact Finset.mem_biUnion.mpr ⟨g, hgS, hgx⟩)
    (fun S hS ↦ by
      rw [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega] at hS
      rw [derivGen_apply_eq] at hS; split_ifs at hS with heS; · exact (hS (by simp)).elim
      rw [derivGen_apply_eq] at hS; split_ifs at hS with hvS; · exact (hS (by simp)).elim
      have hnz : α.val (insert (.vert (m + 1)) (insert (.edge m) S)) ≠ 0 := by
        intro hz; apply hS; rw [hz, mul_zero, mul_zero]
      have hc := (α.property _ hnz).2.2
      rw [Finset.card_insert_of_notMem hvS, Finset.card_insert_of_notMem heS] at hc; omega)
  let αB1 := projSupp (Finset.range (m + 1)) αB
  let αB2 := projSupp (Finset.range m) αB
  have hαB1_mem : αB1 ∈ PathE k (m + 1) r := by
    simpa only [αB1, αB, show m + 2 - 1 = m + 1 by omega,
      show m + 2 - 2 = m by omega] using hαB_split.1
  have hαB2_mem : αB2 ∈ PathE k m r := by
    simpa only [αB2, αB, show m + 2 - 1 = m + 1 by omega,
      show m + 2 - 2 = m by omega] using hαB_split.2.1
  have hαB_eq : αB = αB1 + αB2 := by
    simpa only [αB1, αB2, αB, show m + 2 - 1 = m + 1 by omega,
      show m + 2 - 2 = m by omega] using hαB_split.2.2
  have hQB1 : Q αB1 = 0 := by rw [Q_projSupp, hQαB, map_zero]
  have hQB2 : Q αB2 = 0 := by rw [Q_projSupp, hQαB, map_zero]
  have hB1_e := mulB1_mem_PathE k (n := m + 2) (by omega) hαB1_mem
  have hB2_e := mulB2_mem_PathE k (n := m + 2) (by omega) hαB2_mem
  have hB_e : mulGen (.vert (m + 1)) (mulGen (.edge m) αB) ∈ PathE k (m + 2) (r + 2) := by
    rw [hαB_eq, map_add, map_add]; exact Submodule.add_mem _ hB1_e hB2_e
  have hQB : Q (mulGen (.vert (m + 1)) (mulGen (.edge m) αB)) = 0 := by
    rw [Q_mulGen_B m, hQαB, map_zero, map_zero]
  have hB_mem : mkHSub k ⟨mulGen (.vert (m + 1)) (mulGen (.edge m) αB), hB_e⟩ hQB ∈
      BSpace k (m + 2) (r + 2) :=
    ⟨(mkHSub k ⟨αB1, hαB1_mem⟩ hQB1, mkHSub k ⟨αB2, hαB2_mem⟩ hQB2), by
      change opB1 k (m + 2) (by omega) r (mkHSub k ⟨αB1, hαB1_mem⟩ hQB1) +
        opB2 k (m + 2) (by omega) r (mkHSub k ⟨αB2, hαB2_mem⟩ hQB2) = _
      rw [opB1_mkHSub, opB2_mkHSub, ← mkHSub_add]
      apply mkHSub_congr k
      change mulGen (.vert (m + 2 - 1)) (mulGen (.edge (m + 2 - 2)) αB1) +
          mulGen (.vert (m + 2 - 1)) (mulGen (.edge (m + 2 - 2)) αB2) =
        mulGen (.vert (m + 1)) (mulGen (.edge m) αB)
      rw [hαB_eq]; simp only [map_add, show m + 2 - 1 = m + 1 by omega,
        show m + 2 - 2 = m by omega]⟩
  refine ⟨⟨αA', hαA'_mem⟩, hQA', hB_e, hQB, hB_mem, ?_⟩
  change mkHSub k α hQ0 -
      (opC1 k (m + 2) (by omega) (r + 1) u₁ + opC2 k (m + 2) (by omega) (r + 1) u₂) =
    opA k (m + 2) (by omega) (r + 1) (mkHSub k ⟨αA', hαA'_mem⟩ hQA') +
      mkHSub k ⟨mulGen (.vert (m + 1)) (mulGen (.edge m) αB), hB_e⟩ hQB
  rw [hC₁_eq, hC₂_eq, opA_mkHSub, ← mkHSub_add, ← mkHSub_sub, ← mkHSub_add]
  have he1_e := mulEdge1_mem_PathE k (n := m + 2) (by omega) ξ₁.property
  have he2_e := mulEdge2_mem_PathE k (n := m + 2) (by omega) ξ₂.property
  have hQdiff : Q ((α.val - ((mulGen (.vert (m + 2 - 1)) η₁.val +
      mulGen (.edge (m + 2 - 2)) ω₁.val) +
      (mulGen (.vert (m + 2 - 1)) η₂.val + mulGen (.edge (m + 2 - 2)) ω₂.val))) -
      (mulGen (.vert (m + 2 - 1)) αA' + mulGen (.vert (m + 1)) (mulGen (.edge m) αB))) = 0 := by
    have hc1 := massey_cocycle k (n := m + 2) (by omega) hQω₁ hη₁
    have hc2 := massey_cocycle k (n := m + 2) (by omega) hQω₂ hη₂
    rw [map_add] at hc1 hc2
    have hQA'_v : Q (mulGen (.vert (m + 2 - 1)) αA') = 0 := by
      rw [Q_mulGen_vert, hQA', map_zero, neg_zero]
    simp only [map_sub, map_add, hQ0, hQA'_v, hQB]
    rw [show Q (mulGen (.vert (m + 2 - 1)) η₁.val) + Q (mulGen (.edge (m + 2 - 2)) ω₁.val) = 0
        from hc1,
      show Q (mulGen (.vert (m + 2 - 1)) η₂.val) + Q (mulGen (.edge (m + 2 - 2)) ω₂.val) = 0
        from hc2]
    abel
  have hdiff_zero : mkHSub k ⟨_, Submodule.sub_mem _
      (Submodule.sub_mem _ α.property (Submodule.add_mem _
        (Submodule.add_mem _ (mulVert_mem_PathE k (n := m + 2) (by omega) η₁.property)
          (mulEdge1_mem_PathE k (n := m + 2) (by omega) ω₁.property))
        (Submodule.add_mem _ (mulVert_mem_PathE k (n := m + 2) (by omega) η₂.property)
          (mulEdge2_mem_PathE k (n := m + 2) (by omega) ω₂.property))))
      (Submodule.add_mem _ (mulVert_mem_PathE k (n := m + 2) (by omega) hαA'_mem) hB_e)⟩
      hQdiff = 0 := by
    rw [mkHSub_eq_zero_iff]
    refine ⟨⟨-mulGen (.edge m) (ξ₁.val + ξ₂.val), by
      rw [map_add, neg_add]; exact Submodule.add_mem _
        (Submodule.neg_mem _ he1_e) (Submodule.neg_mem _ he2_e)⟩, ?_⟩
    dsimp only
    rw [map_neg, Q_mulGen_edge_eq m (ξ₁.val + ξ₂.val), map_add Q, hξ₁, hξ₂, hsplit, hαC_eq]
    simp only [αA', show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
      map_add, map_sub, neg_sub, sub_neg_eq_add]; abel
  exact sub_eq_zero.mp (by rw [← mkHSub_sub, ← hdiff_zero]; exact mkHSub_congr k rfl)

lemma sup_PSpace_BSpace_TSpace_eq_top (m q : ℕ) :
    PSpace k (m + 2) (q + 1) ⊔ BSpace k (m + 2) (q + 1) ⊔ TSpace k (m + 2) (q + 1) = ⊤ := by
  let P := PSpace k (m + 2) (q + 1)
  let B := BSpace k (m + 2) (q + 1)
  let T := TSpace k (m + 2) (q + 1)
  rw [eq_top_iff]; intro x _; obtain ⟨⟨α, hα⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  let v := PathGen.vert (m + 1); let e := PathGen.edge m
  have hne : v ≠ e := by simp [v, e]
  have hQ0 : Q α.val = 0 := congrArg Subtype.val hα
  have hlev := noGen_derivGen_inPath_pred (show 2 ≤ m + 2 by omega) (fun S hS ↦ (α.property S hS).1)
  have h0 := noGen_top_pair_eq_zero_of_PathE (show 2 ≤ m + 2 by omega) α.property
  let αA := derivGen v (noGen e α.val)
  let αC := noGen v (derivGen e α.val)
  let αB := derivGen e (derivGen v α.val)
  have hsplit : α.val = mulGen v αA + mulGen e αC + mulGen v (mulGen e αB) := by
    have := split_top_gen (m + 2) (by omega) α.val
    dsimp only [Nat.add_sub_cancel] at this
    rw [h0, zero_add] at this; exact this
  have hv_no : ∀ {γ : ExtAlg k}, (∀ S, γ S ≠ 0 → monoInPath (m + 1) S) → noGen v γ = γ :=
    fun h ↦ noGen_eq_self_of_not_inPath (by simp [v, PathGen.inPath]) h
  have he_no : ∀ {γ : ExtAlg k}, (∀ S, γ S ≠ 0 → monoInPath (m + 1) S) → noGen e γ = γ :=
    fun h ↦ noGen_eq_self_of_not_inPath (by simp [e, PathGen.inPath]) h
  have hQsplit : (0 : ExtAlg k) + mulGen v (-Q αA - mulGen (.vert m) αC) +
      mulGen e (-Q αC) + mulGen v (mulGen e (Q αB)) = 0 := by
    have := Q_top_four_eq (m + 2) (by omega) 0 αA αC αB
    dsimp only at this
    rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
      zero_add, ← hsplit, hQ0, map_zero] at this
    exact this.symm
  have hA_in : ∀ S, (-Q αA - mulGen (.vert m) αC) S ≠ 0 → monoInPath (m + 1) S := by
    intro S hS; by_cases h1 : (-Q αA) S = 0
    · exact mulGen_preserves_inPath
        (show (PathGen.vert m).inPath (m + 1) by dsimp [PathGen.inPath]; omega)
        hlev.2.2.1 S (by simpa [h1] using hS)
    · exact Q_preserves_inPath hlev.2.1 S (by simpa using h1)
  have h4 := (top_four_eq_zero_iff hne (by simp) (by simp)
    (hv_no hA_in) (he_no hA_in)
    (hv_no fun S hS ↦ Q_preserves_inPath hlev.2.2.1 S (by simpa using hS))
    (he_no fun S hS ↦ Q_preserves_inPath hlev.2.2.1 S (by simpa using hS))
    (hv_no (Q_preserves_inPath hlev.2.2.2)) (he_no (Q_preserves_inPath hlev.2.2.2))).mp hQsplit
  have hQαC : Q αC = 0 := neg_eq_zero.mp h4.2.2.1
  have hQαB : Q αB = 0 := h4.2.2.2
  have hrelA : mulGen (.vert m) αC = -Q αA := by
    have := sub_eq_zero.mp h4.2.1; rw [← this]
  have hαA_mem : αA ∈ PathE k (m + 1) q := fun S hS ↦ by
    refine ⟨hlev.2.1 S hS, ?_, ?_⟩
    · have hS' : α.val (insert v S) ≠ 0 ∧ v ∉ S ∧ e ∉ insert v S := by
        rw [derivGen_apply_eq] at hS; split_ifs at hS with hvS; · exact (hS (by simp)).elim
        rw [noGen_apply_eq] at hS; split_ifs at hS with heS; · exact (hS (by simp)).elim
        exact ⟨fun hz ↦ hS (by rw [hz, mul_zero]), hvS, heS⟩
      have hsupp := (α.property _ hS'.1).2.1
      ext x; refine ⟨fun hx ↦ Finset.mem_range.mpr ?_, fun hx ↦ ?_⟩
      · exact Finset.mem_range.mp (monoSupp_subset_range (hlev.2.1 S hS) hx)
      · have hx' : x ∈ monoSupp (insert v S) := by
          rw [hsupp]; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega)
        obtain ⟨g, hg, hgx⟩ := Finset.mem_biUnion.mp hx'
        rcases Finset.mem_insert.mp hg with rfl | hgS
        · simp only [v, PathGen.verts, Finset.mem_singleton] at hgx
          have := Finset.mem_range.mp hx; omega
        · exact Finset.mem_biUnion.mpr ⟨g, hgS, hgx⟩
    · rw [derivGen_apply_eq] at hS; split_ifs at hS with hvS; · exact (hS (by simp)).elim
      rw [noGen_apply_eq] at hS; split_ifs at hS with heS; · exact (hS (by simp)).elim
      have hc := (α.property _ (fun hz ↦ hS (by rw [hz, mul_zero]))).2.2
      rw [Finset.card_insert_of_notMem hvS] at hc; omega
  have hαC_split := split_ess_pred (show 2 ≤ m + 2 by omega) (q := q) hlev.2.2.1
    (fun S hS ↦ by
      rw [noGen_apply_eq] at hS; split_ifs at hS with hvS; · exact (hS (by simp)).elim
      rw [derivGen_apply_eq] at hS; split_ifs at hS with heS; · exact (hS (by simp)).elim
      have hsupp := (α.property _ (fun hz ↦ hS (by rw [hz, mul_zero]))).2.1
      intro x hx
      have hx' : x ∈ monoSupp (insert (PathGen.edge (m + 2 - 2)) S) := by
        rw [hsupp]; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega)
      obtain ⟨g, hg, hgx⟩ := Finset.mem_biUnion.mp hx'
      rcases Finset.mem_insert.mp hg with rfl | hgS
      · simp only [PathGen.verts, Finset.mem_insert, Finset.mem_singleton] at hgx
        have := Finset.mem_range.mp hx; omega
      · exact Finset.mem_biUnion.mpr ⟨g, hgS, hgx⟩)
    (fun S hS ↦ by
      rw [noGen_apply_eq] at hS; split_ifs at hS with hvS; · exact (hS (by simp)).elim
      rw [derivGen_apply_eq] at hS; split_ifs at hS with heS; · exact (hS (by simp)).elim
      have hc := (α.property _ (fun hz ↦ hS (by rw [hz, mul_zero]))).2.2
      rw [Finset.card_insert_of_notMem heS] at hc; omega)
  let αC1 := projSupp (Finset.range (m + 1)) αC
  let αC2 := projSupp (Finset.range m) αC
  have hαC1_mem : αC1 ∈ PathE k (m + 1) q := by
    simpa only [αC1, αC, v, e, show m + 2 - 1 = m + 1 by omega,
      show m + 2 - 2 = m by omega] using hαC_split.1
  have hαC2_mem : αC2 ∈ PathE k m q := by
    simpa only [αC2, αC, v, e, show m + 2 - 1 = m + 1 by omega,
      show m + 2 - 2 = m by omega] using hαC_split.2.1
  have hαC_eq : αC = αC1 + αC2 := by
    simpa only [αC1, αC2, αC, v, e, show m + 2 - 1 = m + 1 by omega,
      show m + 2 - 2 = m by omega] using hαC_split.2.2
  have hQαC1 : Q αC1 = 0 := by rw [Q_projSupp, hQαC, map_zero]
  have hQαC2 : Q αC2 = 0 := by rw [Q_projSupp, hQαC, map_zero]
  have hmulC1 : mulGen (.vert m) αC1 = -Q (projMult m 2 αA) := by
    have h1 := congrArg (projMult m 2) hrelA
    rw [hαC_eq, map_add, map_add, map_neg, ← Q_projMult] at h1
    have ha : projMult m 2 (mulGen (.vert m) αC1) = mulGen (.vert m) αC1 :=
      (projPred_eq_self_iff _ _).mpr (mult_of_mulVert_ess_pred (show 2 ≤ m + 2 by omega)
        hαC1_mem)
    have hb : projMult m 2 (mulGen (.vert m) αC2) = 0 := by
      ext S; rw [projMult, projPred_apply, zero_apply]
      split_ifs with hm
      · by_contra hnz
        have h1' := mult_of_mulVert_ess_pred2 (show 2 ≤ m + 2 by omega) hαC2_mem S hnz
        rw [show m + 2 - 2 = m by omega] at h1'; omega
      · rfl
    rw [ha, hb, add_zero] at h1; exact h1
  have hmulC2 : mulGen (.vert m) αC2 = -Q (projMult m 1 αA) := by
    have h1 := congrArg (projMult m 1) hrelA
    rw [hαC_eq, map_add, map_add, map_neg, ← Q_projMult] at h1
    have ha : projMult m 1 (mulGen (.vert m) αC1) = 0 := by
      ext S; rw [projMult, projPred_apply, zero_apply]
      split_ifs with hm
      · by_contra hnz
        have h1' := mult_of_mulVert_ess_pred (show 2 ≤ m + 2 by omega) hαC1_mem S hnz
        rw [show m + 2 - 2 = m by omega] at h1'; omega
      · rfl
    have hb : projMult m 1 (mulGen (.vert m) αC2) = mulGen (.vert m) αC2 :=
      (projPred_eq_self_iff _ _).mpr (mult_of_mulVert_ess_pred2 (show 2 ≤ m + 2 by omega)
        hαC2_mem)
    rw [ha, hb, zero_add] at h1; exact h1
  let u₁ : KEss k (m + 1) (Nat.succ_pos m) q :=
    ⟨mkHSub k ⟨αC1, hαC1_mem⟩ hQαC1, by
      rw [KEss, LinearMap.mem_ker, mulTopVert_mkHSub, mkHSub_eq_zero_iff]
      exact ⟨⟨-projMult m 2 αA, Submodule.neg_mem _ (projMult_mem_PathSub hαA_mem)⟩,
        by change Q (-projMult m 2 αA) = mulGen (.vert (m + 1 - 1)) αC1
           rw [show m + 1 - 1 = m by omega, map_neg, hmulC1]⟩⟩
  let u₂ : KEssTilde k m q :=
    ⟨mkHSub k ⟨αC2, hαC2_mem⟩ hQαC2, by
      rw [KEssTilde, LinearMap.mem_ker, opA_mkHSub, mkHSub_eq_zero_iff]
      exact ⟨⟨-projMult m 1 αA, Submodule.neg_mem _ (projMult_mem_PathSub hαA_mem)⟩,
        by change Q (-projMult m 1 αA) = mulGen (.vert (m + 1 - 1)) αC2
           rw [show m + 1 - 1 = m by omega, map_neg, hmulC2]⟩⟩
  obtain ⟨ω₁, η₁, hQω₁, hη₁, hu₁_eq, hC₁_eq⟩ := opC1_spec k (show 2 ≤ m + 2 by omega) u₁
  obtain ⟨ω₂, η₂, hQω₂, hη₂, hu₂_eq, hC₂_eq⟩ := opC2_spec k (show 2 ≤ m + 2 by omega) u₂
  have hη₁' : mulGen (.vert m) ω₁.val = -Q η₁.val := by
    simpa only [show m + 2 - 2 = m by omega] using hη₁
  have hη₂' : mulGen (.vert m) ω₂.val = -Q η₂.val := by
    simpa only [show m + 2 - 2 = m by omega] using hη₂
  have hd1 : mkHSub k ⟨αC1 - ω₁.val, Submodule.sub_mem _ hαC1_mem ω₁.property⟩
      (by rw [map_sub, hQαC1, hQω₁, sub_zero]) = 0 := sub_eq_zero.mpr hu₁_eq
  have hd2 : mkHSub k ⟨αC2 - ω₂.val, Submodule.sub_mem _ hαC2_mem ω₂.property⟩
      (by rw [map_sub, hQαC2, hQω₂, sub_zero]) = 0 := sub_eq_zero.mpr hu₂_eq
  have hT_mem : opCPair k (m + 2) (by omega) q (u₁, u₂) ∈ T := ⟨(u₁, u₂), rfl⟩
  have hrem : ∃ (αA' : PathE k (m + 1) q) (hQA' : Q αA'.val = 0)
      (hB_e : mulGen (.vert (m + 1)) (mulGen (.edge m) αB) ∈ PathE k (m + 2) (q + 1))
      (hQB : Q (mulGen (.vert (m + 1)) (mulGen (.edge m) αB)) = 0),
      mkHSub k ⟨mulGen (.vert (m + 1)) (mulGen (.edge m) αB), hB_e⟩ hQB ∈ B ∧
      mkHSub k α hQ0 - opCPair k (m + 2) (by omega) q (u₁, u₂) =
        opA k (m + 2) (by omega) q (mkHSub k αA' hQA') +
          mkHSub k ⟨mulGen (.vert (m + 1)) (mulGen (.edge m) αB), hB_e⟩ hQB := by
    cases q with
    | zero =>
      rw [mkHSub_eq_zero_iff] at hd1 hd2
      have hB0 : αB = 0 := by
        ext S; by_contra hne'
        rw [derivGen_apply_eq] at hne'; split_ifs at hne' with heS; · exact (hne' (by simp)).elim
        rw [derivGen_apply_eq] at hne'; split_ifs at hne' with hvS
        · exact (hne' (by simp)).elim
        have hnz : α.val (insert (.vert (m + 1)) (insert (.edge m) S)) ≠ 0 := by
          intro hz; apply hne'; rw [hz, mul_zero, mul_zero]; simp
        have hc := (α.property _ hnz).2.2
        rw [Finset.card_insert_of_notMem hvS, Finset.card_insert_of_notMem heS] at hc; omega
      exact sup_dixmier_rem_zero k hsplit hrelA hαA_mem hB0 hαC_eq hQω₁ hη₁ hQω₂ hη₂
        hη₁' hη₂' (sub_eq_zero.mp hd1) (sub_eq_zero.mp hd2) hC₁_eq hC₂_eq
    | succ r =>
      rw [mkHSub_eq_zero_iff] at hd1 hd2
      obtain ⟨ξ₁, hξ₁⟩ := hd1
      obtain ⟨ξ₂, hξ₂⟩ := hd2
      exact sup_dixmier_rem_succ k hsplit hlev.2.2.2 hQαB hrelA hαA_mem hαC_eq
        hQω₁ hη₁ hQω₂ hη₂ hξ₁ hξ₂ hC₁_eq hC₂_eq
  obtain ⟨αA', hQA', hB_e, hQB, hBmem, heq_x⟩ := hrem
  have hPmem : opA k (m + 2) (by omega) q (mkHSub k αA' hQA') ∈ P := ⟨_, rfl⟩
  have hx : mkHSub k α hQ0 = (opA k (m + 2) (by omega) q (mkHSub k αA' hQA') +
      mkHSub k ⟨mulGen v (mulGen e αB), hB_e⟩ hQB) + opCPair k (m + 2) (by omega) q (u₁, u₂) := by
    rw [← heq_x]; abel
  change mkHSub k α hQ0 ∈ _
  rw [hx]
  exact Submodule.add_mem_sup (Submodule.add_mem_sup hPmem hBmem) hT_mem

private lemma disjoint_PSpace_BSpace (m q : ℕ) :
    Disjoint (PSpace k (m + 2) (q + 1)) (BSpace k (m + 2) (q + 1)) := by
  rw [Submodule.disjoint_def]; intro x hxP hxB
  obtain ⟨uA, rfl⟩ := hxP
  obtain ⟨⟨αA, hαA⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ uA
  cases q with
  | zero => exact hxB
  | succ r =>
    obtain ⟨⟨u₁, u₂⟩, hu⟩ := hxB
    obtain ⟨⟨αB1, hB1⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ u₁
    obtain ⟨⟨αB2, hB2⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ u₂
    have hQαA : Q αA.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hαA)
    have hQB1 : Q αB1.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hB1)
    have hQB2 : Q αB2.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hB2)
    change opB1 k (m + 2) (by omega) r (mkHSub k αB1 hQB1) +
      opB2 k (m + 2) (by omega) r (mkHSub k αB2 hQB2) =
      opA k (m + 2) (by omega) (r + 1) (mkHSub k αA hQαA) at hu
    rw [opB1_mkHSub, opB2_mkHSub, opA_mkHSub, ← mkHSub_add] at hu
    have hB1_e : mulGen (.vert (m + 1)) (mulGen (.edge m) αB1.val) ∈ PathE k (m + 2) (r + 2) :=
      mulB1_mem_PathE k (n := m + 2) (by omega) αB1.property
    have hB2_e : mulGen (.vert (m + 1)) (mulGen (.edge m) αB2.val) ∈ PathE k (m + 2) (r + 2) :=
      mulB2_mem_PathE k (n := m + 2) (by omega) αB2.property
    have hA_e : mulGen (.vert (m + 1)) αA.val ∈ PathE k (m + 2) (r + 2) :=
      mulVert_mem_PathE k (n := m + 2) (by omega) αA.property
    have hB_sum_e : mulGen (.vert (m + 1)) (mulGen (.edge m) (αB1.val + αB2.val)) ∈
        PathE k (m + 2) (r + 2) := by
      rw [map_add, map_add]; exact Submodule.add_mem _ hB1_e hB2_e
    have hQB_sum : Q (mulGen (.vert (m + 1)) (mulGen (.edge m) (αB1.val + αB2.val))) = 0 := by
      rw [Q_mulGen_B m, map_add, hQB1, hQB2, add_zero, map_zero, map_zero]
    have hQA_v : Q (mulGen (.vert (m + 1)) αA.val) = 0 := by
      rw [Q_mulGen_vert, hQαA, map_zero, neg_zero]
    have hsub : mkHSub k ⟨mulGen (.vert (m + 1)) (mulGen (.edge m) (αB1.val + αB2.val)) -
        mulGen (.vert (m + 1)) αA.val, Submodule.sub_mem _ hB_sum_e hA_e⟩
        (by rw [map_sub, hQB_sum, hQA_v, sub_zero]) = 0 := by
      rw [← sub_eq_zero.mpr hu, ← mkHSub_sub]
      apply mkHSub_congr k
      simp only [Submodule.coe_sub, Submodule.coe_add, map_add,
        show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
    rw [mkHSub_eq_zero_iff] at hsub
    obtain ⟨ψ, hψ⟩ := hsub
    let v := PathGen.vert (m + 1); let e := PathGen.edge m
    have hlev := noGen_derivGen_inPath_pred (show 2 ≤ m + 2 by omega)
      (fun S hS ↦ (ψ.property S hS).1)
    have hQ := Q_top_four_eq (m + 2) (by omega) (noGen v (noGen e ψ.val))
      (derivGen v (noGen e ψ.val)) (noGen v (derivGen e ψ.val)) (derivGen e (derivGen v ψ.val))
    have hsp := split_top_gen (m + 2) (by omega) ψ.val
    dsimp only at hQ hsp
    rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega] at hQ hsp
    rw [← hsp, hψ] at hQ
    have hv_no : ∀ {γ : ExtAlg k}, (∀ S, γ S ≠ 0 → monoInPath (m + 1) S) → noGen v γ = γ :=
      fun h ↦ noGen_eq_self_of_not_inPath (by simp [v, PathGen.inPath]) h
    have he_no : ∀ {γ : ExtAlg k}, (∀ S, γ S ≠ 0 → monoInPath (m + 1) S) → noGen e γ = γ :=
      fun h ↦ noGen_eq_self_of_not_inPath (by simp [e, PathGen.inPath]) h
    have hB_in : ∀ S, (αB1.val + αB2.val) S ≠ 0 → monoInPath (m + 1) S := fun S hS ↦ by
      by_cases h0 : αB1.val S = 0
      · exact monoInPath_mono (by omega) (αB2.property S (by simpa [h0] using hS)).1
      · exact (αB1.property S h0).1
    have hA_in : ∀ S, (-Q (derivGen v (noGen e ψ.val)) -
        mulGen (.vert m) (noGen v (derivGen e ψ.val)) + αA.val) S ≠ 0 →
        monoInPath (m + 1) S := fun S hS ↦ by
      by_cases h0 : αA.val S = 0
      · simp only [add_apply, h0, add_zero] at hS
        by_cases h0' : (-Q (derivGen v (noGen e ψ.val))) S = 0
        · exact mulGen_preserves_inPath
            (show (PathGen.vert m).inPath (m + 1) by dsimp [PathGen.inPath]; omega)
            hlev.2.2.1 S (by simpa [h0'] using hS)
        · exact Q_preserves_inPath hlev.2.1 S (by simpa using h0')
      · exact (αA.property S h0).1
    have hB'_in : ∀ S, (Q (derivGen e (derivGen v ψ.val)) - (αB1.val + αB2.val)) S ≠ 0 →
        monoInPath (m + 1) S := fun S hS ↦ by
      by_cases h0 : Q (derivGen e (derivGen v ψ.val)) S = 0
      · exact hB_in S (fun hz ↦ hS (by rw [sub_apply, h0, hz, sub_zero]))
      · exact Q_preserves_inPath hlev.2.2.2 S h0
    have hz : Q (noGen v (noGen e ψ.val)) +
        mulGen v (-Q (derivGen v (noGen e ψ.val)) -
          mulGen (.vert m) (noGen v (derivGen e ψ.val)) + αA.val) +
        mulGen e (-Q (noGen v (derivGen e ψ.val))) +
        mulGen v (mulGen e (Q (derivGen e (derivGen v ψ.val)) - (αB1.val + αB2.val))) = 0 := by
      dsimp only at hQ
      rw [map_add, map_sub, ← sub_eq_zero.mpr hQ.symm]
      dsimp only [v, e]; simp only [map_sub]; abel
    have h4 := (top_four_eq_zero_iff (by simp [v, e])
      (hv_no (Q_preserves_inPath hlev.1)) (he_no (Q_preserves_inPath hlev.1))
      (hv_no hA_in) (he_no hA_in)
      (hv_no fun S hS ↦ Q_preserves_inPath hlev.2.2.1 S (by simpa using hS))
      (he_no fun S hS ↦ Q_preserves_inPath hlev.2.2.1 S (by simpa using hS))
      (hv_no hB'_in) (he_no hB'_in)).mp hz
    have hC0 : Q (noGen v (derivGen e ψ.val)) = 0 := neg_eq_zero.mp h4.2.2.1
    have hAeq : Q (derivGen v (noGen e ψ.val)) +
        mulGen (.vert m) (noGen v (derivGen e ψ.val)) = αA.val := by
      have := h4.2.1
      rw [show -Q _ - mulGen _ _ + αA.val = αA.val - (Q _ + mulGen _ _) by abel] at this
      exact (sub_eq_zero.mp this).symm
    change opA k (m + 2) (by omega) (r + 1) (mkHSub k αA hQαA) = 0
    rw [opA_mkHSub, mkHSub_eq_zero_iff]
    refine ⟨⟨mulGen v (-derivGen v (noGen e ψ.val)) +
        mulGen e (-noGen v (derivGen e ψ.val)), Submodule.add_mem _ ?_ ?_⟩, ?_⟩
    · have hlev21 : ∀ S, derivGen v (noGen e ψ.val) S ≠ 0 → monoInPath (m + 1) S := by
        simpa only [v, e, show m + 2 - 1 = m + 1 by omega,
          show m + 2 - 2 = m by omega] using hlev.2.1
      have hmem : derivGen v (noGen e ψ.val) ∈ PathE k (m + 1) r := fun S hS ↦ by
        have hS₀ := hS
        refine ⟨hlev21 S hS₀, ?_, ?_⟩
        · rw [derivGen_apply_eq] at hS; split_ifs at hS with hvS; · exact (hS (by simp)).elim
          rw [noGen_apply_eq] at hS; split_ifs at hS with heS; · exact (hS (by simp)).elim
          have hsupp := (ψ.property _ (fun hz ↦ hS (by rw [hz, mul_zero]))).2.1
          ext x; refine ⟨fun hx ↦ Finset.mem_range.mpr
            (Finset.mem_range.mp (monoSupp_subset_range (hlev21 S hS₀) hx)), fun hx ↦ ?_⟩
          have hx' : x ∈ monoSupp (insert v S) := by
            rw [hsupp]; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega)
          obtain ⟨g, hg, hgx⟩ := Finset.mem_biUnion.mp hx'
          rcases Finset.mem_insert.mp hg with rfl | hgS
          · simp [v, PathGen.verts] at hgx; have := Finset.mem_range.mp hx; omega
          · exact Finset.mem_biUnion.mpr ⟨g, hgS, hgx⟩
        · rw [derivGen_apply_eq] at hS; split_ifs at hS with hvS; · exact (hS (by simp)).elim
          rw [noGen_apply_eq] at hS; split_ifs at hS with heS; · exact (hS (by simp)).elim
          have hc := (ψ.property _ (fun hz ↦ hS (by rw [hz, mul_zero]))).2.2
          rw [Finset.card_insert_of_notMem hvS] at hc; omega
      rw [map_neg]
      exact Submodule.neg_mem _ (mulVert_mem_PathE k (n := m + 2) (by omega) hmem)
    · have hsp' := split_ess_pred (show 2 ≤ m + 2 by omega) (q := r) hlev.2.2.1
        (fun S hS ↦ by
          rw [noGen_apply_eq] at hS; split_ifs at hS with hvS; · exact (hS (by simp)).elim
          rw [derivGen_apply_eq] at hS; split_ifs at hS with heS; · exact (hS (by simp)).elim
          have hsupp := (ψ.property _ (fun hz ↦ hS (by rw [hz, mul_zero]))).2.1
          intro x hx
          have hx' : x ∈ monoSupp (insert (PathGen.edge (m + 2 - 2)) S) := by
            rw [hsupp]; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega)
          obtain ⟨g, hg, hgx⟩ := Finset.mem_biUnion.mp hx'
          rcases Finset.mem_insert.mp hg with rfl | hgS
          · simp [PathGen.verts] at hgx; have := Finset.mem_range.mp hx; omega
          · exact Finset.mem_biUnion.mpr ⟨g, hgS, hgx⟩)
        (fun S hS ↦ by
          rw [noGen_apply_eq] at hS; split_ifs at hS with hvS; · exact (hS (by simp)).elim
          rw [derivGen_apply_eq] at hS; split_ifs at hS with heS; · exact (hS (by simp)).elim
          have hc := (ψ.property _ (fun hz ↦ hS (by rw [hz, mul_zero]))).2.2
          rw [Finset.card_insert_of_notMem heS] at hc; omega)
      have hsp_eq : noGen v (derivGen e ψ.val) =
          projSupp (Finset.range (m + 1)) (noGen v (derivGen e ψ.val)) +
          projSupp (Finset.range m) (noGen v (derivGen e ψ.val)) := by
        simpa only [v, e, show m + 2 - 1 = m + 1 by omega,
          show m + 2 - 2 = m by omega] using hsp'.2.2
      have hsp_1 : projSupp (Finset.range (m + 1)) (noGen v (derivGen e ψ.val)) ∈
          PathE k (m + 1) r := by
        simpa only [v, e, show m + 2 - 1 = m + 1 by omega,
          show m + 2 - 2 = m by omega] using hsp'.1
      have hsp_2 : projSupp (Finset.range m) (noGen v (derivGen e ψ.val)) ∈
          PathE k m r := by
        simpa only [v, e, show m + 2 - 1 = m + 1 by omega,
          show m + 2 - 2 = m by omega] using hsp'.2.1
      rw [hsp_eq, neg_add, map_add]
      have he1 := mulEdge1_mem_PathE k (n := m + 2) (by omega) hsp_1
      have he2 := mulEdge2_mem_PathE k (n := m + 2) (by omega) hsp_2
      have he1' : mulGen (.edge m) (projSupp (Finset.range (m + 1)) (noGen v (derivGen e ψ.val))) ∈
          PathE k (m + 2) (r + 1) := by
        simpa only [show m + 2 - 2 = m by omega] using he1
      have he2' : mulGen (.edge m) (projSupp (Finset.range m) (noGen v (derivGen e ψ.val))) ∈
          PathE k (m + 2) (r + 1) := by
        simpa only [show m + 2 - 2 = m by omega] using he2
      have hneg1 : mulGen e (-projSupp (Finset.range (m + 1)) (noGen v (derivGen e ψ.val))) ∈
          PathE k (m + 2) (r + 1) := by
        rw [map_neg]; exact Submodule.neg_mem _ he1'
      have hneg2 : mulGen e (-projSupp (Finset.range m) (noGen v (derivGen e ψ.val))) ∈
          PathE k (m + 2) (r + 1) := by
        rw [map_neg]; exact Submodule.neg_mem _ he2'
      exact Submodule.add_mem _ hneg1 hneg2
    · change Q (mulGen v (-derivGen v (noGen e ψ.val)) +
        mulGen e (-noGen v (derivGen e ψ.val))) = mulGen (.vert (m + 2 - 1)) αA.val
      dsimp only [v, e]
      have hQe := Q_mulGen_edge_eq m (-noGen v (derivGen (.edge m) ψ.val))
      have hQneg : Q (-noGen (.vert (m + 1)) (derivGen (.edge m) ψ.val)) = 0 := by
        rw [map_neg, hC0, neg_zero]
      rw [map_add, Q_mulGen_vert, map_neg, map_neg, neg_neg, hQe, hQneg,
        map_zero, sub_zero, map_neg, map_neg, neg_neg]
      rw [← map_add, hAeq]; rfl

private lemma disjoint_sup_PSpace_BSpace_TSpace (m q : ℕ) :
    Disjoint (PSpace k (m + 2) (q + 1) ⊔ BSpace k (m + 2) (q + 1))
      (TSpace k (m + 2) (q + 1)) := by
  rw [Submodule.disjoint_def]; intro x hxPB hxT
  obtain ⟨p', hp', b', hb', rfl⟩ := Submodule.mem_sup.mp hxPB
  obtain ⟨uA, rfl⟩ := hp'
  obtain ⟨⟨αA, hαA⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ uA
  obtain ⟨⟨u₁, u₂⟩, hu⟩ := hxT
  obtain ⟨ω₁, η₁, hQ₁, hη₁, hu₁, hC₁⟩ := opC1_spec k (show 2 ≤ m + 2 by omega) u₁
  obtain ⟨ω₂, η₂, hQ₂, hη₂, hu₂, hC₂⟩ := opC2_spec k (show 2 ≤ m + 2 by omega) u₂
  have hB_eq : ∃ (αB : ExtAlg k), (∀ S, αB S ≠ 0 → monoInPath (m + 1) S) ∧
      ∃ (hB_e : mulGen (.vert (m + 1)) (mulGen (.edge m) αB) ∈ PathE k (m + 2) (q + 1))
        (hQB : Q (mulGen (.vert (m + 1)) (mulGen (.edge m) αB)) = 0),
        b' = mkHSub k ⟨mulGen (.vert (m + 1)) (mulGen (.edge m) αB), hB_e⟩ hQB := by
    cases q with
    | zero =>
      refine ⟨0, fun _ h ↦ (h rfl).elim, by simp, by simp, ?_⟩
      rw [show b' = 0 from hb']
      refine (mkHSub_zero k (n := m + 2) (p := 1)).symm.trans ?_
      apply mkHSub_congr k
      change (0 : ExtAlg k) = mulGen (.vert (m + 1)) (mulGen (.edge m) 0)
      simp
    | succ r =>
      obtain ⟨⟨v₁, v₂⟩, rfl⟩ := hb'
      obtain ⟨⟨β₁, hβ₁⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v₁
      obtain ⟨⟨β₂, hβ₂⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v₂
      have hQβ₁ : Q β₁.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hβ₁)
      have hQβ₂ : Q β₂.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hβ₂)
      have hB1_e := mulB1_mem_PathE k (n := m + 2) (by omega) β₁.property
      have hB2_e := mulB2_mem_PathE k (n := m + 2) (by omega) β₂.property
      have hB_sum_e : mulGen (.vert (m + 1)) (mulGen (.edge m) (β₁.val + β₂.val)) ∈
          PathE k (m + 2) (r + 2) := by
        rw [map_add, map_add]; exact Submodule.add_mem _ hB1_e hB2_e
      refine ⟨β₁.val + β₂.val, fun S hS ↦ by
        by_cases h0 : β₁.val S = 0
        · exact monoInPath_mono (by omega) (β₂.property S (by simpa [h0] using hS)).1
        · exact (β₁.property S h0).1,
        hB_sum_e,
        by rw [Q_mulGen_B m, map_add, hQβ₁, hQβ₂, add_zero, map_zero, map_zero], ?_⟩
      change opB1 k (m + 2) (by omega) r (mkHSub k β₁ hQβ₁) +
        opB2 k (m + 2) (by omega) r (mkHSub k β₂ hQβ₂) = _
      rw [opB1_mkHSub, opB2_mkHSub, ← mkHSub_add]
      apply mkHSub_congr k
      change mulGen (.vert (m + 2 - 1)) (mulGen (.edge (m + 2 - 2)) β₁.val) +
          mulGen (.vert (m + 2 - 1)) (mulGen (.edge (m + 2 - 2)) β₂.val) =
        mulGen (.vert (m + 1)) (mulGen (.edge m) (β₁.val + β₂.val))
      simp only [map_add, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
  obtain ⟨αB, hαB_in, hB_e, hQB, rfl⟩ := hB_eq
  have hQαA : Q αA.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hαA)
  have hsub : opA k (m + 2) (by omega) q (mkHSub k αA hQαA) +
      mkHSub k ⟨mulGen (.vert (m + 1)) (mulGen (.edge m) αB), hB_e⟩ hQB -
      opCPair k (m + 2) (by omega) q (u₁, u₂) = 0 := sub_eq_zero.mpr hu.symm
  change _ - (opC1 k (m + 2) (by omega) q u₁ + opC2 k (m + 2) (by omega) q u₂) = 0 at hsub
  rw [hC₁, hC₂, opA_mkHSub, ← mkHSub_add, ← mkHSub_add, ← mkHSub_sub] at hsub
  have hη_sub_e : mulGen (.vert (m + 1)) (αA.val - (η₁.val + η₂.val)) ∈
      PathE k (m + 2) (q + 1) :=
    mulVert_mem_PathE k (n := m + 2) (by omega)
      (Submodule.sub_mem _ αA.property (Submodule.add_mem _ η₁.property η₂.property))
  have hω1_e := mulEdge1_mem_PathE k (n := m + 2) (by omega) ω₁.property
  have hω2_e := mulEdge2_mem_PathE k (n := m + 2) (by omega) ω₂.property
  have hω_neg_e : mulGen (.edge m) (-(ω₁.val + ω₂.val)) ∈ PathE k (m + 2) (q + 1) := by
    rw [neg_add, map_add, map_neg, map_neg]
    exact Submodule.add_mem _
      (Submodule.neg_mem _ (by simpa only [map_neg, show m + 2 - 2 = m by omega] using hω1_e))
      (Submodule.neg_mem _ (by simpa only [map_neg, show m + 2 - 2 = m by omega] using hω2_e))
  have hQsub' : Q (mulGen (.vert (m + 1)) (αA.val - (η₁.val + η₂.val)) +
      mulGen (.edge m) (-(ω₁.val + ω₂.val)) +
      mulGen (.vert (m + 1)) (mulGen (.edge m) αB)) = 0 := by
    have hc1 := massey_cocycle k (n := m + 2) (by omega) hQ₁ hη₁
    have hc2 := massey_cocycle k (n := m + 2) (by omega) hQ₂ hη₂
    have hQαA_v : Q (mulGen (.vert (m + 1)) αA.val) = 0 := by
      rw [Q_mulGen_vert, hQαA, map_zero, neg_zero]
    have heq : Q (mulGen (.vert (m + 1)) (αA.val - (η₁.val + η₂.val)) +
        mulGen (.edge m) (-(ω₁.val + ω₂.val)) +
        mulGen (.vert (m + 1)) (mulGen (.edge m) αB)) =
        (Q (mulGen (.vert (m + 1)) αA.val) + Q (mulGen (.vert (m + 1)) (mulGen (.edge m) αB))) -
        (Q (mulGen (.vert (m + 2 - 1)) η₁.val + mulGen (.edge (m + 2 - 2)) ω₁.val) +
         Q (mulGen (.vert (m + 2 - 1)) η₂.val + mulGen (.edge (m + 2 - 2)) ω₂.val)) := by
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
        map_add, map_sub, map_neg]; abel
    rw [heq, hQαA_v, hQB, hc1, hc2]; abel
  have hsub' : mkHSub k ⟨mulGen (.vert (m + 1)) (αA.val - (η₁.val + η₂.val)) +
      mulGen (.edge m) (-(ω₁.val + ω₂.val)) +
      mulGen (.vert (m + 1)) (mulGen (.edge m) αB),
      Submodule.add_mem _ (Submodule.add_mem _ hη_sub_e hω_neg_e) hB_e⟩ hQsub' = 0 := by
    rw [← hsub]
    apply mkHSub_congr k
    change mulGen (.vert (m + 1)) (αA.val - (η₁.val + η₂.val)) +
        mulGen (.edge m) (-(ω₁.val + ω₂.val)) +
        mulGen (.vert (m + 1)) (mulGen (.edge m) αB) =
      (mulGen (.vert (m + 2 - 1)) αA.val + mulGen (.vert (m + 1)) (mulGen (.edge m) αB)) -
        ((mulGen (.vert (m + 2 - 1)) η₁.val + mulGen (.edge (m + 2 - 2)) ω₁.val) +
         (mulGen (.vert (m + 2 - 1)) η₂.val + mulGen (.edge (m + 2 - 2)) ω₂.val))
    simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
      map_add, map_sub, map_neg]; abel
  rw [mkHSub_eq_zero_iff] at hsub'
  obtain ⟨ψ, hψ⟩ := hsub'
  have h0 := edge_proj_of_dixmier_eq_zero k (show 2 ≤ m + 2 by omega) (αA := αA)
    (η := -(η₁ + η₂)) (ω₁ := -ω₁) (ω₂ := -ω₂) (αB := αB) hαB_in
    (by rw [Submodule.coe_neg, map_neg, hQ₁, neg_zero])
    (by rw [Submodule.coe_neg, map_neg, hQ₂, neg_zero])
    (u₁ := -u₁) (u₂ := -u₂)
    (by rw [Submodule.coe_neg, hu₁]; rfl)
    (by rw [Submodule.coe_neg, hu₂]; rfl)
    (ψ := ψ) (by
      rw [hψ]; dsimp only
      simp only [Submodule.coe_neg, Submodule.coe_add,
        show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
        map_add, map_sub, map_neg]; abel)
  have hu0 : (u₁, u₂) = 0 := Prod.ext (neg_eq_zero.mp h0.1) (neg_eq_zero.mp h0.2)
  rw [← hu, hu0, map_zero]

/-- Lemma 3.2 (essential Dixmier decomposition): for `n ≥ 2` and `p ≥ 1`,
`dim HEss k n p = dim PSpace k n p + dim BSpace k n p + dim TSpace k n p`. -/
theorem ess_dixmier_finrank (n p : ℕ) (hn : 2 ≤ n) (hp : 1 ≤ p) :
    Module.finrank k (HEss k n p) =
      Module.finrank k (PSpace k n p) +
        Module.finrank k (BSpace k n p) +
        Module.finrank k (TSpace k n p) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq
    (PSpace k (m + 2) (q + 1) ⊔ BSpace k (m + 2) (q + 1)) (TSpace k (m + 2) (q + 1))
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq
    (PSpace k (m + 2) (q + 1)) (BSpace k (m + 2) (q + 1))
  rw [sup_PSpace_BSpace_TSpace_eq_top k m q, finrank_top,
    (disjoint_sup_PSpace_BSpace_TSpace k m q).eq_bot, finrank_bot, add_zero] at h1
  rw [(disjoint_PSpace_BSpace k m q).eq_bot, finrank_bot, add_zero] at h2
  rw [h1, h2]

end DaniMainkar.PathGraphs
