/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.PathGraphs.EssDixmier

/-!
# Operator relations for essential path-graph cohomology

Proves Lemmas 3.4(III)–(IV), 3.5, 3.6, and 3.7 from rXiv:2611.17014v2:
* opA_comp_opA: A_n ∘ A_{n-1} = 0 (Lemma 3.4(III)).
* mulTopVert_comp_opCPair and disjoint_TSpace_KEss (Lemma 3.4(IV) & Eq. (20)), plus
  KEss_eq_sup: 𝒦_n^p = P_n^p ⊕ B_n^p.
* opA_comp_opCPair_injective, disjoint_RSpace_map_TSpace, and KEssTilde_eq_sup (Lemma 3.5).
* opA_opB1_opA_eq_zero, opA_opB1_opB1_eq_zero, opA_opB1_opB2_eq_zero, and
  opA_opB2_opA_eq_zero (Lemma 3.6(I)–(III)).
* opA_opB1_eq_opD_mulTopVert and opA_opB2_eq_opD_opA (Lemma 3.7).
-/

@[expose] public section

namespace DaniMainkar.PathGraphs

variable (k : Type) [Field k]

/-! ### Lemma 3.4(III) and (IV) -/

/-- Lemma 3.4(III): `A_n ∘ A_{n-1} = 0` for `n ≥ 2`. -/
theorem opA_comp_opA (n : ℕ) (hn : 2 ≤ n) (p : ℕ) :
    (opA k n (by omega) (p + 1)).comp (opA k (n - 1) (by omega) p) = 0 := by
  refine LinearMap.ext fun u ↦ ?_
  obtain ⟨⟨ω, hω⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  have hQω : Q ω.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hω)
  rw [LinearMap.comp_apply, LinearMap.zero_apply]
  change opA k n (by omega) (p + 1)
    (opA k (n - 1) (by omega) p (mkHSub k ω hQω)) = 0
  rw [opA_mkHSub, opA_mkHSub, mkHSub_eq_zero_iff]
  refine ⟨⟨-mulGen (.edge (n - 2)) ω.val,
    Submodule.neg_mem _ (mulEdge2_mem_PathE k hn ω.property)⟩, ?_⟩
  dsimp only
  rw [map_neg, Q_mulGen_edge_eq (n - 2) ω.val, hQω, map_zero, sub_zero, neg_neg,
    show n - 2 + 1 = n - 1 by omega]
  change mulGen (.vert (n - 1)) (mulGen (.vert (n - 2)) ω.val) =
    mulGen (.vert (n - 1)) (mulGen (.vert (n - 1 - 1)) ω.val)
  have heq : n - 2 = n - 1 - 1 := by omega
  cases heq; rfl

/-- Eq. (20) for `opC1`: `x_n^* · C_n(u₁) = B_n(u₁)`. -/
lemma mulTopVert_comp_opC1 (n : ℕ) (hn : 2 ≤ n) (p : ℕ)
    (u₁ : KEss k (n - 1) (by omega) p) :
    mulTopVert k n (by omega) (p + 1) (opC1 k n hn p u₁) = opB1 k n hn p u₁.val := by
  obtain ⟨ω, η, hQω, hη, hu₁, hC₁⟩ := opC1_spec k hn u₁
  rw [hC₁, mulTopVert_mkHSub, hu₁, opB1_mkHSub]
  exact mkHSub_congr k (by dsimp only; rw [map_add, mulGen_mulGen_self, zero_add])

/-- Eq. (20) for `opC2`: `x_n^* · C_n(u₂) = B_n(u₂)`. -/
lemma mulTopVert_comp_opC2 (n : ℕ) (hn : 2 ≤ n) (p : ℕ)
    (u₂ : KEssTilde k (n - 2) p) :
    mulTopVert k n (by omega) (p + 1) (opC2 k n hn p u₂) = opB2 k n hn p u₂.val := by
  obtain ⟨ω, η, hQω, hη, hu₂, hC₂⟩ := opC2_spec k hn u₂
  rw [hC₂, mulTopVert_mkHSub, hu₂, opB2_mkHSub]
  exact mkHSub_congr k (by dsimp only; rw [map_add, mulGen_mulGen_self, zero_add])

/-- Eq. (20): `x_n^* · C_n(u₁, u₂) = B_n(u₁, u₂)`. -/
lemma mulTopVert_comp_opCPair (n : ℕ) (hn : 2 ≤ n) (p : ℕ)
    (u : KEss k (n - 1) (by omega) p × KEssTilde k (n - 2) p) :
    mulTopVert k n (by omega) (p + 1) (opCPair k n hn p u) =
      opBPair k n hn p (u.1.val, u.2.val) := by
  change mulTopVert k n (by omega) (p + 1) (opC1 k n hn p u.1 + opC2 k n hn p u.2) =
    opB1 k n hn p u.1.val + opB2 k n hn p u.2.val
  rw [map_add, mulTopVert_comp_opC1, mulTopVert_comp_opC2]

/-- Lemma 3.4(IV): `TSpace k n (p + 1)` is disjoint from `KEss k n (p + 1)` for `n ≥ 2`. -/
theorem disjoint_TSpace_KEss (n : ℕ) (hn : 2 ≤ n) (p : ℕ) :
    Disjoint (TSpace k n (p + 1)) (KEss k n (by omega) (p + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Submodule.disjoint_def]
  intro x hxT hxK
  obtain ⟨⟨u₁, u₂⟩, rfl⟩ := hxT
  rw [KEss, LinearMap.mem_ker, mulTopVert_comp_opCPair] at hxK
  have h0 : (u₁.val, u₂.val) = 0 :=
    opBPair_injective k (m + 2) (by omega) p (hxK.trans (map_zero _).symm)
  have hu₁ : u₁ = 0 := Subtype.ext (congrArg Prod.fst h0)
  have hu₂ : u₂ = 0 := Subtype.ext (congrArg Prod.snd h0)
  rw [hu₁, hu₂]; exact map_zero _

/-- `PSpace k n p ⊆ KEss k n p` (since `v_{n-1} ∧ v_{n-1} = 0`). -/
lemma PSpace_le_KEss (n p : ℕ) (hn : 1 ≤ n) : PSpace k n p ≤ KEss k n hn p := by
  match n, p with
  | 0, _ => omega
  | _ + 1, 0 => simp [PSpace]
  | m + 1, q + 1 =>
    rintro _ ⟨u, rfl⟩
    obtain ⟨⟨α, hα⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    have hQα : Q α.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hα)
    rw [KEss, LinearMap.mem_ker]
    change mulTopVert k (m + 1) hn (q + 1)
      (opA k (m + 1) hn q (mkHSub k α hQα)) = 0
    rw [opA_mkHSub, mulTopVert_mkHSub,
      mkHSub_congr k (β := 0) (by dsimp only; exact mulGen_mulGen_self _ _)]
    exact mkHSub_zero k

/-- `BSpace k n p ⊆ KEss k n p` (since `v_{n-1} ∧ v_{n-1} = 0`). -/
lemma BSpace_le_KEss (n p : ℕ) (hn : 1 ≤ n) : BSpace k n p ≤ KEss k n hn p := by
  match n, p with
  | 0, _ => omega
  | 1, _ => simp [BSpace]
  | _ + 2, 0 => simp [BSpace]
  | _ + 2, 1 => simp [BSpace]
  | m + 2, q + 2 =>
    rintro _ ⟨⟨u₁, u₂⟩, rfl⟩
    obtain ⟨⟨α₁, hα₁⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ u₁
    obtain ⟨⟨α₂, hα₂⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ u₂
    have hQ₁ : Q α₁.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hα₁)
    have hQ₂ : Q α₂.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hα₂)
    rw [KEss, LinearMap.mem_ker]
    change mulTopVert k (m + 2) hn (q + 2)
      (opB1 k (m + 2) (by omega) q (mkHSub k α₁ hQ₁) +
       opB2 k (m + 2) (by omega) q (mkHSub k α₂ hQ₂)) = 0
    rw [map_add, opB1_mkHSub, opB2_mkHSub, mulTopVert_mkHSub, mulTopVert_mkHSub]
    exact (congrArg₂ (· + ·)
      ((mkHSub_congr k (β := 0) (by dsimp only; exact mulGen_mulGen_self _ _)).trans
        (mkHSub_zero k))
      ((mkHSub_congr k (β := 0) (by dsimp only; exact mulGen_mulGen_self _ _)).trans
        (mkHSub_zero k))).trans (add_zero 0)

/-- Decomposition `𝒦_n^p = P_n^p ⊔ B_n^p` for `n ≥ 2, p ≥ 1` (Eq. (23)). -/
lemma KEss_eq_sup (n p : ℕ) (hn : 2 ≤ n) (hp : 1 ≤ p) :
    KEss k n (by omega) p = PSpace k n p ⊔ BSpace k n p := by
  refine le_antisymm ?_ (sup_le (PSpace_le_KEss k n p (by omega)) (BSpace_le_KEss k n p (by omega)))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  intro x hx
  have htop : x ∈ PSpace k (m + 2) (q + 1) ⊔ BSpace k (m + 2) (q + 1) ⊔
      TSpace k (m + 2) (q + 1) :=
    (sup_PSpace_BSpace_TSpace_eq_top k m q) ▸ trivial
  obtain ⟨pb, hpb, t, ht, rfl⟩ := Submodule.mem_sup.mp htop
  have hpbK : pb ∈ KEss k (m + 2) (by omega) (q + 1) :=
    sup_le (PSpace_le_KEss k (m + 2) (q + 1) (by omega))
      (BSpace_le_KEss k (m + 2) (q + 1) (by omega)) hpb
  have htK : t ∈ KEss k (m + 2) (by omega) (q + 1) := by
    have := Submodule.sub_mem _ hx hpbK; simpa using this
  have ht0 : t = 0 := Submodule.disjoint_def.mp
    (disjoint_TSpace_KEss k (m + 2) (by omega) q) t ht htK
  simpa [ht0] using hpb

/-! ### Lemma 3.5 -/

/-- Helper for Lemma 3.5: if `v_{n-1} ∧ (v_{n-2} ∧ ξ + e_{n-3} ∧ (ω₁ + ω₂)) = Q ψ` in
`PathE k n (p + 2)` (`n ≥ 3`), then `[ω₁] = 0` and `[ω₂] = 0`. -/
private lemma edge_proj_of_opA_opC_eq_zero {n p : ℕ} (hn : 3 ≤ n)
    {ξ : ExtAlg k} (hξ : ∀ S, ξ S ≠ 0 → monoInPath (n - 1) S)
    {u₁ : KEss k (n - 2) (by omega) p} {u₂ : KEssTilde k (n - 3) p}
    {ω₁ : PathE k (n - 2) p} {ω₂ : PathE k (n - 3) p}
    (hQ₁ : Q ω₁.val = 0) (hQ₂ : Q ω₂.val = 0)
    (h₁ : u₁.val = mkHSub k ω₁ hQ₁) (h₂ : u₂.val = mkHSub k ω₂ hQ₂)
    {ψ : PathE k n (p + 1)}
    (heq : mulGen (.vert (n - 1))
        (mulGen (.vert (n - 2)) ξ + mulGen (.edge (n - 3)) (ω₁.val + ω₂.val)) = Q ψ.val) :
    u₁ = 0 ∧ u₂ = 0 := by
  let v := PathGen.vert (n - 1); let e := PathGen.edge (n - 2)
  let v' := PathGen.vert (n - 2); let e' := PathGen.edge (n - 3)
  have hne : v ≠ e := by simp [v, e]
  have hne' : v' ≠ e' := by simp [v', e']
  have hlev := noGen_derivGen_inPath_pred (show 2 ≤ n by omega) (fun S hS ↦ (ψ.property S hS).1)
  let ψA := derivGen v (noGen e ψ.val)
  let ψC := noGen v (derivGen e ψ.val)
  have hQ := Q_top_four_eq n (by omega) (noGen v (noGen e ψ.val)) ψA ψC
    (derivGen e (derivGen v ψ.val))
  have hsp := split_top_gen n (by omega) ψ.val
  dsimp only at hQ hsp
  rw [← hsp, ← heq] at hQ
  have hv_no : ∀ {γ : ExtAlg k}, (∀ S, γ S ≠ 0 → monoInPath (n - 1) S) → noGen v γ = γ :=
    fun h ↦ noGen_eq_self_of_not_inPath (by simp [v, PathGen.inPath]) h
  have he_no : ∀ {γ : ExtAlg k}, (∀ S, γ S ≠ 0 → monoInPath (n - 1) S) → noGen e γ = γ :=
    fun h ↦ noGen_eq_self_of_not_inPath (by simp [e, PathGen.inPath]; omega) h
  have hω_in : ∀ S, (ω₁.val + ω₂.val) S ≠ 0 → monoInPath (n - 2) S := fun S hS ↦ by
    by_cases h0 : ω₁.val S = 0
    · exact monoInPath_mono (by omega) (ω₂.property S (by simpa [h0] using hS)).1
    · exact (ω₁.property S h0).1
  have hrhs_in : ∀ S, (mulGen v' ξ + mulGen e' (ω₁.val + ω₂.val)) S ≠ 0 →
      monoInPath (n - 1) S := fun S hS ↦ by
    by_cases h0 : (mulGen v' ξ) S = 0
    · exact mulGen_preserves_inPath
        (show e'.inPath (n - 1) by dsimp [e', PathGen.inPath]; omega)
        (fun T hT ↦ monoInPath_mono (by omega) (hω_in T hT)) S
        (by simpa [h0] using hS)
    · exact mulGen_preserves_inPath
        (show v'.inPath (n - 1) by dsimp [v', PathGen.inPath]; omega) hξ S h0
  have hA_in : ∀ S, (-Q ψA - mulGen v' ψC -
      (mulGen v' ξ + mulGen e' (ω₁.val + ω₂.val))) S ≠ 0 → monoInPath (n - 1) S := fun S hS ↦ by
    by_cases h0 : (mulGen v' ξ + mulGen e' (ω₁.val + ω₂.val)) S = 0
    · rw [sub_apply, h0, sub_zero] at hS
      by_cases h0' : (-Q ψA) S = 0
      · exact mulGen_preserves_inPath
          (show v'.inPath (n - 1) by dsimp [v', PathGen.inPath]; omega)
          hlev.2.2.1 S (fun hz ↦ hS (by rw [sub_apply, h0', hz, sub_zero]))
      · exact Q_preserves_inPath hlev.2.1 S (by simpa using h0')
    · exact hrhs_in S h0
  have hz : Q (noGen v (noGen e ψ.val)) +
      mulGen v (-Q ψA - mulGen v' ψC - (mulGen v' ξ + mulGen e' (ω₁.val + ω₂.val))) +
      mulGen e (-Q ψC) + mulGen v (mulGen e (Q (derivGen e (derivGen v ψ.val)))) = 0 := by
    rw [map_sub, map_sub, ← sub_eq_zero.mpr hQ.symm]
    dsimp only [v, e, v', e']; simp only [map_sub]; abel
  have hAeq : -Q ψA - mulGen v' ψC = mulGen v' ξ + mulGen e' (ω₁.val + ω₂.val) :=
    sub_eq_zero.mp ((top_four_eq_zero_iff hne
      (hv_no (Q_preserves_inPath hlev.1)) (he_no (Q_preserves_inPath hlev.1))
      (hv_no hA_in) (he_no hA_in)
      (hv_no fun S hS ↦ Q_preserves_inPath hlev.2.2.1 S (by simpa using hS))
      (he_no fun S hS ↦ Q_preserves_inPath hlev.2.2.1 S (by simpa using hS))
      (hv_no (Q_preserves_inPath hlev.2.2.2)) (he_no (Q_preserves_inPath hlev.2.2.2))).mp hz).2.1
  -- Second split at `(v', e')` on level `n - 1`:
  let a₀ := noGen v' (noGen e' ψA)
  let aA := derivGen v' (noGen e' ψA)
  let aC := noGen v' (derivGen e' ψA)
  let aB := derivGen e' (derivGen v' ψA)
  have hlevA := noGen_derivGen_inPath_pred (show 2 ≤ n - 1 by omega) hlev.2.1
  have hQA := Q_top_four_eq (n - 1) (by omega) a₀ aA aC aB
  have hspA := split_top_gen (n - 1) (by omega) ψA
  dsimp only at hQA hspA
  have hsubA : n - 1 - 1 = n - 2 := by omega
  have hsubA2 : n - 1 - 2 = n - 3 := by omega
  rw [hsubA, hsubA2] at hQA hspA
  rw [← hspA] at hQA
  -- Extract the `e'`-component directly via `noGen v' (derivGen e' _)`:
  have hv'_no : ∀ {γ : ExtAlg k}, (∀ S, γ S ≠ 0 → monoInPath (n - 2) S) → noGen v' γ = γ :=
    fun h ↦ noGen_eq_self_of_not_inPath (by simp [v', PathGen.inPath]) h
  have he'_no : ∀ {γ : ExtAlg k}, (∀ S, γ S ≠ 0 → monoInPath (n - 2) S) → noGen e' γ = γ :=
    fun h ↦ noGen_eq_self_of_not_inPath (by simp [e', PathGen.inPath]; omega) h
  have hproj' := congrArg (fun x ↦ noGen v' (derivGen e' x)) hAeq
  rw [map_sub, map_neg, hQA] at hproj'
  have hQ0 : derivGen e' (Q a₀) = 0 :=
    derivGen_of_noGen e' (Q a₀) (he'_no (Q_preserves_inPath hlevA.1))
  have hQA_term : derivGen e' (mulGen v' (-Q aA - mulGen (.vert (n - 3)) aC)) =
      -mulGen v' (derivGen e' (-Q aA - mulGen (.vert (n - 3)) aC)) :=
    derivGen_mulGen_of_ne hne'.symm _
  have hQB_term : noGen v' (derivGen e' (mulGen v' (mulGen e' (Q aB)))) = 0 := by
    rw [derivGen_mulGen_of_ne hne'.symm, map_neg, noGen_mulGen_self, neg_zero]
  have hlev_aC : ∀ S, aC S ≠ 0 → monoInPath (n - 2) S := fun S hS ↦ by
    simpa [hsubA] using hlevA.2.2.1 S hS
  have hQC_term : noGen v' (derivGen e' (mulGen e' (-Q aC))) = -Q aC := by
    rw [map_neg, map_neg, derivGen_mulGen_of_noGen e' (Q aC) (he'_no (Q_preserves_inPath hlev_aC)),
      map_neg, hv'_no (Q_preserves_inPath hlev_aC)]
  have hω_term : noGen v' (derivGen e' (mulGen e' (ω₁.val + ω₂.val))) = ω₁.val + ω₂.val := by
    rw [derivGen_mulGen_of_noGen e' (ω₁.val + ω₂.val) (he'_no hω_in), hv'_no hω_in]
  have hQaC : Q aC = ω₁.val + ω₂.val := by
    have hL : noGen v' (derivGen e'
        (Q a₀ + mulGen v' (-Q aA - mulGen (.vert (n - 3)) aC) +
          mulGen e' (-Q aC) + mulGen v' (mulGen e' (Q aB)))) = -Q aC := by
      simp only [map_add, hQ0, zero_add, hQA_term, map_neg, noGen_mulGen_self,
        neg_zero, hQB_term, add_zero]
      rw [show -(noGen v' (derivGen e' (mulGen e' (Q aC)))) =
          noGen v' (derivGen e' (mulGen e' (-Q aC))) by simp only [map_neg]]
      exact hQC_term
    have hR : noGen v' (derivGen e' (mulGen v' ξ + mulGen e' (ω₁.val + ω₂.val))) =
        ω₁.val + ω₂.val := by
      rw [map_add, map_add, derivGen_mulGen_of_ne hne'.symm, map_neg, noGen_mulGen_self,
        neg_zero, zero_add, hω_term]
    have hmid : noGen v' (derivGen e' (mulGen v' ψC)) = 0 := by
      rw [derivGen_mulGen_of_ne hne'.symm, map_neg, noGen_mulGen_self, neg_zero]
    dsimp only [v', e'] at hL hmid
    rw [map_sub, map_sub, map_neg, map_neg, hR, hmid, sub_zero,
      show -(mulGen (PathGen.vert (n - 2)) (Q aA)) -
          mulGen (PathGen.vert (n - 2)) (mulGen (PathGen.vert (n - 3)) aC) =
        mulGen (PathGen.vert (n - 2)) (-Q aA - mulGen (PathGen.vert (n - 3)) aC)
        by simp only [map_sub, map_neg], hL, neg_neg] at hproj'
    exact hproj'
  have hQω1 : Q (projSupp (Finset.range (n - 2)) aC) = ω₁.val := by
    rw [Q_projSupp, hQaC, map_add,
      show projSupp (Finset.range (n - 2)) ω₁.val = ω₁.val from
        (projPred_eq_self_iff _ _).mpr fun S hS ↦ (ω₁.property S hS).2.1]
    have h0 : projSupp (Finset.range (n - 2)) ω₂.val = 0 := by
      ext S; rw [projSupp, projPred_apply, zero_apply]
      split_ifs with hs
      · by_contra hne0
        have := congrArg Finset.card ((ω₂.property S hne0).2.1.symm.trans hs)
        simp only [Finset.card_range] at this; omega
      · rfl
    rw [h0, add_zero]
  have hQω2 : Q (projSupp (Finset.range (n - 3)) aC) = ω₂.val := by
    rw [Q_projSupp, hQaC, map_add,
      show projSupp (Finset.range (n - 3)) ω₂.val = ω₂.val from
        (projPred_eq_self_iff _ _).mpr fun S hS ↦ (ω₂.property S hS).2.1]
    have h0 : projSupp (Finset.range (n - 3)) ω₁.val = 0 := by
      ext S; rw [projSupp, projPred_apply, zero_apply]
      split_ifs with hs
      · by_contra hne0
        have := congrArg Finset.card ((ω₁.property S hne0).2.1.symm.trans hs)
        simp only [Finset.card_range] at this; omega
      · rfl
    rw [h0, zero_add]
  have hdeg_aC : ∀ S, aC S ≠ 0 → S.card = p - 1 := fun S hS ↦ by
    rw [noGen_apply_eq] at hS; split_ifs at hS with hv'S; · exact (hS rfl).elim
    rw [derivGen_apply_eq] at hS; split_ifs at hS with he'S; · exact (hS rfl).elim
    have hnz1 : ψA (insert e' S) ≠ 0 := fun hz ↦ hS (by rw [hz, mul_zero])
    rw [derivGen_apply_eq] at hnz1; split_ifs at hnz1 with hvS; · exact (hnz1 (by simp)).elim
    rw [noGen_apply_eq] at hnz1; split_ifs at hnz1 with heS; · exact (hnz1 (by simp)).elim
    have hnz2 : ψ.val (insert v (insert e' S)) ≠ 0 := fun hz ↦ hnz1 (by rw [hz, mul_zero])
    have hc := (ψ.property _ hnz2).2.2
    rw [Finset.card_insert_of_notMem hvS, Finset.card_insert_of_notMem he'S] at hc; omega
  constructor
  · apply Subtype.ext; rw [h₁]; change mkHSub k ω₁ hQ₁ = 0; rw [mkHSub_eq_zero_iff]
    cases p with
    | zero =>
      ext T; by_cases hT : T.card = 0
      · rw [← hQω1]; exact Q_apply_card_zero _ hT
      · by_contra hne0; exact hT (ω₁.property T hne0).2.2
    | succ r =>
      refine ⟨⟨projSupp (Finset.range (n - 2)) aC, fun T hT ↦ ?_⟩, hQω1⟩
      rw [projSupp, projPred_apply] at hT; split_ifs at hT with hs
      · exact ⟨hlev_aC T hT, hs, by simpa using hdeg_aC T hT⟩
      · exact (hT rfl).elim
  · apply Subtype.ext; rw [h₂]; change mkHSub k ω₂ hQ₂ = 0; rw [mkHSub_eq_zero_iff]
    cases p with
    | zero =>
      ext T; by_cases hT : T.card = 0
      · rw [← hQω2]; exact Q_apply_card_zero _ hT
      · by_contra hne0; exact hT (ω₂.property T hne0).2.2
    | succ r =>
      refine ⟨⟨projSupp (Finset.range (n - 3)) aC, fun T hT ↦ ?_⟩, hQω2⟩
      rw [projSupp, projPred_apply] at hT; split_ifs at hT with hs
      · exact ⟨inPath_pred_two_of_supp (n := n - 1) (by omega) (by simpa [hsubA] using hlev_aC T hT)
          (by simpa [hsubA2] using hs), hs, by simpa using hdeg_aC T hT⟩
      · exact (hT rfl).elim

/-- Lemma 3.5(I): `A_n ∘ C_{n-1}` is injective for `n ≥ 3`. -/
theorem opA_comp_opCPair_injective (n : ℕ) (hn : 3 ≤ n) (p : ℕ) :
    Function.Injective ((opA k n (by omega) (p + 1)).comp (opCPair k (n - 1) (by omega) p)) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨u₁, u₂⟩ h
  rw [LinearMap.mem_ker, LinearMap.comp_apply] at h
  obtain ⟨ω₁, η₁, hQ₁, _, hu₁, hC₁⟩ := opC1_spec k (show 2 ≤ n - 1 by omega) u₁
  obtain ⟨ω₂, η₂, hQ₂, _, hu₂, hC₂⟩ := opC2_spec k (show 2 ≤ n - 1 by omega) u₂
  change opA k n (by omega) (p + 1) (opC1 k (n - 1) (by omega) p u₁ +
    opC2 k (n - 1) (by omega) p u₂) = 0 at h
  rw [hC₁, hC₂, ← mkHSub_add, opA_mkHSub, mkHSub_eq_zero_iff] at h
  obtain ⟨ψ, hψ⟩ := h
  have hξ_in : ∀ S, (η₁.val + η₂.val) S ≠ 0 → monoInPath (n - 1) S := fun S hS ↦ by
    by_cases h0 : η₁.val S = 0
    · exact monoInPath_mono (by omega) (η₂.property S (by simpa [h0] using hS)).1
    · exact monoInPath_mono (by omega) (η₁.property S h0).1
  have h0 := edge_proj_of_opA_opC_eq_zero k hn hξ_in hQ₁ hQ₂ hu₁ hu₂ (ψ := ψ) (by
    rw [hψ]; simp only [Submodule.coe_add, show n - 1 - 1 = n - 2 by omega,
      show n - 1 - 2 = n - 3 by omega, map_add]; abel)
  exact Prod.ext h0.1 h0.2

/-- Lemma 3.5(II): `A_{n+1}(B_n) ∩ A_{n+1}(C_n) = 0` for `n ≥ 2`. -/
theorem disjoint_RSpace_map_TSpace (n : ℕ) (hn : 2 ≤ n) (p : ℕ) :
    Disjoint (RSpace k n (p + 1))
      ((TSpace k n (p + 1)).map (opA k (n + 1) (by omega) (p + 1))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Submodule.disjoint_def]
  intro x hxR hxT
  obtain ⟨b, hb, hbx⟩ := hxR
  obtain ⟨t, ht, htx⟩ := hxT
  obtain ⟨⟨u₁, u₂⟩, rfl⟩ := ht
  obtain ⟨ω₁, η₁, hQ₁, _, hu₁, hC₁⟩ := opC1_spec k (show 2 ≤ m + 2 by omega) u₁
  obtain ⟨ω₂, η₂, hQ₂, _, hu₂, hC₂⟩ := opC2_spec k (show 2 ≤ m + 2 by omega) u₂
  have hb_ex : ∃ (αB : ExtAlg k), (∀ S, αB S ≠ 0 → monoInPath (m + 2) S) ∧
      ∃ (hB_e : mulGen (.vert (m + 1)) (mulGen (.edge m) αB) ∈ PathE k (m + 2) (p + 1))
        (hQB : Q (mulGen (.vert (m + 1)) (mulGen (.edge m) αB)) = 0),
        b = mkHSub k ⟨mulGen (.vert (m + 1)) (mulGen (.edge m) αB), hB_e⟩ hQB := by
    cases p with
    | zero =>
      refine ⟨0, fun _ h ↦ (h rfl).elim, by simp, by simp, ?_⟩
      rw [show b = 0 from hb]
      refine (mkHSub_zero k (n := m + 2) (p := 1)).symm.trans ?_
      exact mkHSub_congr k (by dsimp only; simp)
    | succ r =>
      obtain ⟨⟨v₁, v₂⟩, rfl⟩ := hb
      obtain ⟨⟨β₁, hβ₁⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v₁
      obtain ⟨⟨β₂, hβ₂⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v₂
      have hQβ₁ : Q β₁.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hβ₁)
      have hQβ₂ : Q β₂.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hβ₂)
      have hB1_e := mulB1_mem_PathE k (n := m + 2) (by omega) β₁.property
      have hB2_e := mulB2_mem_PathE k (n := m + 2) (by omega) β₂.property
      refine ⟨β₁.val + β₂.val, fun S hS ↦ by
        by_cases h0 : β₁.val S = 0
        · exact monoInPath_mono (by omega) (β₂.property S (by simpa [h0] using hS)).1
        · exact monoInPath_mono (by omega) (β₁.property S h0).1,
        by rw [map_add, map_add]; exact Submodule.add_mem _ hB1_e hB2_e,
        by rw [Q_mulGen_B m, map_add, hQβ₁, hQβ₂, add_zero, map_zero, map_zero], ?_⟩
      change opB1 k (m + 2) (by omega) r (mkHSub k β₁ hQβ₁) +
        opB2 k (m + 2) (by omega) r (mkHSub k β₂ hQβ₂) = _
      rw [opB1_mkHSub, opB2_mkHSub, ← mkHSub_add]
      exact mkHSub_congr k (by
        simp only [Submodule.coe_add, map_add, show m + 2 - 1 = m + 1 by omega,
          show m + 2 - 2 = m by omega])
  obtain ⟨αB, hαB_in, hB_e, hQB, rfl⟩ := hb_ex
  have hdiff : opA k (m + 3) (by omega) (p + 1) (opCPair k (m + 2) (by omega) p (u₁, u₂)) -
      opA k (m + 3) (by omega) (p + 1)
        (mkHSub k ⟨mulGen (.vert (m + 1)) (mulGen (.edge m) αB), hB_e⟩ hQB) = 0 :=
    sub_eq_zero.mpr (htx.trans hbx.symm)
  change opA k (m + 3) (by omega) (p + 1)
    (opC1 k (m + 2) (by omega) p u₁ + opC2 k (m + 2) (by omega) p u₂) - _ = 0 at hdiff
  rw [hC₁, hC₂, ← mkHSub_add, opA_mkHSub, opA_mkHSub, ← mkHSub_sub, mkHSub_eq_zero_iff] at hdiff
  obtain ⟨ψ, hψ⟩ := hdiff
  have hξ_in : ∀ S, (η₁.val + η₂.val - mulGen (.edge m) αB) S ≠ 0 → monoInPath (m + 2) S :=
    fun S hS ↦ by
      by_cases h0 : (mulGen (.edge m) αB) S = 0
      · rw [sub_apply, h0, sub_zero] at hS
        by_cases h1 : η₁.val S = 0
        · exact monoInPath_mono (by omega) (η₂.property S (by simpa [h1] using hS)).1
        · exact monoInPath_mono (by omega) (η₁.property S h1).1
      · exact mulGen_preserves_inPath
          (show (PathGen.edge m).inPath (m + 2) by dsimp [PathGen.inPath]; omega) hαB_in S h0
  have h0 := edge_proj_of_opA_opC_eq_zero k (show 3 ≤ m + 3 by omega) (ξ := η₁.val + η₂.val -
      mulGen (.edge m) αB) hξ_in hQ₁ hQ₂ hu₁ hu₂ (ψ := ψ) (by
    rw [hψ]; simp only [Submodule.coe_add, show m + 2 - 1 = m + 1 by omega,
      show m + 2 - 2 = m by omega, map_add, sub_eq_add_neg,
      Submodule.coe_neg, map_neg]; ac_rfl)
  rw [← htx, h0.1, h0.2]
  change opA k (m + 3) (by omega) (p + 1) (opCPair k (m + 2) (by omega) p 0) = 0
  rw [map_zero, map_zero]

/-- Decomposition `𝒦̃_n^p = P_n^p ⊔ Q_n^p` for `n ≥ 2, p ≥ 1` (Eq. (24)). -/
lemma KEssTilde_eq_sup (n p : ℕ) (hn : 2 ≤ n) (hp : 1 ≤ p)
    (hsup : PSpace k n p ⊔ BSpace k n p ⊔ TSpace k n p = ⊤) :
    KEssTilde k n p = PSpace k n p ⊔ QSpace k n p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  have hPK : PSpace k (m + 2) (q + 1) ≤ KEssTilde k (m + 2) (q + 1) := by
    rintro _ ⟨u, rfl⟩
    rw [KEssTilde, LinearMap.mem_ker]
    exact LinearMap.congr_fun (opA_comp_opA k (m + 3) (by omega) q) u
  refine le_antisymm ?_ (sup_le hPK inf_le_right)
  intro x hx
  have hxt : x ∈ PSpace k (m + 2) (q + 1) ⊔ BSpace k (m + 2) (q + 1) ⊔
      TSpace k (m + 2) (q + 1) := hsup ▸ trivial
  obtain ⟨pb, hpb, t, ht, rfl⟩ := Submodule.mem_sup.mp hxt
  obtain ⟨p', hp', b', hb', rfl⟩ := Submodule.mem_sup.mp hpb
  have hAp : opA k (m + 3) (by omega) (q + 1) p' = 0 := hPK hp'
  have hsum : opA k (m + 3) (by omega) (q + 1) b' +
      opA k (m + 3) (by omega) (q + 1) t = 0 := by
    have := LinearMap.mem_ker.mp hx; simp only [map_add, hAp, zero_add] at this; exact this
  have hmemR : opA k (m + 3) (by omega) (q + 1) t ∈ RSpace k (m + 2) (q + 1) :=
    ⟨-b', Submodule.neg_mem _ hb', by
      rw [map_neg]; exact (eq_neg_of_add_eq_zero_right hsum).symm⟩
  have hmemT : opA k (m + 3) (by omega) (q + 1) t ∈
      (TSpace k (m + 2) (q + 1)).map (opA k (m + 3) (by omega) (q + 1)) := ⟨t, ht, rfl⟩
  have hAt0 : opA k (m + 3) (by omega) (q + 1) t = 0 :=
    Submodule.disjoint_def.mp (disjoint_RSpace_map_TSpace k (m + 2) (by omega) q) _ hmemR hmemT
  obtain ⟨u, rfl⟩ := ht
  have hu0 : u = 0 := opA_comp_opCPair_injective k (m + 3) (by omega) q (by
    simpa [LinearMap.comp_apply] using hAt0)
  rw [hu0, map_zero, add_zero]
  have hAb0 : opA k (m + 3) (by omega) (q + 1) b' = 0 := by simpa [hu0] using hsum
  exact Submodule.add_mem_sup hp' ⟨hb', hAb0⟩

/-! ### Lemma 3.6 — Vanishing triple compositions -/

/-- Lemma 3.6(I): `A_{n+1} ∘ B_n^1 ∘ A_{n-1} = 0` for `n ≥ 2`. -/
theorem opA_opB1_opA_eq_zero (n : ℕ) (hn : 2 ≤ n) (p : ℕ)
    (u : HEss k (n - 2) p) :
    opA k (n + 1) (by omega) (p + 3)
      (opB1 k n hn (p + 1) (opA k (n - 1) (by omega) p u)) = 0 := by
  obtain ⟨⟨ω, hω⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  have hQω : Q ω.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hω)
  change opA k (n + 1) (by omega) (p + 3)
    (opB1 k n hn (p + 1) (opA k (n - 1) (by omega) p (mkHSub k ω hQω))) = 0
  rw [opA_mkHSub, opB1_mkHSub, opA_mkHSub, mkHSub_eq_zero_iff]
  have hmem : -mulGen (.edge (n - 1))
      (mulGen (.edge (n - 2)) (mulGen (.vert (n - 2)) ω.val)) ∈ PathE k (n + 1) (p + 3) := by
    have hD := mulD_mem_PathE k hn ω.property
    have hE := mulEdge1_mem_PathE k (n := n + 1) (by omega) hD
    simpa [Nat.add_sub_cancel] using Submodule.neg_mem _ hE
  refine ⟨⟨_, hmem⟩, ?_⟩
  dsimp only
  rw [map_neg, Q_mulGen_edge_eq (n - 1), Q_mulGen_D (n - 2) ω.val, hQω,
    map_zero, map_zero, map_zero, sub_zero, neg_neg, show n - 1 + 1 = n by omega]
  change mulGen (.vert n) (mulGen (.vert (n - 1))
      (mulGen (.edge (n - 2)) (mulGen (.vert (n - 2)) ω.val))) =
    mulGen (.vert (n + 1 - 1)) (mulGen (.vert (n - 1))
      (mulGen (.edge (n - 2)) (mulGen (.vert (n - 1 - 1)) ω.val)))
  rw [Nat.add_sub_cancel]; rfl

/-- Lemma 3.6(II) (first branch): `A_{n+1} ∘ B_n^1 ∘ B_{n-1}^1 = 0` for `n ≥ 3`. -/
theorem opA_opB1_opB1_eq_zero (n : ℕ) (hn : 3 ≤ n) (p : ℕ)
    (u : HEss k (n - 2) p) :
    opA k (n + 1) (by omega) (p + 4)
      (opB1 k n (by omega) (p + 2) (opB1 k (n - 1) (by omega) p u)) = 0 := by
  obtain ⟨⟨ω, hω⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  have hQω : Q ω.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hω)
  change opA k (n + 1) (by omega) (p + 4)
    (opB1 k n (by omega) (p + 2) (opB1 k (n - 1) (by omega) p (mkHSub k ω hQω))) = 0
  rw [opB1_mkHSub, opB1_mkHSub, opA_mkHSub, mkHSub_eq_zero_iff]
  have hB : mulGen (.vert (n - 2)) (mulGen (.edge (n - 3)) ω.val) ∈ PathE k (n - 1) (p + 2) := by
    have := mulB1_mem_PathE k (n := n - 1) (by omega) ω.property
    rwa [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega] at this
  have hE1 := mulEdge1_mem_PathE k (by omega) hB
  have hE2 := mulEdge1_mem_PathE k (n := n + 1) (by omega) hE1
  refine ⟨⟨-mulGen (.edge (n - 1)) (mulGen (.edge (n - 2))
      (mulGen (.vert (n - 2)) (mulGen (.edge (n - 3)) ω.val))),
    Submodule.neg_mem _ (by simpa [Nat.add_sub_cancel] using hE2)⟩, ?_⟩
  dsimp only
  rw [map_neg, Q_mulGen_edge_eq (n - 1), Q_mulGen_D (n - 2), Q_mulGen_edge_eq (n - 3) ω.val,
    hQω, map_zero, sub_zero, map_neg, map_neg,
    show n - 3 + 1 = n - 2 by omega, mulGen_mulGen_self, map_zero, neg_zero, map_zero,
    sub_zero, neg_neg]
  simp only [show n - 1 + 1 = n by omega, show n - 1 - 1 = n - 2 by omega,
    show n - 1 - 2 = n - 3 by omega, Nat.add_sub_cancel]

/-- Lemma 3.6(II) (second branch): `A_{n+1} ∘ B_n^1 ∘ B_{n-1}^2 = 0` for `n ≥ 3`. -/
theorem opA_opB1_opB2_eq_zero (n : ℕ) (hn : 3 ≤ n) (p : ℕ)
    (u : HEss k (n - 3) p) :
    opA k (n + 1) (by omega) (p + 4)
      (opB1 k n (by omega) (p + 2) (opB2 k (n - 1) (by omega) p u)) = 0 := by
  obtain ⟨⟨ω, hω⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  have hQω : Q ω.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hω)
  change opA k (n + 1) (by omega) (p + 4)
    (opB1 k n (by omega) (p + 2) (opB2 k (n - 1) (by omega) p (mkHSub k ω hQω))) = 0
  rw [opB2_mkHSub, opB1_mkHSub, opA_mkHSub, mkHSub_eq_zero_iff]
  have hB : mulGen (.vert (n - 2)) (mulGen (.edge (n - 3)) ω.val) ∈ PathE k (n - 1) (p + 2) := by
    have := mulB2_mem_PathE k (n := n - 1) (by omega) ω.property
    rwa [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega] at this
  have hE1 := mulEdge1_mem_PathE k (by omega) hB
  have hE2 := mulEdge1_mem_PathE k (n := n + 1) (by omega) hE1
  refine ⟨⟨-mulGen (.edge (n - 1)) (mulGen (.edge (n - 2))
      (mulGen (.vert (n - 2)) (mulGen (.edge (n - 3)) ω.val))),
    Submodule.neg_mem _ (by simpa [Nat.add_sub_cancel] using hE2)⟩, ?_⟩
  dsimp only
  rw [map_neg, Q_mulGen_edge_eq (n - 1), Q_mulGen_D (n - 2), Q_mulGen_edge_eq (n - 3) ω.val,
    hQω, map_zero, sub_zero, map_neg, map_neg,
    show n - 3 + 1 = n - 2 by omega, mulGen_mulGen_self, map_zero, neg_zero, map_zero,
    sub_zero, neg_neg]
  simp only [show n - 1 + 1 = n by omega, show n - 1 - 1 = n - 2 by omega,
    show n - 1 - 2 = n - 3 by omega, Nat.add_sub_cancel]

/-- Lemma 3.6(III): `A_{n+1} ∘ B_n^2 ∘ A_{n-2} = 0` for `n ≥ 3`. -/
theorem opA_opB2_opA_eq_zero (n : ℕ) (hn : 3 ≤ n) (p : ℕ)
    (u : HEss k (n - 3) p) :
    opA k (n + 1) (by omega) (p + 3)
      (opB2 k n (by omega) (p + 1) (opA k (n - 2) (by omega) p u)) = 0 := by
  obtain ⟨⟨ω, hω⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  have hQω : Q ω.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hω)
  change opA k (n + 1) (by omega) (p + 3)
    (opB2 k n (by omega) (p + 1) (opA k (n - 2) (by omega) p (mkHSub k ω hQω))) = 0
  rw [opA_mkHSub, opB2_mkHSub, opA_mkHSub, mkHSub_eq_zero_iff]
  have h1 : mulGen (.edge (n - 1)) (mulGen (.edge (n - 2)) (mulGen (.vert (n - 3)) ω.val)) ∈
      PathE k (n + 1) (p + 3) := by
    have ha : mulGen (.vert (n - 3)) ω.val ∈ PathE k (n - 2) (p + 1) := by
      have := mulVert_mem_PathE k (n := n - 2) (by omega) ω.property
      rwa [show n - 2 - 1 = n - 3 by omega] at this
    have hb := mulEdge2_mem_PathE k (n := n) (by omega) ha
    simpa [Nat.add_sub_cancel] using mulEdge1_mem_PathE k (n := n + 1) (by omega) hb
  have h2 : mulGen (.edge (n - 1)) (mulGen (.vert (n - 1)) (mulGen (.edge (n - 3)) ω.val)) ∈
      PathE k (n + 1) (p + 3) := by
    have ha : mulGen (.edge (n - 3)) ω.val ∈ PathE k (n - 1) (p + 1) := by
      have := mulEdge2_mem_PathE k (n := n - 1) (by omega) ω.property
      rwa [show n - 1 - 2 = n - 3 by omega] at this
    have hb : mulGen (.vert (n - 1)) (mulGen (.edge (n - 3)) ω.val) ∈ PathE k n (p + 2) := by
      have := mulVert_mem_PathE k (n := n) (by omega) ha; exact this
    simpa [Nat.add_sub_cancel] using mulEdge1_mem_PathE k (n := n + 1) (by omega) hb
  refine ⟨⟨-mulGen (.edge (n - 1)) (mulGen (.edge (n - 2)) (mulGen (.vert (n - 3)) ω.val)) -
      mulGen (.edge (n - 1)) (mulGen (.vert (n - 1)) (mulGen (.edge (n - 3)) ω.val)),
    Submodule.sub_mem _ (Submodule.neg_mem _ h1) h2⟩, ?_⟩
  dsimp only
  have hQ_v : Q (mulGen (.vert (n - 3)) ω.val) = 0 := by
    rw [Q_mulGen_vert, hQω, map_zero, neg_zero]
  rw [map_sub, map_neg, Q_mulGen_edge_eq (n - 1), Q_mulGen_edge_eq (n - 2), hQ_v,
    map_zero, sub_zero, Q_mulGen_D (n - 1), Q_mulGen_edge_eq (n - 3) ω.val,
    hQω, map_zero, sub_zero]
  simp only [show n - 1 + 1 = n by omega, show n - 2 + 1 = n - 1 by omega,
    show n - 3 + 1 = n - 2 by omega, show n - 2 - 1 = n - 3 by omega, map_neg]; abel

/-! ### Lemma 3.7 -/

/-- Lemma 3.7 (first branch): `A_{n+1} ∘ B_n^1 = D_{n+1} ∘ (x_{n-1}^* ·)` for `n ≥ 2`. -/
theorem opA_opB1_eq_opD_mulTopVert (n : ℕ) (hn : 2 ≤ n) (p : ℕ)
    (u : HEss k (n - 1) p) :
    opA k (n + 1) (by omega) (p + 2) (opB1 k n hn p u) =
      opD k (n + 1) (by omega) (p + 1) (mulTopVert k (n - 1) (by omega) p u) := by
  obtain ⟨⟨ω, hω⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  have hQω : Q ω.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hω)
  change opA k (n + 1) (by omega) (p + 2) (opB1 k n hn p (mkHSub k ω hQω)) =
    opD k (n + 1) (by omega) (p + 1) (mulTopVert k (n - 1) (by omega) p (mkHSub k ω hQω))
  rw [opB1_mkHSub, opA_mkHSub, mulTopVert_mkHSub, opD_mkHSub,
    ← sub_eq_zero, ← mkHSub_sub, mkHSub_eq_zero_iff]
  have h1 := mulEdge1_mem_PathE k (n := n) hn ω.property
  have h2 : mulGen (.edge (n - 1)) (mulGen (.edge (n - 2)) ω.val) ∈ PathE k (n + 1) (p + 2) := by
    simpa [Nat.add_sub_cancel] using mulEdge1_mem_PathE k (n := n + 1) (by omega) h1
  refine ⟨⟨-mulGen (.edge (n - 1)) (mulGen (.edge (n - 2)) ω.val), Submodule.neg_mem _ h2⟩, ?_⟩
  dsimp only
  rw [map_neg, Q_mulGen_edge_eq (n - 1), Q_mulGen_edge_eq (n - 2) ω.val,
    hQω, map_zero, sub_zero]
  simp only [Submodule.coe_sub, show n - 1 + 1 = n by omega, show n - 2 + 1 = n - 1 by omega,
    show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega,
    show n - 1 - 1 = n - 2 by omega, map_neg]; abel

/-- Lemma 3.7 (second branch): `A_{n+1} ∘ B_n^2 = D_{n+1} ∘ A_{n-1}` for `n ≥ 2`. -/
theorem opA_opB2_eq_opD_opA (n : ℕ) (hn : 2 ≤ n) (p : ℕ)
    (u : HEss k (n - 2) p) :
    opA k (n + 1) (by omega) (p + 2) (opB2 k n hn p u) =
      opD k (n + 1) (by omega) (p + 1) (opA k (n - 1) (by omega) p u) := by
  obtain ⟨⟨ω, hω⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  have hQω : Q ω.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hω)
  change opA k (n + 1) (by omega) (p + 2) (opB2 k n hn p (mkHSub k ω hQω)) =
    opD k (n + 1) (by omega) (p + 1) (opA k (n - 1) (by omega) p (mkHSub k ω hQω))
  rw [opB2_mkHSub, opA_mkHSub, opA_mkHSub, opD_mkHSub,
    ← sub_eq_zero, ← mkHSub_sub, mkHSub_eq_zero_iff]
  have h1 := mulEdge2_mem_PathE k (n := n) hn ω.property
  have h2 : mulGen (.edge (n - 1)) (mulGen (.edge (n - 2)) ω.val) ∈ PathE k (n + 1) (p + 2) := by
    simpa [Nat.add_sub_cancel] using mulEdge1_mem_PathE k (n := n + 1) (by omega) h1
  refine ⟨⟨-mulGen (.edge (n - 1)) (mulGen (.edge (n - 2)) ω.val), Submodule.neg_mem _ h2⟩, ?_⟩
  dsimp only
  rw [map_neg, Q_mulGen_edge_eq (n - 1), Q_mulGen_edge_eq (n - 2) ω.val,
    hQω, map_zero, sub_zero]
  simp only [Submodule.coe_sub, show n - 1 + 1 = n by omega, show n - 2 + 1 = n - 1 by omega,
    show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega,
    show n - 1 - 1 = n - 2 by omega, map_neg]; abel

end DaniMainkar.PathGraphs
