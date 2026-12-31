/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.PathGraphs.OperatorRelations

/-!
# Injectivity of D_n ∘ I_{n-1} and triple compositions

Proves Lemmas 3.8 and 3.9(I)–(II) from arXiv:2611.17014v2:
* \opD_injective\: \D_n ∘ I_{n-1}\ is injective for all  ≥ 2\ and \p : ℕ\ (Lemma 3.8).
* \opA_opB1_opCPair_injective\: \A_{n+1} ∘ B_n^1 ∘ C_{n-1}\ is injective for  ≥ 3\ (Lemma 3.9(I)).
* \opA_opB2_opCPair_injective\: \A_{n+1} ∘ B_n^2 ∘ C_{n-2}\ is injective for  ≥ 4\ (Lemma 3.9(II)).
-/

@[expose] public section

namespace DaniMainkar.PathGraphs

variable (k : Type) [Field k]

private lemma opD_mult_ev {n p : ℕ} (hn : 2 ≤ n) (ω : PathE k (n - 2) p)
    {S : Finset PathGen}
    (hS : (mulGen (.edge (n - 2)) (mulGen (.vert (n - 2)) ω.val)) S ≠ 0) :
    monoMult (n - 1) S = 1 ∧ monoMult (n - 2) S = 2 := by
  let e := PathGen.edge (n - 2)
  let v' := PathGen.vert (n - 2)
  rw [extAlg_eq_sum_support ω.val, map_sum, map_sum, extAlg_sum_apply] at hS
  obtain ⟨T, hT, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
  rw [map_smul, map_smul, mulGen_mono] at hnz
  split_ifs at hnz with hv'T; · simp at hnz
  rw [map_smul, mulGen_mono] at hnz
  split_ifs at hnz with heT; · simp at hnz
  simp only [smul_apply, smul_eq_mul, mono, Finsupp.single_apply] at hnz
  split_ifs at hnz with heq; swap; · simp at hnz
  subst heq
  have hsupp := (ω.property T (Finsupp.mem_support_iff.mp hT)).2.1
  have hm1 : monoMult (n - 1) T = 0 := by
    by_contra hpos
    have hm := mem_monoSupp_iff_pos_mult.mpr (Nat.pos_of_ne_zero hpos)
    rw [hsupp, Finset.mem_range] at hm; omega
  have hm2 : monoMult (n - 2) T = 0 := by
    by_contra hpos
    have hm := mem_monoSupp_iff_pos_mult.mpr (Nat.pos_of_ne_zero hpos)
    rw [hsupp, Finset.mem_range] at hm; omega
  have hv'e : v' ∉ T := hv'T
  have h1 : n - 2 + 1 = n - 1 := by omega
  have h2 : n - 2 ≠ n - 1 := by omega
  constructor
  · rw [monoMult, Finset.sum_insert heT, Finset.sum_insert hv'e, ← monoMult, hm1]
    simp [v', PathGen.mult, h1, h2]
  · rw [monoMult, Finset.sum_insert heT, Finset.sum_insert hv'e, ← monoMult, hm2]
    simp [v', PathGen.mult, h1, h2.symm]

/-- Helper for Lemma 3.8 (`n = 2`): `τ' = mulGen (edge 0) (mulGen (vert 0) ξ)`. -/
private lemma opD_tau_split_two {p : ℕ} {τ' : ExtAlg k}
    (hτ'_props : ∀ S, τ' S ≠ 0 →
      monoInPath 2 S ∧ S.card = p + 1 ∧ monoMult 1 S = 1 ∧ monoMult 0 S = 2) :
    τ' = mulGen (.edge 0) (mulGen (.vert 0) (derivGen (.vert 0) (derivGen (.edge 0) τ'))) := by
  let v := PathGen.vert 1; let e := PathGen.edge 0; let v' := PathGen.vert 0
  have hsp := split_top_gen 2 (by omega) τ'
  dsimp only at hsp
  have hmem_all : ∀ S, τ' S ≠ 0 → e ∈ S ∧ v' ∈ S ∧ v ∉ S := fun S hnz ↦ by
    have ⟨hin, _, hm1, hm2⟩ := hτ'_props S hnz
    have honly : ∀ g ∈ S, g = v' ∨ g = v ∨ g = e := fun g hg ↦ by
      have hgp := hin g hg
      cases g with
      | vert i =>
        have hi_le : i ≤ 1 := Nat.le_of_lt_succ hgp
        rcases Nat.le_iff_lt_or_eq.mp hi_le with hi | rfl
        · exact Or.inl (by simp [v', show i = 0 by omega])
        · exact Or.inr (Or.inl rfl)
      | edge i => simp only [PathGen.inPath] at hgp; exact Or.inr (Or.inr (by congr 1; omega))
    have he_in : e ∈ S := by
      by_contra hne
      have : monoMult 1 S = 0 := Finset.sum_eq_zero fun g hg ↦ by
        rcases honly g hg with rfl | rfl | rfl
        · simp [v', PathGen.mult]
        · exfalso
          have hsub : monoMult 0 S ≤ 1 := by
            calc monoMult 0 S = ∑ x ∈ S.erase v, x.mult 0 := by
                  rw [monoMult, ← Finset.sum_erase_add S _ hg]; simp [v, PathGen.mult]
              _ ≤ ∑ x ∈ ({v'} : Finset PathGen), x.mult 0 := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.zero_le _)
                  intro x hx
                  rcases honly x (Finset.mem_erase.mp hx).2 with rfl | rfl | rfl
                  · simp [v']
                  · exact absurd rfl (Finset.mem_erase.mp hx).1
                  · exact absurd (Finset.mem_erase.mp hx).2 hne
              _ = 1 := by simp [v', PathGen.mult]
          omega
        · exact absurd hg hne
      omega
    have hv_not : v ∉ S := fun hvS ↦ by
      have hne_ve : v ≠ e := by simp [v, e]
      have h2 : 2 ≤ monoMult 1 S := by
        calc 2 = ∑ x ∈ ({v, e} : Finset PathGen), x.mult 1 := by
              simp [v, e, hne_ve, PathGen.mult]
          _ ≤ monoMult 1 S := Finset.sum_le_sum_of_subset_of_nonneg
              (by intro x hx; rcases Finset.mem_insert.mp hx with rfl | h
                  · exact hvS
                  · exact Finset.mem_singleton.mp h ▸ he_in)
              (fun _ _ _ ↦ Nat.zero_le _)
      omega
    have hv'_in : v' ∈ S := by
      by_contra hnv
      have : monoMult 0 S ≤ 1 := by
        calc monoMult 0 S ≤ ∑ x ∈ ({e} : Finset PathGen), x.mult 0 := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.zero_le _)
              intro x hx
              rcases honly x hx with rfl | rfl | rfl
              · exact absurd hx hnv
              · exact absurd hx hv_not
              · simp [e]
          _ = 1 := by simp [e, PathGen.mult]
      omega
    exact ⟨he_in, hv'_in, hv_not⟩
  have h0 : noGen v (noGen e τ') = 0 := by
    ext S; rw [zero_apply, noGen_apply_eq]; split_ifs with hvS; · rfl
    rw [noGen_apply_eq]; split_ifs with heS; · rfl
    by_contra hnz; exact heS (hmem_all S hnz).1
  have hA : derivGen v (noGen e τ') = 0 := by
    ext S; rw [zero_apply, derivGen_apply_eq]; split_ifs with hvS; · simp
    rw [noGen_apply_eq]; split_ifs with heS; · simp
    by_contra hnz
    exact (hmem_all _ (fun hz ↦ hnz (by rw [hz, mul_zero]))).2.2 (Finset.mem_insert_self _ _)
  have hB : derivGen e (derivGen v τ') = 0 := by
    ext S; rw [zero_apply, derivGen_apply_eq]; split_ifs with heS; · simp
    rw [derivGen_apply_eq]; split_ifs with hvS; · simp
    by_contra hnz
    exact (hmem_all _ (fun hz ↦ hnz (by rw [hz, mul_zero, mul_zero]))).2.2
      (Finset.mem_insert_self _ _)
  have hno_v : noGen v (derivGen e τ') = derivGen e τ' := by
    ext S; rw [noGen_apply_eq]; split_ifs with hvS; swap; · rfl
    symm; rw [derivGen_apply_eq]; split_ifs with heS; · rfl
    have h0' : τ' (insert e S) = 0 := by
      by_contra hnz
      exact (hmem_all _ hnz).2.2 (Finset.mem_insert_of_mem hvS)
    rw [h0', mul_zero]
  have hC_eq : derivGen e τ' = mulGen v' (derivGen v' (derivGen e τ')) := by
    have h := noGen_add_mulGen_derivGen v' (derivGen e τ')
    have hnv : noGen v' (derivGen e τ') = 0 := by
      ext S; rw [zero_apply, noGen_apply_eq]; split_ifs with hv'S; · rfl
      rw [derivGen_apply_eq]; split_ifs with heS; · rfl
      by_contra hnz
      have hv' := (hmem_all _ (fun hz ↦ hnz (by rw [hz, mul_zero]))).2.1
      have hne_ev' : v' ≠ e := by simp [v', e]
      exact hv'S (by simpa [hne_ev'] using hv')
    rw [hnv, zero_add] at h; exact h.symm
  rw [h0, hA, hB, map_zero, map_zero, map_zero, zero_add, zero_add, add_zero, hno_v, hC_eq] at hsp
  exact hsp

/-- Helper for Lemma 3.8 (`n ≥ 3`): `∂_v (noGen e τ') = v' ∧ e' ∧ ξ'`. -/
private lemma opD_tau_split_three_A {n p : ℕ} (hn3 : 3 ≤ n) {τ' : ExtAlg k}
    (hτ'_props : ∀ S, τ' S ≠ 0 →
      monoInPath n S ∧ S.card = p + 1 ∧ monoMult (n - 1) S = 1 ∧ monoMult (n - 2) S = 2) :
    derivGen (.vert (n - 1)) (noGen (.edge (n - 2)) τ') =
      mulGen (.vert (n - 2)) (mulGen (.edge (n - 3))
        (derivGen (.edge (n - 3)) (derivGen (.vert (n - 2))
          (derivGen (.vert (n - 1)) τ')))) := by
  let v := PathGen.vert (n - 1); let e := PathGen.edge (n - 2)
  let v' := PathGen.vert (n - 2); let e' := PathGen.edge (n - 3)
  have hne_ev : e ≠ v := by simp [e, v]
  have hspA := split_top_gen (n - 1) (by omega) (derivGen v (noGen e τ'))
  dsimp only at hspA
  rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega] at hspA
  have hterm_zero : ∀ S, (derivGen v (noGen e τ')) S ≠ 0 → v' ∈ S ∧ e' ∈ S := by
    intro S hS
    rw [derivGen_apply_eq] at hS; split_ifs at hS with hvS; · exact (hS (by simp)).elim
    rw [noGen_apply_eq] at hS; split_ifs at hS with heS; · exact (hS (by simp)).elim
    have hnz : τ' (insert v S) ≠ 0 := fun hz ↦ hS (by rw [hz, mul_zero])
    have ⟨_, _, _, hm2⟩ := hτ'_props _ hnz
    have hm2S : monoMult (n - 2) S = 2 := by
      have hv_m : v.mult (n - 2) = 0 := by simp [v, PathGen.mult]; omega
      rw [monoMult, Finset.sum_insert hvS, hv_m, ← monoMult] at hm2; omega
    have honly : ∀ g ∈ S, g.mult (n - 2) ≠ 0 → g = v' ∨ g = e' := fun g hg hgn ↦ by
      cases g with
      | vert i =>
        simp only [PathGen.mult] at hgn; split_ifs at hgn with hi
        · exact Or.inl (by simp [v', hi])
        · exact (hgn rfl).elim
      | edge i =>
        by_cases hi1 : i = n - 2
        · exfalso
          exact heS (Finset.mem_insert_of_mem (show e ∈ S by simpa [e, hi1] using hg))
        · by_cases hi2 : i + 1 = n - 2
          · exact Or.inr (by simp [e', show i = n - 3 by omega])
          · exfalso; apply hgn; simp [PathGen.mult, hi1, hi2]
    have hv'_in : v' ∈ S := by
      by_contra hnv'
      have : monoMult (n - 2) S ≤ 1 := by
        calc monoMult (n - 2) S = ∑ g ∈ S.filter (fun g ↦ g.mult (n - 2) ≠ 0),
              g.mult (n - 2) := (Finset.sum_filter_ne_zero _).symm
          _ ≤ ∑ g ∈ ({e'} : Finset PathGen), g.mult (n - 2) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.zero_le _)
              intro g hg
              rcases honly g (Finset.mem_filter.mp hg).1 (Finset.mem_filter.mp hg).2
                with rfl | rfl
              · exact absurd (Finset.mem_filter.mp hg).1 hnv'
              · simp
          _ = 1 := by simp [e', PathGen.mult, show n - 3 + 1 = n - 2 by omega,
              show n - 3 ≠ n - 2 by omega]
      omega
    have he'_in : e' ∈ S := by
      by_contra hne'
      have : monoMult (n - 2) S ≤ 1 := by
        calc monoMult (n - 2) S = ∑ g ∈ S.filter (fun g ↦ g.mult (n - 2) ≠ 0),
              g.mult (n - 2) := (Finset.sum_filter_ne_zero _).symm
          _ ≤ ∑ g ∈ ({v'} : Finset PathGen), g.mult (n - 2) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.zero_le _)
              intro g hg
              rcases honly g (Finset.mem_filter.mp hg).1 (Finset.mem_filter.mp hg).2
                with rfl | rfl
              · simp
              · exact absurd (Finset.mem_filter.mp hg).1 hne'
          _ = 1 := by simp [v', PathGen.mult]
      omega
    exact ⟨hv'_in, he'_in⟩
  have ha0 : noGen v' (noGen e' (derivGen v (noGen e τ'))) = 0 := by
    ext S; rw [zero_apply, noGen_apply_eq]; split_ifs with hv'S; · rfl
    rw [noGen_apply_eq]; split_ifs with he'S; · rfl
    by_contra hnz; exact hv'S (hterm_zero S hnz).1
  have haA : derivGen v' (noGen e' (derivGen v (noGen e τ'))) = 0 := by
    ext S; rw [zero_apply, derivGen_apply_eq]; split_ifs with hv'S; · simp
    rw [noGen_apply_eq]; split_ifs with he'S; · simp
    by_contra hnz
    have hnz' : derivGen v (noGen e τ') (insert v' S) ≠ 0 :=
      fun hz ↦ hnz (by rw [hz, mul_zero])
    exact he'S (by simpa [show v' ≠ e' by simp [v', e']] using (hterm_zero _ hnz').2)
  have haC : noGen v' (derivGen e' (derivGen v (noGen e τ'))) = 0 := by
    ext S; rw [zero_apply, noGen_apply_eq]; split_ifs with hv'S; · rfl
    rw [derivGen_apply_eq]; split_ifs with he'S; · rfl
    by_contra hnz
    have hnz' : derivGen v (noGen e τ') (insert e' S) ≠ 0 :=
      fun hz ↦ hnz (by rw [hz, mul_zero])
    exact hv'S (by simpa [show v' ≠ e' by simp [v', e']] using (hterm_zero _ hnz').1)
  rw [ha0, haA, haC, map_zero, map_zero, zero_add, zero_add, zero_add] at hspA
  rw [hspA]
  have hno : noGen e τ' = τ' - mulGen e (derivGen e τ') :=
    eq_sub_of_add_eq (noGen_add_mulGen_derivGen e τ')
  have hzero_ve : derivGen v (derivGen e τ') = 0 := by
    ext T; rw [zero_apply, derivGen_apply_eq]; split_ifs with hvT; · simp
    rw [derivGen_apply_eq]; split_ifs with heT; · simp
    by_contra hnz
    have hnz' : τ' (insert e (insert v T)) ≠ 0 := fun hz ↦ hnz (by rw [hz, mul_zero, mul_zero])
    have hm1 := (hτ'_props _ hnz').2.2.1
    rw [monoMult, Finset.sum_insert heT,
      Finset.sum_insert (by simp [hvT])] at hm1
    simp [v, e, PathGen.mult, show n - 2 + 1 = n - 1 by omega,
      show n - 2 ≠ n - 1 by omega] at hm1
  have hdv : derivGen v (noGen e τ') = derivGen v τ' := by
    rw [hno, map_sub, derivGen_mulGen_of_ne hne_ev.symm, hzero_ve, map_zero, neg_zero, sub_zero]
  rw [hdv]

/-- Helper for Lemma 3.8 (`n ≥ 3`): `noGen v (∂_e τ') = v' ∧ ξ + e' ∧ ξ''`. -/
private lemma opD_tau_split_three_C {n p : ℕ} (hn3 : 3 ≤ n) {τ' : ExtAlg k}
    (hτ'_props : ∀ S, τ' S ≠ 0 →
      monoInPath n S ∧ S.card = p + 1 ∧ monoMult (n - 1) S = 1 ∧ monoMult (n - 2) S = 2) :
    noGen (.vert (n - 1)) (derivGen (.edge (n - 2)) τ') =
      mulGen (.vert (n - 2)) (derivGen (.vert (n - 2)) (derivGen (.edge (n - 2)) τ')) +
      mulGen (.edge (n - 3)) (derivGen (.edge (n - 3)) (derivGen (.edge (n - 2)) τ')) := by
  let v := PathGen.vert (n - 1); let e := PathGen.edge (n - 2)
  let v' := PathGen.vert (n - 2); let e' := PathGen.edge (n - 3)
  let ξ := derivGen v' (derivGen e τ')
  let ξ'' := derivGen e' (derivGen e τ')
  have hne_ev : e ≠ v := by simp [e, v]
  have hspC := split_top_gen (n - 1) (by omega) (noGen v (derivGen e τ'))
  dsimp only at hspC
  rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega] at hspC
  have hterm_xor : ∀ S, (noGen v (derivGen e τ')) S ≠ 0 →
      (v' ∈ S ∧ e' ∉ S) ∨ (v' ∉ S ∧ e' ∈ S) := by
    intro S hS
    rw [noGen_apply_eq] at hS; split_ifs at hS with hvS; · exact (hS (by simp)).elim
    rw [derivGen_apply_eq] at hS; split_ifs at hS with heS; · exact (hS (by simp)).elim
    have hnz : τ' (insert e S) ≠ 0 := fun hz ↦ hS (by rw [hz, mul_zero])
    have ⟨_, _, _, hm2⟩ := hτ'_props _ hnz
    have hm2S : monoMult (n - 2) S = 1 := by
      have he_m : e.mult (n - 2) = 1 := by simp [e, PathGen.mult]
      rw [monoMult, Finset.sum_insert heS, he_m, ← monoMult] at hm2; omega
    have honly : ∀ g ∈ S, g.mult (n - 2) ≠ 0 → g = v' ∨ g = e' := fun g hg hgn ↦ by
      cases g with
      | vert i =>
        simp only [PathGen.mult] at hgn; split_ifs at hgn with hi
        · exact Or.inl (by simp [v', hi])
        · exact (hgn rfl).elim
      | edge i =>
        by_cases hi1 : i = n - 2
        · exfalso; exact heS (by simpa [e, hi1] using hg)
        · by_cases hi2 : i + 1 = n - 2
          · exact Or.inr (by simp [e', show i = n - 3 by omega])
          · exfalso; apply hgn; simp [PathGen.mult, hi1, hi2]
    by_cases hv'S : v' ∈ S
    · left; refine ⟨hv'S, fun he'S ↦ ?_⟩
      have h2 : 2 ≤ monoMult (n - 2) S := by
        have hne' : v' ≠ e' := by simp [v', e']
        calc 2 = ∑ g ∈ ({v', e'} : Finset PathGen), g.mult (n - 2) := by
              simp [v', e', hne', PathGen.mult, show n - 3 + 1 = n - 2 by omega,
                show n - 3 ≠ n - 2 by omega]
          _ ≤ monoMult (n - 2) S := Finset.sum_le_sum_of_subset_of_nonneg
              (by intro g hg; rcases Finset.mem_insert.mp hg with rfl | h
                  · exact hv'S
                  · exact Finset.mem_singleton.mp h ▸ he'S)
              (fun _ _ _ ↦ Nat.zero_le _)
      omega
    · right; refine ⟨hv'S, ?_⟩
      have hm := mem_monoSupp_iff_pos_mult.mpr (by omega : 0 < monoMult (n - 2) S)
      obtain ⟨g, hg, hgv⟩ := Finset.mem_biUnion.mp hm
      have hgn : g.mult (n - 2) ≠ 0 := by
        cases g with
        | vert i => simp [PathGen.verts] at hgv; simp [PathGen.mult, hgv]
        | edge i =>
          simp only [PathGen.verts, Finset.mem_insert, Finset.mem_singleton] at hgv
          rcases hgv with h | h <;> simp [PathGen.mult, h]
      rcases honly g hg hgn with rfl | rfl
      · exact absurd hg hv'S
      · exact hg
  have hc0 : noGen v' (noGen e' (noGen v (derivGen e τ'))) = 0 := by
    ext S; rw [zero_apply, noGen_apply_eq]; split_ifs with hv'S; · rfl
    rw [noGen_apply_eq]; split_ifs with he'S; · rfl
    by_contra hnz
    rcases hterm_xor S hnz with ⟨h, _⟩ | ⟨_, h⟩
    · exact hv'S h
    · exact he'S h
  have hcB : derivGen e' (derivGen v' (noGen v (derivGen e τ'))) = 0 := by
    ext S; rw [zero_apply, derivGen_apply_eq]; split_ifs with he'S; · simp
    rw [derivGen_apply_eq]; split_ifs with hv'S; · simp
    by_contra hnz
    have hnz' : noGen v (derivGen e τ') (insert v' (insert e' S)) ≠ 0 :=
      fun hz ↦ hnz (by rw [hz, mul_zero, mul_zero])
    rcases hterm_xor _ hnz' with ⟨_, h⟩ | ⟨h, _⟩
    · exact h (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    · exact h (Finset.mem_insert_self _ _)
  rw [hc0, zero_add, hcB, map_zero, map_zero, add_zero] at hspC
  have hno_v : noGen v (derivGen e τ') = derivGen e τ' := by
    ext S; rw [noGen_apply_eq]; split_ifs with hvS; swap; · rfl
    symm; rw [derivGen_apply_eq]; split_ifs with heS; · rfl
    have hnz_eq : τ' (insert e S) = 0 := by
      by_contra hnz
      have hm1 := (hτ'_props _ hnz).2.2.1
      rw [monoMult, Finset.sum_insert heS, ← Finset.add_sum_erase _ _ hvS] at hm1
      simp [v, e, PathGen.mult, show n - 2 + 1 = n - 1 by omega,
        show n - 2 ≠ n - 1 by omega] at hm1
    rw [hnz_eq, mul_zero]
  rw [hspC, hno_v]
  have h1e : derivGen v' (noGen e' (derivGen e τ')) = ξ := by
    ext S; rw [derivGen_apply_eq, derivGen_apply_eq]; split_ifs with hv'S; · rfl
    rw [noGen_apply_eq]; split_ifs with he'S
    · symm; rw [derivGen_apply_eq]; split_ifs with heS; · simp
      by_contra hnz
      have hnz' : τ' (insert e (insert v' S)) ≠ 0 := fun hz ↦ hnz (by rw [hz, mul_zero, mul_zero])
      have hm2 := (hτ'_props _ hnz').2.2.2
      have hsub : ({e, v', e'} : Finset PathGen) ⊆ insert e (insert v' S) := by
        intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_of_mem he'S
      have h2 : 3 ≤ monoMult (n - 2) (insert e (insert v' S)) := by
        calc 3 = ∑ g ∈ ({e, v', e'} : Finset PathGen), g.mult (n - 2) := by
              have hne1 : e ≠ v' := by simp [e, v']
              have hne2 : e ≠ e' := by simp [e, e']; omega
              have hne3 : v' ≠ e' := by simp [v', e']
              simp [hne1, hne2, hne3, e, v', e', PathGen.mult,
                show n - 3 + 1 = n - 2 by omega, show n - 3 ≠ n - 2 by omega]
          _ ≤ monoMult (n - 2) (insert e (insert v' S)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _)
      omega
    · rfl
  have h2e : noGen v' (derivGen e' (derivGen e τ')) = ξ'' := by
    ext S; rw [noGen_apply_eq]; split_ifs with hv'S; swap; · rfl
    symm; rw [derivGen_apply_eq]; split_ifs with he'S; · simp
    rw [derivGen_apply_eq]; split_ifs with heS; · simp
    by_contra hnz
    have hnz' : τ' (insert e (insert e' S)) ≠ 0 := fun hz ↦ hnz (by rw [hz, mul_zero, mul_zero])
    have hm2 := (hτ'_props _ hnz').2.2.2
    have hsub : ({e, v', e'} : Finset PathGen) ⊆ insert e (insert e' S) := by
      intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv'S)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have h2 : 3 ≤ monoMult (n - 2) (insert e (insert e' S)) := by
      calc 3 = ∑ g ∈ ({e, v', e'} : Finset PathGen), g.mult (n - 2) := by
            have hne1 : e ≠ v' := by simp [e, v']
            have hne2 : e ≠ e' := by simp [e, e']; omega
            have hne3 : v' ≠ e' := by simp [v', e']
            simp [hne1, hne2, hne3, e, v', e', PathGen.mult,
              show n - 3 + 1 = n - 2 by omega, show n - 3 ≠ n - 2 by omega]
        _ ≤ monoMult (n - 2) (insert e (insert e' S)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _)
    omega
  rw [h1e, h2e]

/-- Helper for Lemma 3.8 (`n ≥ 3`): decomposes `τ'` into
`e v' ξ + v v' e' ξ' + e e' ξ''`. -/
private lemma opD_tau_split_three {n p : ℕ} (hn3 : 3 ≤ n) {τ' : ExtAlg k}
    (hτ'_props : ∀ S, τ' S ≠ 0 →
      monoInPath n S ∧ S.card = p + 1 ∧ monoMult (n - 1) S = 1 ∧ monoMult (n - 2) S = 2) :
    τ' = mulGen (.edge (n - 2)) (mulGen (.vert (n - 2))
            (derivGen (.vert (n - 2)) (derivGen (.edge (n - 2)) τ'))) +
      mulGen (.vert (n - 1)) (mulGen (.vert (n - 2)) (mulGen (.edge (n - 3))
            (derivGen (.edge (n - 3)) (derivGen (.vert (n - 2))
              (derivGen (.vert (n - 1)) τ'))))) +
      mulGen (.edge (n - 2)) (mulGen (.edge (n - 3))
            (derivGen (.edge (n - 3)) (derivGen (.edge (n - 2)) τ'))) := by
  let v := PathGen.vert (n - 1); let e := PathGen.edge (n - 2)
  have hne_ev : e ≠ v := by simp [e, v]
  have h1 := split_top_gen n (by omega) τ'
  dsimp only at h1
  have h0 : noGen v (noGen e τ') = 0 := by
    ext S; rw [zero_apply, noGen_apply_eq]; split_ifs with hvS; · rfl
    rw [noGen_apply_eq]; split_ifs with heS; · rfl
    by_contra hnz
    have ⟨hin, _, hm1, _⟩ := hτ'_props S hnz
    have hm : n - 1 ∈ monoSupp S := mem_monoSupp_iff_pos_mult.mpr (by omega)
    obtain ⟨g, hg, hgv⟩ := Finset.mem_biUnion.mp hm
    have hgp := hin g hg
    cases g with
    | vert i =>
      simp only [PathGen.verts, Finset.mem_singleton] at hgv
      exact hvS (by simpa [v, hgv] using hg)
    | edge i =>
      simp [PathGen.verts] at hgv; simp [PathGen.inPath] at hgp
      have hi : i = n - 2 := by omega
      exact heS (by simpa [e, hi] using hg)
  have hB0 : derivGen e (derivGen v τ') = 0 := by
    ext S; rw [zero_apply, derivGen_apply_eq]; split_ifs with heS; · simp
    rw [derivGen_apply_eq]; split_ifs with hvS; · simp
    by_contra hnz
    have hnz' : τ' (insert v (insert e S)) ≠ 0 := fun hz ↦ hnz (by rw [hz, mul_zero, mul_zero])
    have hm1 := (hτ'_props _ hnz').2.2.1
    rw [monoMult, Finset.sum_insert (by simp [hvS] : v ∉ insert e S),
      Finset.sum_insert heS] at hm1
    simp [v, e, PathGen.mult, show n - 2 + 1 = n - 1 by omega,
      show n - 2 ≠ n - 1 by omega] at hm1
  rw [h0, zero_add, hB0, map_zero, map_zero, add_zero,
    opD_tau_split_three_A k hn3 hτ'_props,
    opD_tau_split_three_C k hn3 hτ'_props, map_add] at h1
  exact h1.trans (by abel)

/-- Helper for Lemma 3.8 (`n ≥ 3`): support and degree bounds for `ξ`, `ξ'`, and `ξ''`. -/
private lemma opD_extract_bounds {n p : ℕ} (hn3 : 3 ≤ n) {τ' : ExtAlg k}
    (hτ'_props : ∀ S, τ' S ≠ 0 →
      monoInPath n S ∧ S.card = p + 1 ∧ monoMult (n - 1) S = 1 ∧ monoMult (n - 2) S = 2) :
    let v := PathGen.vert (n - 1); let e := PathGen.edge (n - 2)
    let v' := PathGen.vert (n - 2); let e' := PathGen.edge (n - 3)
    (∀ S, derivGen v' (derivGen e τ') S ≠ 0 → monoInPath (n - 2) S ∧ S.card = p - 1) ∧
    (∀ S, derivGen e' (derivGen v' (derivGen v τ')) S ≠ 0 →
      monoInPath (n - 2) S ∧ S.card + 2 = p) ∧
    (∀ S, derivGen e' (derivGen e τ') S ≠ 0 → monoInPath (n - 2) S) := by
  intro v e v' e'
  have hlt_cut : ∀ {S : Finset PathGen}, monoInPath n S →
      monoMult (n - 1) S = 0 → monoMult (n - 2) S = 0 → monoInPath (n - 2) S :=
    fun hin hm1 hm2 g hg ↦ by
      have hv_lt : ∀ x ∈ g.verts, x < n - 2 := fun x hx ↦ by
        have hlt := Finset.mem_range.mp
          (monoSupp_subset_range hin (Finset.mem_biUnion.mpr ⟨g, hg, hx⟩))
        have hx1 : x ≠ n - 1 := fun he ↦ by
          have := mem_monoSupp_iff_pos_mult.mp (Finset.mem_biUnion.mpr ⟨g, hg, he ▸ hx⟩)
          omega
        have hx2 : x ≠ n - 2 := fun he ↦ by
          have := mem_monoSupp_iff_pos_mult.mp (Finset.mem_biUnion.mpr ⟨g, hg, he ▸ hx⟩)
          omega
        omega
      cases g with
      | vert i => exact hv_lt i (by simp [PathGen.verts])
      | edge i => exact hv_lt (i + 1) (by simp [PathGen.verts])
  refine ⟨fun S hS ↦ ?_, fun S hS ↦ ?_, fun S hS ↦ ?_⟩
  · rw [derivGen_apply_eq] at hS; split_ifs at hS with hv'S; · exact (hS (by simp)).elim
    rw [derivGen_apply_eq] at hS; split_ifs at hS with heS; · exact (hS (by simp)).elim
    have hnz : τ' (insert e (insert v' S)) ≠ 0 := fun hz ↦ hS (by rw [hz, mul_zero, mul_zero])
    have ⟨hin, hc, hm1, hm2⟩ := hτ'_props _ hnz
    refine ⟨hlt_cut (fun g hg ↦ hin g (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hg)))
      ?_ ?_, ?_⟩
    · have he_m : e.mult (n - 1) = 1 := by simp [e, PathGen.mult]; split_ifs <;> omega
      have hv'_m : v'.mult (n - 1) = 0 := by simp [v', PathGen.mult]; omega
      rw [monoMult, Finset.sum_insert heS, Finset.sum_insert (by simp [hv'S]),
        he_m, hv'_m, ← monoMult] at hm1; omega
    · have he_m : e.mult (n - 2) = 1 := by simp [e, PathGen.mult]
      have hv'_m : v'.mult (n - 2) = 1 := by simp [v', PathGen.mult]
      rw [monoMult, Finset.sum_insert heS, Finset.sum_insert (by simp [hv'S]),
        he_m, hv'_m, ← monoMult] at hm2; omega
    · rw [Finset.card_insert_of_notMem heS, Finset.card_insert_of_notMem hv'S] at hc; omega
  · rw [derivGen_apply_eq] at hS; split_ifs at hS with he'S; · exact (hS (by simp)).elim
    rw [derivGen_apply_eq] at hS; split_ifs at hS with hv'S; · exact (hS (by simp)).elim
    rw [derivGen_apply_eq] at hS; split_ifs at hS with hvS; · exact (hS (by simp)).elim
    have hnz : τ' (insert v (insert v' (insert e' S))) ≠ 0 :=
      fun hz ↦ hS (by rw [hz, mul_zero, mul_zero, mul_zero])
    have ⟨hin, hc, hm1, hm2⟩ := hτ'_props _ hnz
    refine ⟨hlt_cut (fun g hg ↦ hin g (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hg)))) ?_ ?_, ?_⟩
    · have hv_m : v.mult (n - 1) = 1 := by simp [v, PathGen.mult]
      have hv'_m : v'.mult (n - 1) = 0 := by simp [v', PathGen.mult]; omega
      have he'_m : e'.mult (n - 1) = 0 := by simp [e', PathGen.mult]; omega
      rw [monoMult, Finset.sum_insert hvS, Finset.sum_insert hv'S, Finset.sum_insert he'S,
        hv_m, hv'_m, he'_m, ← monoMult] at hm1; omega
    · have hv_m : v.mult (n - 2) = 0 := by simp [v, PathGen.mult]; omega
      have hv'_m : v'.mult (n - 2) = 1 := by simp [v', PathGen.mult]
      have he'_m : e'.mult (n - 2) = 1 := by simp [e', PathGen.mult]; split_ifs <;> omega
      rw [monoMult, Finset.sum_insert hvS, Finset.sum_insert hv'S, Finset.sum_insert he'S,
        hv_m, hv'_m, he'_m, ← monoMult] at hm2; omega
    · rw [Finset.card_insert_of_notMem hvS, Finset.card_insert_of_notMem hv'S,
        Finset.card_insert_of_notMem he'S] at hc; omega
  · rw [derivGen_apply_eq] at hS; split_ifs at hS with he'S; · exact (hS (by simp)).elim
    rw [derivGen_apply_eq] at hS; split_ifs at hS with heS; · exact (hS (by simp)).elim
    have hnz : τ' (insert e (insert e' S)) ≠ 0 := fun hz ↦ hS (by rw [hz, mul_zero, mul_zero])
    have ⟨hin, _, hm1, hm2⟩ := hτ'_props _ hnz
    refine hlt_cut (fun g hg ↦ hin g (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hg))) ?_ ?_
    · have he_m : e.mult (n - 1) = 1 := by simp [e, PathGen.mult]; split_ifs <;> omega
      have he'_m : e'.mult (n - 1) = 0 := by simp [e', PathGen.mult]; omega
      rw [monoMult, Finset.sum_insert heS, Finset.sum_insert he'S,
        he_m, he'_m, ← monoMult] at hm1; omega
    · have he_m : e.mult (n - 2) = 1 := by simp [e, PathGen.mult]
      have he'_m : e'.mult (n - 2) = 1 := by simp [e', PathGen.mult]; split_ifs <;> omega
      rw [monoMult, Finset.sum_insert heS, Finset.sum_insert he'S,
        he_m, he'_m, ← monoMult] at hm2; omega

/-- Helper for Lemma 3.8 (`n ≥ 3`): extracts `Q (ξ + v'' ξ') = ω` from `Q τ' = e v' ω`. -/
private lemma opD_extract_wit {n p : ℕ} (hn3 : 3 ≤ n) {ω : PathE k (n - 2) p} {τ' : ExtAlg k}
    (hQτ' : Q τ' = mulGen (.edge (n - 2)) (mulGen (.vert (n - 2)) ω.val))
    (hτ'_props : ∀ S, τ' S ≠ 0 →
      monoInPath n S ∧ S.card = p + 1 ∧ monoMult (n - 1) S = 1 ∧ monoMult (n - 2) S = 2) :
    match p with
    | 0 => ω.val = 0
    | q + 1 => ∃ η : PathE k (n - 2) q, Q η.val = ω.val := by
  let v := PathGen.vert (n - 1); let e := PathGen.edge (n - 2)
  let v' := PathGen.vert (n - 2); let e' := PathGen.edge (n - 3)
  let v'' := PathGen.vert (n - 3)
  let ξ := derivGen v' (derivGen e τ')
  let ξ' := derivGen e' (derivGen v' (derivGen v τ'))
  let ξ'' := derivGen e' (derivGen e τ')
  have hb := opD_extract_bounds k hn3 hτ'_props
  have hξ_in : ∀ S, ξ S ≠ 0 → monoInPath (n - 2) S := fun S hS ↦ (hb.1 S hS).1
  have hξ_deg : ∀ S, ξ S ≠ 0 → S.card = p - 1 := fun S hS ↦ (hb.1 S hS).2
  have hξ'_in : ∀ S, ξ' S ≠ 0 → monoInPath (n - 2) S := fun S hS ↦ (hb.2.1 S hS).1
  have hξ'_deg : ∀ S, ξ' S ≠ 0 → S.card + 2 = p := fun S hS ↦ (hb.2.1 S hS).2
  have hξ''_in : ∀ S, ξ'' S ≠ 0 → monoInPath (n - 2) S := hb.2.2
  have hτ'_eq := opD_tau_split_three k hn3 hτ'_props
  have hQ_rhs : Q τ' =
      mulGen e (mulGen v' (Q ξ + mulGen v'' ξ'')) +
      mulGen v (mulGen v' (mulGen e' (-Q ξ' - ξ''))) +
      mulGen e (mulGen e' (Q ξ'')) := by
    rw [hτ'_eq, map_add, map_add, Q_mulGen_D (n - 2) ξ,
      Q_mulGen_vert, Q_mulGen_vert, Q_mulGen_edge_eq (n - 3) ξ',
      Q_mulGen_edge_eq (n - 2) (mulGen e' ξ''), Q_mulGen_edge_eq (n - 3) ξ'',
      show n - 2 + 1 = n - 1 by omega, show n - 3 + 1 = n - 2 by omega]
    simp only [map_add, map_sub, map_neg, mulGen_mulGen_self, neg_zero, zero_sub]
    dsimp only [v, v', e, e', v'']
    abel
  rw [hQ_rhs] at hQτ'
  have hno_p : ∀ {γ : ExtAlg k}, (∀ S, γ S ≠ 0 → monoInPath (n - 2) S) →
      noGen v γ = γ ∧ noGen e γ = γ ∧ noGen v' γ = γ ∧ noGen e' γ = γ := fun h ↦
    ⟨noGen_eq_self_of_not_inPath (by simp [v, PathGen.inPath]; omega) h,
     noGen_eq_self_of_not_inPath (by simp [e, PathGen.inPath]) h,
     noGen_eq_self_of_not_inPath (by simp [v', PathGen.inPath]) h,
     noGen_eq_self_of_not_inPath (by simp [e', PathGen.inPath]; omega) h⟩
  have hne_ve : v ≠ e := by simp [v, e]
  have hne_vv' : v ≠ v' := by simp [v, v']; omega
  have hne_ve' : v ≠ e' := by simp [v, e']
  have hne_ev' : e ≠ v' := by simp [e, v']
  have hne_ee' : e ≠ e' := by simp [e, e']; omega
  have hne_v'e' : v' ≠ e' := by simp [v', e']
  have hQξ_no := hno_p (Q_preserves_inPath hξ_in)
  have hQξ'_no := hno_p (Q_preserves_inPath hξ'_in)
  have hQξ''_no := hno_p (Q_preserves_inPath hξ''_in)
  have hξ''_no := hno_p hξ''_in
  have hω_no := hno_p (fun S hS ↦ (ω.property S hS).1)
  have hξ''_eq : ξ'' = -Q ξ' := by
    have hproj := congrArg (fun x ↦ derivGen e' (derivGen v' (derivGen v x))) hQτ'
    have hL1 : derivGen e' (derivGen v' (derivGen v
        (mulGen e (mulGen v' (Q ξ + mulGen v'' ξ''))))) = 0 := by
      rw [derivGen_mulGen_of_ne hne_ve, map_neg, derivGen_mulGen_of_ne hne_vv',
        map_neg, map_neg, derivGen_of_noGen v _ (by
          rw [map_add]; simp [hQξ_no.1, noGen_mulGen_of_ne
            (show v ≠ v'' by simp [v, v'']; omega), hξ''_no.1])]
      simp
    have hL2 : derivGen e' (derivGen v' (derivGen v
        (mulGen v (mulGen v' (mulGen e' (-Q ξ' - ξ'')))))) = -Q ξ' - ξ'' := by
      rw [derivGen_mulGen_of_noGen v _ (by
          rw [noGen_mulGen_of_ne hne_vv', noGen_mulGen_of_ne hne_ve',
            map_sub, map_neg, hQξ'_no.1, hξ''_no.1]),
        derivGen_mulGen_of_noGen v' _ (by
          rw [noGen_mulGen_of_ne hne_v'e', map_sub, map_neg, hQξ'_no.2.2.1, hξ''_no.2.2.1]),
        derivGen_mulGen_of_noGen e' _ (by
          rw [map_sub, map_neg, hQξ'_no.2.2.2, hξ''_no.2.2.2])]
    have hL3 : derivGen e' (derivGen v' (derivGen v (mulGen e (mulGen e' (Q ξ''))))) = 0 := by
      rw [derivGen_mulGen_of_ne hne_ve, map_neg, derivGen_mulGen_of_ne hne_ve',
        map_neg, map_neg, derivGen_of_noGen v _ hQξ''_no.1]
      simp
    have hR0 : derivGen e' (derivGen v' (derivGen v (mulGen e (mulGen v' ω.val)))) = 0 := by
      rw [derivGen_mulGen_of_ne hne_ve, map_neg, derivGen_mulGen_of_ne hne_vv',
        map_neg, map_neg, derivGen_of_noGen v _ hω_no.1]
      simp
    rw [map_add, map_add, map_add, map_add, map_add, map_add,
      hL1, hL2, hL3, hR0, zero_add, add_zero] at hproj
    exact (eq_of_sub_eq_zero hproj).symm
  have hQξ_eq : Q ξ + mulGen v'' ξ'' = ω.val := by
    have hproj := congrArg (fun x ↦ derivGen v' (derivGen e x)) hQτ'
    have hsum_no_e : noGen e (Q ξ + mulGen v'' ξ'') = Q ξ + mulGen v'' ξ'' := by
      rw [map_add, hQξ_no.2.1, noGen_mulGen_of_ne (by simp [e, v'']), hξ''_no.2.1]
    have hsum_no_v' : noGen v' (Q ξ + mulGen v'' ξ'') = Q ξ + mulGen v'' ξ'' := by
      rw [map_add, hQξ_no.2.2.1, noGen_mulGen_of_ne (by simp [v', v'']; omega), hξ''_no.2.2.1]
    have hL1 : derivGen v' (derivGen e (mulGen e (mulGen v' (Q ξ + mulGen v'' ξ'')))) =
        Q ξ + mulGen v'' ξ'' := by
      rw [derivGen_mulGen_of_noGen e _ (by rw [noGen_mulGen_of_ne hne_ev', hsum_no_e]),
        derivGen_mulGen_of_noGen v' _ hsum_no_v']
    have hL2 : derivGen v' (derivGen e
        (mulGen v (mulGen v' (mulGen e' (-Q ξ' - ξ''))))) = 0 := by
      rw [derivGen_mulGen_of_ne hne_ve.symm, map_neg, derivGen_mulGen_of_ne hne_ev',
        map_neg, map_neg, derivGen_mulGen_of_ne hne_ee',
        derivGen_of_noGen e _ (by rw [map_sub, map_neg, hQξ'_no.2.1, hξ''_no.2.1])]
      simp
    have hL3 : derivGen v' (derivGen e (mulGen e (mulGen e' (Q ξ'')))) = 0 := by
      rw [derivGen_mulGen_of_noGen e _ (by rw [noGen_mulGen_of_ne hne_ee', hQξ''_no.2.1]),
        derivGen_mulGen_of_ne hne_v'e', derivGen_of_noGen v' _ hQξ''_no.2.2.1]
      simp
    have hR0 : derivGen v' (derivGen e (mulGen e (mulGen v' ω.val))) = ω.val := by
      rw [derivGen_mulGen_of_noGen e _ (by rw [noGen_mulGen_of_ne hne_ev', hω_no.2.1]),
        derivGen_mulGen_of_noGen v' _ hω_no.2.2.1]
    rw [map_add (derivGen e), map_add (derivGen e),
      map_add (derivGen v'), map_add (derivGen v'),
      hL1, hL2, hL3, hR0, add_zero, add_zero] at hproj
    exact hproj
  have hQ_wit : Q (ξ + mulGen v'' ξ') = ω.val := by
    rw [map_add, Q_mulGen_vert, ← map_neg, ← hξ''_eq]
    exact hQξ_eq
  cases p with
  | zero =>
    ext T; by_cases hT : T.card = 0
    · rw [← hQ_wit]; exact Q_apply_card_zero _ hT
    · by_contra hne0; exact hT (ω.property T hne0).2.2
  | succ r =>
    refine ⟨⟨projSupp (Finset.range (n - 2)) (ξ + mulGen v'' ξ'), fun T hT ↦ ?_⟩, ?_⟩
    · rw [projSupp, projPred_apply] at hT; split_ifs at hT with hs
      · by_cases h0 : ξ T = 0
        · have hnz : (mulGen v'' ξ') T ≠ 0 := fun hz ↦ hT (by rw [add_apply, h0, hz, add_zero])
          refine ⟨mulGen_preserves_inPath
            (show v''.inPath (n - 2) by dsimp [v'', PathGen.inPath]; omega) hξ'_in T hnz, hs, ?_⟩
          rw [extAlg_eq_sum_support ξ', map_sum, extAlg_sum_apply] at hnz
          obtain ⟨S, hS, hS_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
          rw [map_smul, mulGen_mono] at hS_nz
          split_ifs at hS_nz with hv''S; · simp at hS_nz
          simp only [smul_apply, smul_eq_mul, mono, Finsupp.single_apply] at hS_nz
          split_ifs at hS_nz with heq; swap; · simp at hS_nz
          subst heq
          have hd := hξ'_deg S (Finsupp.mem_support_iff.mp hS)
          rw [Finset.card_insert_of_notMem hv''S]; omega
        · exact ⟨hξ_in T h0, hs, by simpa using hξ_deg T h0⟩
      · exact (hT rfl).elim
    · rw [Q_projSupp, hQ_wit]
      exact (projPred_eq_self_iff _ _).mpr fun S hS ↦ (ω.property S hS).2.1

/-- Lemma 3.8: `D_n ∘ I_{n-1}` is injective for all `n ≥ 2` and `p : ℕ`. -/
theorem opD_injective (n : ℕ) (hn : 2 ≤ n) (p : ℕ) :
    Function.Injective (opD k n hn p) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hu
  obtain ⟨⟨ω, hω⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  have hQω : Q ω.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hω)
  rw [LinearMap.mem_ker] at hu
  change opD k n hn p (mkHSub k ω hQω) = 0 at hu
  rw [opD_mkHSub, mkHSub_eq_zero_iff] at hu
  obtain ⟨τ, hτ⟩ := hu
  let τ' := projMult (n - 1) 1 (projMult (n - 2) 2 τ.val)
  have hQτ' : Q τ' = mulGen (.edge (n - 2)) (mulGen (.vert (n - 2)) ω.val) := by
    rw [Q_projMult, Q_projMult, hτ]
    have h1 : projMult (n - 2) 2 (mulGen (.edge (n - 2)) (mulGen (.vert (n - 2)) ω.val)) =
        mulGen (.edge (n - 2)) (mulGen (.vert (n - 2)) ω.val) :=
      (projPred_eq_self_iff _ _).mpr fun S hS ↦ (opD_mult_ev k hn ω hS).2
    have h2 : projMult (n - 1) 1 (mulGen (.edge (n - 2)) (mulGen (.vert (n - 2)) ω.val)) =
        mulGen (.edge (n - 2)) (mulGen (.vert (n - 2)) ω.val) :=
      (projPred_eq_self_iff _ _).mpr fun S hS ↦ (opD_mult_ev k hn ω hS).1
    rw [h1, h2]
  have hτ'_props : ∀ S, τ' S ≠ 0 →
      monoInPath n S ∧ S.card = p + 1 ∧ monoMult (n - 1) S = 1 ∧ monoMult (n - 2) S = 2 := by
    intro S hS
    dsimp only [τ', projMult] at hS
    rw [projPred_apply] at hS; split_ifs at hS with h1; swap; · exact (hS rfl).elim
    rw [projPred_apply] at hS; split_ifs at hS with h2; swap; · exact (hS rfl).elim
    exact ⟨(τ.property S hS).1, (τ.property S hS).2.2, h1, h2⟩
  change mkHSub k ω hQω = 0; rw [mkHSub_eq_zero_iff]
  by_cases hn2 : n = 2
  · subst hn2
    let e := PathGen.edge 0; let v' := PathGen.vert 0
    let ξ := derivGen v' (derivGen e τ')
    have hτ'_eq := opD_tau_split_two k hτ'_props
    have hξ_in : ∀ S, ξ S ≠ 0 → monoInPath 0 S := fun S hS ↦ by
      rw [derivGen_apply_eq] at hS; split_ifs at hS with hv'S; · exact (hS (by simp)).elim
      rw [derivGen_apply_eq] at hS; split_ifs at hS with heS; · exact (hS (by simp)).elim
      have hnz : τ' (insert e (insert v' S)) ≠ 0 := fun hz ↦ hS (by rw [hz, mul_zero, mul_zero])
      have ⟨hin, _, hm1, hm2⟩ := hτ'_props _ hnz
      have h1 : monoMult 1 S = 0 := by
        change monoMult 1 _ = 1 at hm1
        have he_m : e.mult 1 = 1 := by simp [e, PathGen.mult]
        have hv'_m : v'.mult 1 = 0 := by simp [v', PathGen.mult]
        rw [monoMult, Finset.sum_insert heS, Finset.sum_insert (by simp [hv'S]),
          he_m, hv'_m, ← monoMult] at hm1; omega
      have h2 : monoMult 0 S = 0 := by
        change monoMult 0 _ = 2 at hm2
        have he_m : e.mult 0 = 1 := by simp [e, PathGen.mult]
        have hv'_m : v'.mult 0 = 1 := by simp [v', PathGen.mult]
        rw [monoMult, Finset.sum_insert heS, Finset.sum_insert (by simp [hv'S]),
          he_m, hv'_m, ← monoMult] at hm2; omega
      intro g hg
      have hlt : ∀ x ∈ g.verts, x < 0 := fun x hx ↦ by
        have hlt2 := Finset.mem_range.mp
          (monoSupp_subset_range hin (Finset.mem_biUnion.mpr ⟨g,
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hg), hx⟩))
        have hx1 : x ≠ 1 := fun he ↦ by
          have := mem_monoSupp_iff_pos_mult.mp (Finset.mem_biUnion.mpr ⟨g, hg, he ▸ hx⟩)
          omega
        have hx0 : x ≠ 0 := fun he ↦ by
          have := mem_monoSupp_iff_pos_mult.mp (Finset.mem_biUnion.mpr ⟨g, hg, he ▸ hx⟩)
          omega
        omega
      cases g with
      | vert i => exact absurd (hlt i (by simp [PathGen.verts])) (Nat.not_lt_zero _)
      | edge i => exact absurd (hlt (i + 1) (by simp [PathGen.verts])) (Nat.not_lt_zero _)
    have hξ_deg : ∀ S, ξ S ≠ 0 → S.card = p - 1 := fun S hS ↦ by
      rw [derivGen_apply_eq] at hS; split_ifs at hS with hv'S; · exact (hS (by simp)).elim
      rw [derivGen_apply_eq] at hS; split_ifs at hS with heS; · exact (hS (by simp)).elim
      have hc := (hτ'_props _ (fun hz ↦ hS (by rw [hz, mul_zero, mul_zero]))).2.1
      rw [Finset.card_insert_of_notMem heS, Finset.card_insert_of_notMem hv'S] at hc; omega
    have hQξ : Q ξ = ω.val := by
      rw [hτ'_eq, Q_mulGen_D 0 ξ] at hQτ'
      have h := congrArg (fun x ↦ derivGen v' (derivGen e x)) hQτ'
      have hne_ev : e ≠ v' := by simp [e, v']
      have hv'_ξ := noGen_eq_self_of_not_inPath (g := v') (by simp [v', PathGen.inPath])
        (Q_preserves_inPath hξ_in)
      have he_ξ := noGen_eq_self_of_not_inPath (g := e) (by simp [e, PathGen.inPath])
        (Q_preserves_inPath hξ_in)
      have hv'_ω := noGen_eq_self_of_not_inPath (g := v') (by simp [v', PathGen.inPath])
        (fun S hS ↦ (ω.property S hS).1)
      have he_ω := noGen_eq_self_of_not_inPath (g := e) (by simp [e, PathGen.inPath])
        (fun S hS ↦ (ω.property S hS).1)
      rwa [derivGen_mulGen_of_noGen e (mulGen v' (Q ξ))
            (by rw [noGen_mulGen_of_ne hne_ev, he_ξ]),
          derivGen_mulGen_of_noGen v' (Q ξ) hv'_ξ,
          derivGen_mulGen_of_noGen e (mulGen v' ω.val)
            (by rw [noGen_mulGen_of_ne hne_ev, he_ω]),
          derivGen_mulGen_of_noGen v' ω.val hv'_ω] at h
    cases p with
    | zero =>
      ext T; by_cases hT : T.card = 0
      · rw [← hQξ]; exact Q_apply_card_zero _ hT
      · by_contra hne0; exact hT (ω.property T hne0).2.2
    | succ r =>
      refine ⟨⟨projSupp (Finset.range 0) ξ, fun T hT ↦ ?_⟩, ?_⟩
      · rw [projSupp, projPred_apply] at hT; split_ifs at hT with hs
        · exact ⟨hξ_in T hT, hs, by simpa using hξ_deg T hT⟩
        · exact (hT rfl).elim
      · rw [Q_projSupp, hQξ]
        exact (projPred_eq_self_iff _ _).mpr fun S hS ↦ (ω.property S hS).2.1
  · cases p <;> exact opD_extract_wit k (by omega) hQτ' hτ'_props

/-- Lemma 3.9(I): `A_{n+1} ∘ B_n^1 ∘ C_{n-1}` is injective for `n ≥ 3`. -/
theorem opA_opB1_opCPair_injective (n : ℕ) (hn : 3 ≤ n) (p : ℕ) :
    Function.Injective
      ((opA k (n + 1) (by omega) (p + 3)).comp
        ((opB1 k n (by omega) (p + 1)).comp (opCPair k (n - 1) (by omega) p))) := by
  intro u v huv
  simp only [LinearMap.comp_apply] at huv
  rw [opA_opB1_eq_opD_mulTopVert k n (by omega) (p + 1),
    opA_opB1_eq_opD_mulTopVert k n (by omega) (p + 1)] at huv
  have h1 := opD_injective k (n + 1) (by omega) (p + 2) huv
  have hu := mulTopVert_comp_opCPair k (n - 1) (by omega) p u
  have hv := mulTopVert_comp_opCPair k (n - 1) (by omega) p v
  have h2 : opBPair k (n - 1) (by omega) p (u.fst.val, u.snd.val) =
      opBPair k (n - 1) (by omega) p (v.fst.val, v.snd.val) := by
    rw [← hu, ← hv]; simpa [Nat.add_sub_cancel] using h1
  have h3 := opBPair_injective k (n - 1) (by omega) p h2
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h3)) (Subtype.ext (congrArg Prod.snd h3))

/-- Lemma 3.9(II): `A_{n+1} ∘ B_n^2 ∘ C_{n-2}` is injective for `n ≥ 4`. -/
theorem opA_opB2_opCPair_injective (n : ℕ) (hn : 4 ≤ n) (p : ℕ) :
    Function.Injective
      ((opA k (n + 1) (by omega) (p + 3)).comp
        ((opB2 k n (by omega) (p + 1)).comp (opCPair k (n - 2) (by omega) p))) := by
  intro u v huv
  simp only [LinearMap.comp_apply] at huv
  rw [opA_opB2_eq_opD_opA k n (by omega) (p + 1),
    opA_opB2_eq_opD_opA k n (by omega) (p + 1)] at huv
  have h1 := opD_injective k (n + 1) (by omega) (p + 2) huv
  exact opA_comp_opCPair_injective k (n - 1) (by omega) p h1

end DaniMainkar.PathGraphs
