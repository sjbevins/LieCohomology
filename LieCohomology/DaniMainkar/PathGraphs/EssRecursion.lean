/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.PathGraphs.Defs
public import LieCohomology.DaniMainkar.PathGraphs.Bridge
public import LieCohomology.DaniMainkar.PathGraphs.OpDInjective

/-!
# Essential Betti number recurrence for path graphs (Theorem 3.10)

Proves the coupled 4-tuple recurrence of `arXiv:2611.17014v2`, Theorem 3.10 (Tables 1–4):
* `pqrtDim_eq_pathPQRT`: `(dim P_n^p, dim Q_n^p, dim R_n^p, dim T_n^p) = pathPQRT n p`.
* `DaniMainkar.pathEssBetti_eq_rec`: for all `n ≥ 1` and `p ≥ 1` over any field `k`,
  `essentialBetti k (SimpleGraph.pathGraph n) p = pathEssBettiRec n p`.
-/

@[expose] public section

namespace DaniMainkar.PathGraphs

variable (k : Type) [Field k]

/-! ### Dimension helpers and disjointness from `ess_dixmier_finrank` -/

/-- Dimension `p_{n,p} = dim PSpace k n p`. -/
noncomputable def dimP (n p : ℕ) : ℕ := Module.finrank k (PSpace k n p)

/-- Dimension `q_{n,p} = dim QSpace k n p`. -/
noncomputable def dimQ (n p : ℕ) : ℕ := Module.finrank k (QSpace k n p)

/-- Dimension `r_{n,p} = dim RSpace k n p`. -/
noncomputable def dimR (n p : ℕ) : ℕ := Module.finrank k (RSpace k n p)

/-- Dimension `t_{n,p} = dim TSpace k n p`. -/
noncomputable def dimT (n p : ℕ) : ℕ := Module.finrank k (TSpace k n p)

/-- 4-tuple of dimensions `(p_{n,p}, q_{n,p}, r_{n,p}, t_{n,p})`. -/
noncomputable def pqrtDim (n p : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (dimP k n p, dimQ k n p, dimR k n p, dimT k n p)

private lemma disjoint_PSpace_BSpace_of_finrank (n p : ℕ) (hn : 2 ≤ n) (hp : 1 ≤ p) :
    Disjoint (PSpace k n p) (BSpace k n p) := by
  have htop : PSpace k n p ⊔ BSpace k n p ⊔ TSpace k n p = ⊤ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
    exact sup_PSpace_BSpace_TSpace_eq_top k m q
  have hdim := ess_dixmier_finrank k n p hn hp
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq
    (PSpace k n p ⊔ BSpace k n p) (TSpace k n p)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (PSpace k n p) (BSpace k n p)
  rw [htop, finrank_top, hdim] at h1
  have hinf : Module.finrank k (PSpace k n p ⊓ BSpace k n p : Submodule k _) = 0 := by omega
  exact disjoint_iff.mpr (Submodule.finrank_eq_zero.mp hinf)

lemma dimB_eq_add (n p : ℕ) :
    Module.finrank k (BSpace k n p) = dimQ k n p + dimR k n p := by
  let f : (BSpace k n p) →ₗ[k] HEss k (n + 1) (p + 1) :=
    (opA k (n + 1) (Nat.succ_pos n) p).domRestrict (BSpace k n p)
  have hrank := LinearMap.finrank_range_add_finrank_ker f
  have hrange : LinearMap.range f = RSpace k n p := by
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, rfl⟩; exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
  let g : LinearMap.ker f →ₗ[k] QSpace k n p :=
    { toFun := fun x ↦ ⟨x.val.val, x.val.property, LinearMap.mem_ker.mp x.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hkerEquiv : LinearMap.ker f ≃ₗ[k] QSpace k n p :=
    LinearEquiv.ofBijective g
      ⟨fun x₁ x₂ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : QSpace k n p ↦ z.val) h)),
       fun ⟨y, hyB, hyK⟩ ↦ ⟨⟨⟨y, hyB⟩, LinearMap.mem_ker.mpr hyK⟩, rfl⟩⟩
  rw [hrange, hkerEquiv.finrank_eq] at hrank
  dsimp only [dimQ, dimR]
  omega

lemma finrank_HEss_eq_pqrt (n p : ℕ) (hn : 2 ≤ n) (hp : 1 ≤ p) :
    Module.finrank k (HEss k n p) = dimP k n p + dimQ k n p + dimR k n p + dimT k n p := by
  have h := ess_dixmier_finrank k n p hn hp
  rw [dimB_eq_add] at h
  dsimp only [dimP, dimT] at h ⊢
  omega

private lemma finrank_BSpace_eq (n p : ℕ) (hn : 2 ≤ n) (hp : 2 ≤ p) :
    Module.finrank k (BSpace k n p) =
      Module.finrank k (HEss k (n - 1) (p - 2)) + Module.finrank k (HEss k (n - 2) (p - 2)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  change Module.finrank k (LinearMap.range (opBPair k (m + 2) (by omega) q)) = _
  rw [LinearMap.finrank_range_of_inj (opBPair_injective k (m + 2) (by omega) q),
    Module.finrank_prod]
  rfl

private lemma finrank_TSpace_eq (n p : ℕ) (hn : 2 ≤ n) (hp : 1 ≤ p) :
    Module.finrank k (TSpace k n p) =
      Module.finrank k (KEss k (n - 1) (by omega) (p - 1)) +
        Module.finrank k (KEssTilde k (n - 2) (p - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  change Module.finrank k (LinearMap.range (opCPair k (m + 2) (by omega) q)) = _
  rw [LinearMap.finrank_range_of_inj (opCPair_injective k (m + 2) (by omega) q),
    Module.finrank_prod]
  rfl

private lemma finrank_KEss_eq (n p : ℕ) (hn : 2 ≤ n) (hp : 1 ≤ p) :
    Module.finrank k (KEss k n (by omega) p) = dimP k n p + dimQ k n p + dimR k n p := by
  rw [KEss_eq_sup k n p hn hp]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (PSpace k n p) (BSpace k n p)
  rw [(disjoint_PSpace_BSpace_of_finrank k n p hn hp).eq_bot, finrank_bot, add_zero,
    dimB_eq_add] at h
  dsimp only [dimP] at h ⊢
  omega

private lemma finrank_KEssTilde_eq (n p : ℕ) (hn : 2 ≤ n) (hp : 1 ≤ p) :
    Module.finrank k (KEssTilde k n p) = dimP k n p + dimQ k n p := by
  have htop : PSpace k n p ⊔ BSpace k n p ⊔ TSpace k n p = ⊤ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
    exact sup_PSpace_BSpace_TSpace_eq_top k m q
  rw [KEssTilde_eq_sup k n p hn hp htop]
  have hdisj : Disjoint (PSpace k n p) (QSpace k n p) :=
    (disjoint_PSpace_BSpace_of_finrank k n p hn hp).mono_right inf_le_left
  have h := Submodule.finrank_sup_add_finrank_inf_eq (PSpace k n p) (QSpace k n p)
  rw [hdisj.eq_bot, finrank_bot, add_zero] at h
  exact h

/-! ### Vanishing and small base cases -/

private lemma finrank_PathE_eq_zero_of_card_gt {n p : ℕ} (hgt : (pathGenFinset n).card < p) :
    Module.finrank k (HEss k n p) = 0 := by
  have hsub : Subsingleton (PathE k n p) := ⟨fun α β ↦ Subtype.ext <| by
    ext S
    have h0 : ∀ γ : PathE k n p, γ.val S = 0 := fun γ ↦ by
      by_contra hne
      have ⟨hin, _, hcard⟩ := γ.property S hne
      have hle : S.card ≤ (pathGenFinset n).card :=
        Finset.card_le_card fun g hg ↦ (mem_pathGenFinset_iff n g).mpr (hin g hg)
      omega
    rw [h0 α, h0 β]⟩
  exact Module.finrank_zero_of_subsingleton

private lemma card_pathGenFinset_le (n : ℕ) : (pathGenFinset n).card ≤ 2 * n - 1 := by
  have hsub : pathGenFinset n ⊆
      (Finset.range n).image PathGen.vert ∪ (Finset.range (n - 1)).image PathGen.edge := by
    intro g hg
    have hp := (mem_pathGenFinset_iff n g).mp hg
    cases g with
    | vert i =>
      exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hp, rfl⟩)
    | edge i =>
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by dsimp [PathGen.inPath] at hp; omega),
          rfl⟩)
  calc (pathGenFinset n).card
      ≤ ((Finset.range n).image PathGen.vert ∪
          (Finset.range (n - 1)).image PathGen.edge).card := Finset.card_le_card hsub
    _ ≤ ((Finset.range n).image PathGen.vert).card +
          ((Finset.range (n - 1)).image PathGen.edge).card := Finset.card_union_le _ _
    _ ≤ (Finset.range n).card + (Finset.range (n - 1)).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = n + (n - 1) := by simp
    _ ≤ 2 * n - 1 := by omega

lemma finrank_HEss_pos_zero {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank k (HEss k n 0) = 0 := by
  have hsub : Subsingleton (PathE k n 0) := ⟨fun α β ↦ Subtype.ext <| by
    ext S
    have h0 : ∀ γ : PathE k n 0, γ.val S = 0 := fun γ ↦ by
      by_contra hne
      have ⟨_, hsupp, hcard⟩ := γ.property S hne
      have hSe : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hSe
      have hm : 0 ∈ monoSupp (∅ : Finset PathGen) := by
        rw [hsupp]; exact Finset.mem_range.mpr hn
      simp [monoSupp] at hm
    rw [h0 α, h0 β]⟩
  exact Module.finrank_zero_of_subsingleton

private lemma finrank_HEss_ge_three_one {n : ℕ} (hn : 3 ≤ n) :
    Module.finrank k (HEss k n 1) = 0 := by
  have hsub : Subsingleton (PathE k n 1) := ⟨fun α β ↦ Subtype.ext <| by
    ext S
    have h0 : ∀ γ : PathE k n 1, γ.val S = 0 := fun γ ↦ by
      by_contra hne
      have ⟨_, hsupp, hcard⟩ := γ.property S hne
      obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp hcard
      have h3 : (Finset.range n).card ≤ 2 := by
        rw [← hsupp]
        cases g <;> simp [monoSupp, PathGen.verts]
      simp only [Finset.card_range] at h3; omega
    rw [h0 α, h0 β]⟩
  exact Module.finrank_zero_of_subsingleton

private lemma finrank_HEss_two_one : Module.finrank k (HEss k 2 1) = 0 := by
  have hker : LinearMap.ker (QSub k 2 (Finset.range 2) 1) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨α, hα⟩ hQ
    apply Subtype.ext
    have hQ0 : Q α = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hQ)
    have honly : ∀ S, α S ≠ 0 → S = {PathGen.edge 0} := fun S hS ↦ by
      have ⟨hin, hsupp, hcard⟩ := hα S hS
      obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp hcard
      have hgp := hin g (Finset.mem_singleton_self g)
      cases g with
      | vert i =>
        have h2 : (Finset.range 2).card = 1 := by
          rw [← hsupp]; simp [monoSupp, PathGen.verts]
        simp at h2
      | edge i =>
        simp only [PathGen.inPath] at hgp
        exact congrArg (fun j ↦ ({PathGen.edge j} : Finset PathGen)) (by omega)
    have hα_eq : α = α {PathGen.edge 0} • gen (.edge 0) := by
      ext T
      by_cases hT : T = {PathGen.edge 0}
      · subst hT; simp [gen, mono]
      · have : α T = 0 := by by_contra hne; exact hT (honly T hne)
        simp [this, gen, mono, Ne.symm hT]
    have hc0 : α {PathGen.edge 0} = 0 := by
      rw [hα_eq, map_smul, Q_gen_edge, edgeQuad_eq_mono] at hQ0
      have := congrArg (fun x : ExtAlg k ↦ x {PathGen.vert 0, PathGen.vert 1}) hQ0
      simp only [smul_apply, smul_eq_mul, mono, Finsupp.single_apply, ite_true, mul_one,
        zero_apply] at this
      exact this
    change α = 0
    rw [hα_eq, hc0, zero_smul]
  have : Subsingleton (LinearMap.ker (QSub k 2 (Finset.range 2) 1)) := by
    rw [hker]; infer_instance
  exact Module.finrank_zero_of_subsingleton

private lemma finrank_HEss_one_one_and_PSpace :
    Module.finrank k (HEss k 1 1) = 1 ∧ PSpace k 1 1 = ⊤ := by
  have hv_mem : gen (k := k) (.vert 0) ∈ PathE k 1 1 := fun S hS ↦ by
    simp only [gen, mono, Finsupp.single_apply] at hS
    split_ifs at hS with h; swap; · exact (hS rfl).elim
    subst h
    refine ⟨fun g hg ↦ ?_, by simp [monoSupp, PathGen.verts], by simp⟩
    simp only [Finset.mem_singleton] at hg; subst hg; simp [PathGen.inPath]
  have h1_mem : mono (k := k) ∅ ∈ PathE k 0 0 := fun S hS ↦ by
    simp only [mono, Finsupp.single_apply] at hS
    split_ifs at hS with h; swap; · exact (hS rfl).elim
    subst h
    exact ⟨fun _ hg ↦ (Finset.notMem_empty _ hg).elim, by simp [monoSupp], by simp⟩
  let u0 : HEss k 1 1 := mkHSub k ⟨gen (.vert 0), hv_mem⟩ (Q_gen_vert 0)
  have hu0_mem : u0 ∈ PSpace k 1 1 :=
    ⟨mkHSub k ⟨mono ∅, h1_mem⟩ (Q_one (k := k)), by
      change opA k 1 (by omega) 0 (mkHSub k ⟨mono ∅, h1_mem⟩ _) = u0
      rw [opA_mkHSub]
      apply (Submodule.Quotient.eq _).mpr
      rw [Submodule.mem_comap]
      refine ⟨0, Subtype.ext ?_⟩
      change Q (0 : ExtAlg k) = mulGen (.vert 0) (mono ∅) - gen (.vert 0)
      rw [map_zero, mulGen_mono]
      simp [gen, sub_self]⟩
  have hspan : ∀ u : HEss k 1 1, ∃ c : k, u = c • u0 := fun u ↦ by
    obtain ⟨⟨α, hα⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    have honly : ∀ S, α.val S ≠ 0 → S = {PathGen.vert 0} := fun S hS ↦ by
      have ⟨hin, _, hcard⟩ := α.property S hS
      obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp hcard
      have hgp := hin g (Finset.mem_singleton_self g)
      cases g with
      | vert i =>
        simp only [PathGen.inPath] at hgp
        exact congrArg (fun j ↦ ({PathGen.vert j} : Finset PathGen)) (by omega)
      | edge i => simp [PathGen.inPath] at hgp
    refine ⟨α.val {PathGen.vert 0}, ?_⟩
    change mkHSub k α (congrArg Subtype.val hα) = α.val {PathGen.vert 0} • u0
    rw [← sub_eq_zero]
    have hα_eq : α.val = α.val {PathGen.vert 0} • gen (.vert 0) := by
      ext T
      by_cases hT : T = {PathGen.vert 0}
      · subst hT; simp [gen, mono]
      · have : α.val T = 0 := by by_contra hne; exact hT (honly T hne)
        simp [this, gen, mono, Ne.symm hT]
    have heq : (α.val {PathGen.vert 0} • u0) =
        mkHSub k ⟨α.val {PathGen.vert 0} • gen (.vert 0),
          Submodule.smul_mem _ _ hv_mem⟩ (by rw [map_smul, Q_gen_vert, smul_zero]) := by
      change α.val {PathGen.vert 0} • Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      rw [← Submodule.Quotient.mk_smul]; rfl
    rw [heq]
    apply (Submodule.Quotient.eq _).mpr
    rw [Submodule.mem_comap]
    refine ⟨0, Subtype.ext ?_⟩
    rw [map_zero, sub_zero]
    change (0 : ExtAlg k) = α.val - α.val {PathGen.vert 0} • gen (.vert 0)
    rw [hα_eq]; simp [gen, mono]
  have hP_top : PSpace k 1 1 = ⊤ := eq_top_iff.mpr fun u _ ↦ by
    obtain ⟨c, rfl⟩ := hspan u
    exact Submodule.smul_mem _ c hu0_mem
  have hu0_ne : u0 ≠ 0 := by
    intro h0
    rw [show u0 = mkHSub k ⟨gen (.vert 0), hv_mem⟩ (Q_gen_vert 0) from rfl,
      mkHSub_eq_zero_iff] at h0
    obtain ⟨β, hβ⟩ := h0
    have hβ0 : β.val = 0 := by
      ext S; by_contra hne
      have ⟨_, hsupp, hcard⟩ := β.property S hne
      have hSe := Finset.card_eq_zero.mp hcard; subst hSe
      have hm : 0 ∈ monoSupp (∅ : Finset PathGen) := by rw [hsupp]; simp
      simp [monoSupp] at hm
    rw [hβ0, map_zero] at hβ
    have := congrArg (fun x : ExtAlg k ↦ x {PathGen.vert 0}) hβ
    simp [gen, mono] at this
  have hdim : Module.finrank k (HEss k 1 1) = 1 := by
    have hsmul : ∀ a b : k, a • u0 = b • u0 → a = b := fun a b hab ↦ by
      have h0 : (a - b) • u0 = 0 := by rw [sub_smul, hab, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hu0_ne)
    have heq : HEss k 1 1 ≃ₗ[k] k :=
      LinearEquiv.ofLinearMap
        { toFun := fun u ↦ Classical.choose (hspan u)
          map_add' := fun u v ↦ hsmul _ _ (by
            rw [add_smul, ← Classical.choose_spec (hspan u), ← Classical.choose_spec (hspan v),
              ← Classical.choose_spec (hspan (u + v))])
          map_smul' := fun r u ↦ hsmul _ _ (by
            change Classical.choose (hspan (r • u)) • u0 =
              (r * Classical.choose (hspan u)) • u0
            rw [mul_smul, ← Classical.choose_spec (hspan u),
              ← Classical.choose_spec (hspan (r • u))]) }
        { toFun := fun c ↦ c • u0
          map_add' := fun a b ↦ add_smul a b u0
          map_smul' := fun r c ↦ by simp [mul_smul] }
        (LinearMap.ext fun c ↦ hsmul _ _ (Classical.choose_spec (hspan (c • u0))).symm)
        (LinearMap.ext fun u ↦ (Classical.choose_spec (hspan u)).symm)
    rw [heq.finrank_eq, Module.finrank_self]
  exact ⟨hdim, hP_top⟩

private lemma opA_two_one_eq_zero : opA k 2 (by omega) 1 = 0 := by
  apply LinearMap.ext; intro u
  obtain ⟨⟨α, hα⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  have hQα : Q α.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hα)
  change opA k 2 (by omega) 1 (mkHSub k α hQα) = 0
  rw [opA_mkHSub, mkHSub_eq_zero_iff]
  have honly : ∀ S, α.val S ≠ 0 → S = {PathGen.vert 0} := fun S hS ↦ by
    have ⟨hin, _, hcard⟩ := α.property S hS
    obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp hcard
    have hgp := hin g (Finset.mem_singleton_self g)
    cases g with
    | vert i =>
      simp only [PathGen.inPath] at hgp
      exact congrArg (fun j ↦ ({PathGen.vert j} : Finset PathGen)) (by omega)
    | edge i => simp [PathGen.inPath] at hgp
  have hα_eq : α.val = α.val {PathGen.vert 0} • gen (.vert 0) := by
    ext T
    by_cases hT : T = {PathGen.vert 0}
    · subst hT; simp [gen, mono]
    · have : α.val T = 0 := by by_contra hne; exact hT (honly T hne)
      simp [this, gen, mono, Ne.symm hT]
  have he_mem : gen (k := k) (.edge 0) ∈ PathE k 2 1 := fun S hS ↦ by
    simp only [gen, mono, Finsupp.single_apply] at hS
    split_ifs at hS with h; swap; · exact (hS rfl).elim
    subst h
    refine ⟨fun g hg ↦ ?_, by simp [monoSupp, PathGen.verts, Finset.range_add_one,
      Finset.pair_comm], by simp⟩
    simp only [Finset.mem_singleton] at hg; subst hg; simp [PathGen.inPath]
  refine ⟨⟨(-α.val {PathGen.vert 0}) • gen (.edge 0), Submodule.smul_mem _ _ he_mem⟩, ?_⟩
  change Q ((-α.val {PathGen.vert 0}) • gen (.edge 0)) = mulGen (.vert 1) α.val
  rw [map_smul, Q_gen_edge, edgeQuad_eq_mono, hα_eq, map_smul,
    show gen (k := k) (.vert 0) = mono {PathGen.vert 0} from rfl, mulGen_mono]
  have hlt : ({x ∈ ({PathGen.vert 0} : Finset PathGen) | x < PathGen.vert 1}).card = 1 := by
    have : PathGen.vert 0 < PathGen.vert 1 := by decide
    rw [Finset.filter_singleton, ite_eq_left this, Finset.card_singleton]
  have hnot : PathGen.vert 1 ∉ ({PathGen.vert 0} : Finset PathGen) := by simp
  rw [ite_eq_right hnot, hlt]
  have hset : insert (PathGen.vert 1) {PathGen.vert 0} = {PathGen.vert 0, PathGen.vert 1} :=
    Finset.pair_comm _ _
  rw [hset]; simp [mono, smul_neg, neg_smul]

private lemma pqrtDim_zero_left (p : ℕ) : pqrtDim k 0 p = (0, 0, 0, 0) := by
  have hQ0 : QSpace k 0 p = ⊥ := by rw [QSpace, show BSpace k 0 p = ⊥ from rfl, bot_inf_eq]
  have hR0 : RSpace k 0 p = ⊥ := by rw [RSpace, show BSpace k 0 p = ⊥ from rfl, Submodule.map_bot]
  simp only [pqrtDim, Submodule.finrank_eq_zero.mpr (rfl : PSpace k 0 p = ⊥),
    Submodule.finrank_eq_zero.mpr hQ0, Submodule.finrank_eq_zero.mpr hR0,
    Submodule.finrank_eq_zero.mpr (rfl : TSpace k 0 p = ⊥), dimP, dimQ, dimR, dimT]

private lemma pqrtDim_zero_right (n : ℕ) : pqrtDim k n 0 = (0, 0, 0, 0) := by
  have hP0 : PSpace k n 0 = ⊥ := by cases n <;> rfl
  have hB0 : BSpace k n 0 = ⊥ := by cases n with | zero => rfl | succ m => cases m <;> rfl
  have hT0 : TSpace k n 0 = ⊥ := by cases n with | zero => rfl | succ m => cases m <;> rfl
  have hQ0 : QSpace k n 0 = ⊥ := by rw [QSpace, hB0, bot_inf_eq]
  have hR0 : RSpace k n 0 = ⊥ := by rw [RSpace, hB0, Submodule.map_bot]
  simp only [pqrtDim, dimP, dimQ, dimR, dimT, Submodule.finrank_eq_zero.mpr hP0,
    Submodule.finrank_eq_zero.mpr hQ0, Submodule.finrank_eq_zero.mpr hR0,
    Submodule.finrank_eq_zero.mpr hT0]

private lemma pqrtDim_one (p : ℕ) :
    pqrtDim k 1 p = if p = 1 then (1, 0, 0, 0) else (0, 0, 0, 0) := by
  have hQ0 : QSpace k 1 p = ⊥ := by rw [QSpace, show BSpace k 1 p = ⊥ from rfl, bot_inf_eq]
  have hR0 : RSpace k 1 p = ⊥ := by rw [RSpace, show BSpace k 1 p = ⊥ from rfl, Submodule.map_bot]
  have hQ : dimQ k 1 p = 0 := Submodule.finrank_eq_zero.mpr hQ0
  have hR : dimR k 1 p = 0 := Submodule.finrank_eq_zero.mpr hR0
  have hT : dimT k 1 p = 0 := Submodule.finrank_eq_zero.mpr (rfl : TSpace k 1 p = ⊥)
  by_cases hp : p = 1
  · subst hp
    obtain ⟨hdim, hPtop⟩ := finrank_HEss_one_one_and_PSpace k
    have hP : dimP k 1 1 = 1 := by dsimp [dimP]; rw [hPtop, finrank_top, hdim]
    simp only [pqrtDim, ite_true, hP, hQ, hR, hT]
  · cases p with
    | zero => simpa using pqrtDim_zero_right k 1
    | succ r =>
      have hcard := card_pathGenFinset_le 1
      have hH0 : Module.finrank k (HEss k 1 (r + 1)) = 0 :=
        finrank_PathE_eq_zero_of_card_gt k (by omega)
      have hP : dimP k 1 (r + 1) = 0 := by
        have hle := Submodule.finrank_le (PSpace k 1 (r + 1))
        dsimp [dimP]; omega
      simp only [pqrtDim, hp, ite_false, hP, hQ, hR, hT]

private lemma pqrtDim_two_one : pqrtDim k 2 1 = (0, 0, 0, 0) := by
  have hH0 := finrank_HEss_two_one k
  have hP : dimP k 2 1 = 0 := by
    have := Submodule.finrank_le (PSpace k 2 1); dsimp [dimP]; omega
  have hQ : dimQ k 2 1 = 0 := by
    have := Submodule.finrank_le (QSpace k 2 1); dsimp [dimQ]; omega
  have hR0 : RSpace k 2 1 = ⊥ := by rw [RSpace, show BSpace k 2 1 = ⊥ from rfl, Submodule.map_bot]
  have hR : dimR k 2 1 = 0 := by rw [dimR, hR0, finrank_bot]
  have hT : dimT k 2 1 = 0 := by
    have := Submodule.finrank_le (TSpace k 2 1); dsimp [dimT]; omega
  simp only [pqrtDim, hP, hQ, hR, hT]

private lemma pqrtDim_two_two : pqrtDim k 2 2 = (0, 0, 1, 1) := by
  have hP0 : PSpace k 2 2 = ⊥ := by
    change LinearMap.range (opA k 2 (by omega) 1) = ⊥
    rw [opA_two_one_eq_zero k, LinearMap.range_zero]
  have hP : dimP k 2 2 = 0 := by rw [dimP, hP0, finrank_bot]
  have hB : Module.finrank k (BSpace k 2 2) = 1 := by
    rw [finrank_BSpace_eq k 2 2 (by omega) (by omega)]
    change Module.finrank k (HEss k 1 0) + Module.finrank k (HEss k 0 0) = 1
    rw [finrank_HEss_pos_zero k (by omega), finrank_HEss_zero_zero k]
  have hR_ge : 1 ≤ dimR k 2 2 := by
    have h10 : Module.finrank k (HEss k 1 0) = 0 := finrank_HEss_pos_zero k (by omega)
    have : Subsingleton (HEss k 1 0) := Module.finrank_zero_iff.mp h10
    have hcomp_inj : Function.Injective
        ((opA k 3 (by omega) 2).comp (opB2 k 2 (by omega) 0)) := by
      intro u v huv
      simp only [LinearMap.comp_apply] at huv
      have hu := opA_opB2_eq_opD_opA k 2 (by omega) 0 u
      have hv := opA_opB2_eq_opD_opA k 2 (by omega) 0 v
      rw [hu, hv] at huv
      have h1 := opD_injective k 3 (by omega) 1 huv
      obtain ⟨hdim1, hPtop⟩ := finrank_HEss_one_one_and_PSpace k
      have hA_surj : Function.Surjective (opA k 1 (by omega) 0) :=
        LinearMap.range_eq_top.mp hPtop
      have hA_inj : Function.Injective (opA k 1 (by omega) 0) := by
        rw [← LinearMap.ker_eq_bot]
        have hrank := LinearMap.finrank_range_add_finrank_ker (opA k 1 (by omega) 0)
        rw [LinearMap.range_eq_top.mpr hA_surj, finrank_top, hdim1,
          finrank_HEss_zero_zero k] at hrank
        exact Submodule.finrank_eq_zero.mp (by omega)
      exact hA_inj h1
    have hle : LinearMap.range ((opA k 3 (by omega) 2).comp (opB2 k 2 (by omega) 0)) ≤
        RSpace k 2 2 := by
      rintro _ ⟨u, rfl⟩
      refine ⟨opBPair k 2 (by omega) 0 (0, u), ⟨(0, u), rfl⟩, ?_⟩
      change opA k 3 (by omega) 2 (opB1 k 2 (by omega) 0 0 + opB2 k 2 (by omega) 0 u) = _
      rw [map_zero, zero_add]; rfl
    have hrg := LinearMap.finrank_range_of_inj hcomp_inj
    rw [finrank_HEss_zero_zero k] at hrg
    calc 1 = Module.finrank k
            (LinearMap.range ((opA k 3 (by omega) 2).comp (opB2 k 2 (by omega) 0))) := hrg.symm
      _ ≤ dimR k 2 2 := Submodule.finrank_mono hle
  have hQR := dimB_eq_add k 2 2
  have hQ : dimQ k 2 2 = 0 := by omega
  have hR : dimR k 2 2 = 1 := by omega
  have hK1 : Module.finrank k (KEss k 1 (by omega) 1) = 1 := by
    obtain ⟨hdim1, hPtop⟩ := finrank_HEss_one_one_and_PSpace k
    have hKtop : KEss k 1 (by omega) 1 = ⊤ := eq_top_iff.mpr fun u _ ↦ by
      have hu : u ∈ PSpace k 1 1 := hPtop ▸ trivial
      obtain ⟨v, rfl⟩ := hu
      rw [KEss, LinearMap.mem_ker]
      obtain ⟨⟨ω, hω⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      have hQω : Q ω.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hω)
      change mulTopVert k 1 (by omega) 1
        (opA k 1 (by omega) 0 (mkHSub k ω hQω)) = 0
      rw [opA_mkHSub, mulTopVert_mkHSub, mkHSub_eq_zero_iff]
      refine ⟨0, ?_⟩
      change Q (0 : ExtAlg k) = mulGen (.vert 0) (mulGen (.vert 0) ω.val)
      rw [map_zero, mulGen_mulGen_self]
    rw [hKtop, finrank_top, hdim1]
  have hKt0 : Module.finrank k (KEssTilde k 0 1) = 0 := by
    have := Submodule.finrank_le (KEssTilde k 0 1)
    rw [finrank_HEss_zero_succ k 0] at this; omega
  have hT : dimT k 2 2 = 1 := by
    dsimp [dimT]; rw [finrank_TSpace_eq k 2 2 (by omega) (by omega)]
    change Module.finrank k (KEss k 1 (by omega) 1) + Module.finrank k (KEssTilde k 0 1) = 1
    rw [hK1, hKt0]
  simp only [pqrtDim, hP, hQ, hR, hT]

private lemma pqrtDim_two_three : pqrtDim k 2 3 = (0, 1, 0, 0) := by
  have hP0 : PSpace k 2 3 = ⊥ := by
    have h12 : Module.finrank k (HEss k 1 2) = 0 :=
      finrank_PathE_eq_zero_of_card_gt k (by have := card_pathGenFinset_le 1; omega)
    have : Subsingleton (HEss k 1 2) := Module.finrank_zero_iff.mp h12
    exact (Submodule.eq_bot_iff _).mpr fun _ ⟨u, hu⟩ ↦ by
      rw [Subsingleton.elim u 0, map_zero] at hu; exact hu.symm
  have hP : dimP k 2 3 = 0 := by rw [dimP, hP0, finrank_bot]
  have hB : Module.finrank k (BSpace k 2 3) = 1 := by
    rw [finrank_BSpace_eq k 2 3 (by omega) (by omega)]
    change Module.finrank k (HEss k 1 1) + Module.finrank k (HEss k 0 1) = 1
    rw [(finrank_HEss_one_one_and_PSpace k).1, finrank_HEss_zero_succ k 0]
  have hR0 : RSpace k 2 3 = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun _ ⟨x, hx, hxy⟩ ↦ by
      obtain ⟨⟨u₁, u₂⟩, rfl⟩ := hx
      have h02 : Module.finrank k (HEss k 0 1) = 0 := finrank_HEss_zero_succ k 0
      have : Subsingleton (HEss k 0 1) := Module.finrank_zero_iff.mp h02
      rw [Subsingleton.elim u₂ 0] at hxy
      have hu1 : u₁ ∈ PSpace k 1 1 := (finrank_HEss_one_one_and_PSpace k).2 ▸ trivial
      obtain ⟨w, rfl⟩ := hu1
      rw [← hxy]
      change opA k 3 (by omega) 3 (opB1 k 2 (by omega) 1 (opA k 1 (by omega) 0 w) +
        opB2 k 2 (by omega) 1 0) = 0
      rw [map_zero, add_zero]
      exact opA_opB1_opA_eq_zero k 2 (by omega) 0 w
  have hR : dimR k 2 3 = 0 := by rw [dimR, hR0, finrank_bot]
  have hQR := dimB_eq_add k 2 3
  have hQ : dimQ k 2 3 = 1 := by omega
  have hT : dimT k 2 3 = 0 := by
    dsimp [dimT]; rw [finrank_TSpace_eq k 2 3 (by omega) (by omega)]
    have h12 : Module.finrank k (HEss k 1 2) = 0 :=
      finrank_PathE_eq_zero_of_card_gt k (by have := card_pathGenFinset_le 1; omega)
    have h02 : Module.finrank k (HEss k 0 2) = 0 := finrank_HEss_zero_succ k 1
    have h1 : Module.finrank k (KEss k 1 (by omega) 2) = 0 := by
      have := Submodule.finrank_le (KEss k 1 (by omega) 2); omega
    have h2 : Module.finrank k (KEssTilde k 0 2) = 0 := by
      have := Submodule.finrank_le (KEssTilde k 0 2); omega
    change Module.finrank k (KEss k 1 (by omega) 2) + Module.finrank k (KEssTilde k 0 2) = 0
    rw [h1, h2]
  simp only [pqrtDim, hP, hQ, hR, hT]

private lemma pqrtDim_two (p : ℕ) :
    pqrtDim k 2 p =
      match p with
      | 2 => (0, 0, 1, 1)
      | 3 => (0, 1, 0, 0)
      | _ => (0, 0, 0, 0) := by
  cases p with
  | zero => exact pqrtDim_zero_right k 2
  | succ r =>
    cases r with
    | zero => exact pqrtDim_two_one k
    | succ r =>
      cases r with
      | zero => exact pqrtDim_two_two k
      | succ r =>
        cases r with
        | zero => exact pqrtDim_two_three k
        | succ r =>
          have hH0 : Module.finrank k (HEss k 2 (r + 4)) = 0 :=
            finrank_PathE_eq_zero_of_card_gt k (by have := card_pathGenFinset_le 2; omega)
          have hP : dimP k 2 (r + 4) = 0 := by
            have := Submodule.finrank_le (PSpace k 2 (r + 4)); dsimp [dimP]; omega
          have hQ : dimQ k 2 (r + 4) = 0 := by
            have := Submodule.finrank_le (QSpace k 2 (r + 4)); dsimp [dimQ]; omega
          have hR : dimR k 2 (r + 4) = 0 := by
            have hB : Module.finrank k (BSpace k 2 (r + 4)) = 0 := by
              have := Submodule.finrank_le (BSpace k 2 (r + 4)); omega
            have := dimB_eq_add k 2 (r + 4); omega
          have hT : dimT k 2 (r + 4) = 0 := by
            have := Submodule.finrank_le (TSpace k 2 (r + 4)); dsimp [dimT]; omega
          simp only [pqrtDim, hP, hQ, hR, hT]

private lemma pqrtDim_ge_three_one (n : ℕ) (hn : 3 ≤ n) :
    pqrtDim k n 1 = (0, 0, 0, 0) := by
  have hH0 := finrank_HEss_ge_three_one k hn
  have hP : dimP k n 1 = 0 := by
    have := Submodule.finrank_le (PSpace k n 1); dsimp [dimP]; omega
  have hB0 : BSpace k n 1 = ⊥ := by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl
  have hQ0 : QSpace k n 1 = ⊥ := by rw [QSpace, hB0, bot_inf_eq]
  have hR0 : RSpace k n 1 = ⊥ := by rw [RSpace, hB0, Submodule.map_bot]
  have hQ : dimQ k n 1 = 0 := Submodule.finrank_eq_zero.mpr hQ0
  have hR : dimR k n 1 = 0 := Submodule.finrank_eq_zero.mpr hR0
  have hT : dimT k n 1 = 0 := by
    have := Submodule.finrank_le (TSpace k n 1); dsimp [dimT]; omega
  simp only [pqrtDim, hP, hQ, hR, hT]

private lemma pqrtDim_ge_three_two (n : ℕ) (hn : 3 ≤ n) :
    pqrtDim k n 2 = if n = 3 then (0, 0, 0, 1) else (0, 0, 0, 0) := by
  have hP0 : PSpace k n 2 = ⊥ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hH0 : Module.finrank k (HEss k (m + 2) 1) = 0 := by
      cases m with
      | zero => exact finrank_HEss_two_one k
      | succ j => exact finrank_HEss_ge_three_one k (by omega)
    have hsub : Subsingleton (HEss k (m + 2) 1) := Module.finrank_zero_iff.mp hH0
    exact (Submodule.eq_bot_iff _).mpr fun _ ⟨u, hu⟩ ↦ by
      have hu0 : u = 0 := @Subsingleton.elim (HEss k (m + 2) 1) hsub u 0
      rw [hu0, map_zero] at hu; exact hu.symm
  have hP : dimP k n 2 = 0 := by rw [dimP, hP0, finrank_bot]
  have hB : Module.finrank k (BSpace k n 2) = 0 := by
    rw [finrank_BSpace_eq k n 2 (by omega) (by omega)]
    simp [finrank_HEss_pos_zero k (by omega : 1 ≤ n - 1),
      finrank_HEss_pos_zero k (by omega : 1 ≤ n - 2)]
  have hQR := dimB_eq_add k n 2
  have hQ : dimQ k n 2 = 0 := by omega
  have hR : dimR k n 2 = 0 := by omega
  by_cases hn3 : n = 3
  · subst hn3
    have hK21 : Module.finrank k (KEss k 2 (by omega) 1) = 0 := by
      have := Submodule.finrank_le (KEss k 2 (by omega) 1)
      rw [finrank_HEss_two_one k] at this; omega
    have hKt11 : Module.finrank k (KEssTilde k 1 1) = 1 := by
      have htop : KEssTilde k 1 1 = ⊤ := by
        rw [KEssTilde, LinearMap.ker_eq_top]; exact opA_two_one_eq_zero k
      rw [htop, finrank_top, (finrank_HEss_one_one_and_PSpace k).1]
    have hT : dimT k 3 2 = 1 := by
      dsimp [dimT]; rw [finrank_TSpace_eq k 3 2 (by omega) (by omega)]
      change Module.finrank k (KEss k 2 (by omega) 1) + Module.finrank k (KEssTilde k 1 1) = 1
      rw [hK21, hKt11]
    simp only [pqrtDim, ite_true, hP, hQ, hR, hT]
  · have hT : dimT k n 2 = 0 := by
      dsimp [dimT]; rw [finrank_TSpace_eq k n 2 (by omega) (by omega)]
      have h1 : Module.finrank k (KEss k (n - 1) (by omega) 1) = 0 := by
        have := Submodule.finrank_le (KEss k (n - 1) (by omega) 1)
        rw [finrank_HEss_ge_three_one k (by omega)] at this; omega
      have h2 : Module.finrank k (KEssTilde k (n - 2) 1) = 0 := by
        have := Submodule.finrank_le (KEssTilde k (n - 2) 1)
        have hH : Module.finrank k (HEss k (n - 2) 1) = 0 := by
          by_cases h4 : n = 4
          · subst h4; exact finrank_HEss_two_one k
          · exact finrank_HEss_ge_three_one k (by omega)
        rw [hH] at this; omega
      rw [h1, h2]
    simp only [pqrtDim, hn3, ite_false, hP, hQ, hR, hT]

/-! ### Coupled recurrences for `n ≥ 3, p ≥ 3` -/

private lemma dimP_step (m q : ℕ) :
    dimP k (m + 3) (q + 3) = dimR k (m + 2) (q + 2) + dimT k (m + 2) (q + 2) := by
  let S2 : Submodule k (HEss k (m + 3) (q + 3)) := RSpace k (m + 2) (q + 2)
  let S3 : Submodule k (HEss k (m + 3) (q + 3)) :=
    (TSpace k (m + 2) (q + 2)).map (opA k (m + 3) (by omega) (q + 2))
  have hP_eq : PSpace k (m + 3) (q + 3) = S2 ⊔ S3 := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rintro _ ⟨u, rfl⟩
      have hu : u ∈ PSpace k (m + 2) (q + 2) ⊔ BSpace k (m + 2) (q + 2) ⊔
          TSpace k (m + 2) (q + 2) :=
        sup_PSpace_BSpace_TSpace_eq_top k m (q + 1) ▸ trivial
      obtain ⟨pb, hpb, t, ht, rfl⟩ := Submodule.mem_sup.mp hu
      obtain ⟨p', hp', b', hb', rfl⟩ := Submodule.mem_sup.mp hpb
      obtain ⟨w, rfl⟩ := hp'
      have h0 : opA k (m + 3) (by omega) (q + 2) (opA k (m + 2) (by omega) (q + 1) w) = 0 :=
        LinearMap.congr_fun (opA_comp_opA k (m + 3) (by omega) (q + 1)) w
      simp only [map_add, h0, zero_add]
      exact Submodule.add_mem_sup ⟨b', hb', rfl⟩ ⟨t, ht, rfl⟩
    · rintro _ ⟨b, _, rfl⟩; exact ⟨b, rfl⟩
    · rintro _ ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
  have hdisj : Disjoint S2 S3 := disjoint_RSpace_map_TSpace k (m + 2) (by omega) (q + 1)
  have hdim3 : Module.finrank k S3 = dimT k (m + 2) (q + 2) := by
    have hinj : Function.Injective ((opA k (m + 3) (by omega) (q + 2)).comp
        (opCPair k (m + 2) (by omega) (q + 1))) :=
      opA_comp_opCPair_injective k (m + 3) (by omega) (q + 1)
    have hS3 : S3 = LinearMap.range ((opA k (m + 3) (by omega) (q + 2)).comp
        (opCPair k (m + 2) (by omega) (q + 1))) := by
      ext x; constructor
      · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨u, rfl⟩
      · rintro ⟨u, rfl⟩; exact ⟨_, ⟨u, rfl⟩, rfl⟩
    rw [hS3, LinearMap.finrank_range_of_inj hinj]
    exact (LinearMap.finrank_range_of_inj (opCPair_injective k (m + 2) (by omega) (q + 1))).symm
  have h := Submodule.finrank_sup_add_finrank_inf_eq S2 S3
  rw [hdisj.eq_bot, finrank_bot, add_zero, ← hP_eq, hdim3] at h
  exact h

private lemma dimT_step (m q : ℕ) :
    dimT k (m + 3) (q + 3) =
      (dimP k (m + 2) (q + 2) + dimQ k (m + 2) (q + 2) + dimR k (m + 2) (q + 2)) +
      (dimP k (m + 1) (q + 2) + dimQ k (m + 1) (q + 2)) := by
  dsimp [dimT]
  rw [finrank_TSpace_eq k (m + 3) (q + 3) (by omega) (by omega)]
  change Module.finrank k (KEss k (m + 2) (by omega) (q + 2)) +
      Module.finrank k (KEssTilde k (m + 1) (q + 2)) = _
  rw [finrank_KEss_eq k (m + 2) (q + 2) (by omega) (by omega)]
  cases m with
  | zero =>
    have h1 : Module.finrank k (HEss k 1 (q + 2)) = 0 :=
      finrank_PathE_eq_zero_of_card_gt k (by have := card_pathGenFinset_le 1; omega)
    have hKt : Module.finrank k (KEssTilde k 1 (q + 2)) = 0 := by
      have := Submodule.finrank_le (KEssTilde k 1 (q + 2)); omega
    have hPQ := pqrtDim_one k (q + 2)
    have hp1 : dimP k 1 (q + 2) = 0 := by
      have := congrArg Prod.fst hPQ; simpa [pqrtDim] using this
    have hq1 : dimQ k 1 (q + 2) = 0 := by
      have := congrArg (fun x ↦ x.2.1) hPQ; simpa [pqrtDim] using this
    change dimP k 2 (q + 2) + dimQ k 2 (q + 2) + dimR k 2 (q + 2) +
        Module.finrank k (KEssTilde k 1 (q + 2)) =
      dimP k 2 (q + 2) + dimQ k 2 (q + 2) + dimR k 2 (q + 2) +
        (dimP k 1 (q + 2) + dimQ k 1 (q + 2))
    rw [hKt, hp1, hq1]
  | succ j =>
    rw [finrank_KEssTilde_eq k (j + 2) (q + 2) (by omega) (by omega)]

private lemma RSpace_eq_map_opD (m q : ℕ) :
    RSpace k (m + 3) (q + 3) =
      (((TSpace k (m + 2) (q + 1)).map (mulTopVert k (m + 2) (by omega) (q + 1))) ⊔
        RSpace k (m + 1) (q + 1) ⊔
        ((TSpace k (m + 1) (q + 1)).map (opA k (m + 2) (by omega) (q + 1)))).map
        (opD k (m + 4) (by omega) (q + 2)) := by
  let S1 : Submodule k (HEss k (m + 2) (q + 2)) :=
    (TSpace k (m + 2) (q + 1)).map (mulTopVert k (m + 2) (by omega) (q + 1))
  let S2 : Submodule k (HEss k (m + 2) (q + 2)) := RSpace k (m + 1) (q + 1)
  let S3 : Submodule k (HEss k (m + 2) (q + 2)) :=
    (TSpace k (m + 1) (q + 1)).map (opA k (m + 2) (by omega) (q + 1))
  change RSpace k (m + 3) (q + 3) = (S1 ⊔ S2 ⊔ S3).map (opD k (m + 4) (by omega) (q + 2))
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨⟨u₁, u₂⟩, rfl⟩, rfl⟩
    change opA k (m + 4) (by omega) (q + 3)
      (opB1 k (m + 3) (by omega) (q + 1) u₁ + opB2 k (m + 3) (by omega) (q + 1) u₂) ∈ _
    rw [map_add]
    refine Submodule.add_mem _ ?_ ?_
    · have hu1 : u₁ ∈ PSpace k (m + 2) (q + 1) ⊔ BSpace k (m + 2) (q + 1) ⊔
          TSpace k (m + 2) (q + 1) :=
        sup_PSpace_BSpace_TSpace_eq_top k m q ▸ trivial
      obtain ⟨pb, hpb, t, ht, rfl⟩ := Submodule.mem_sup.mp hu1
      obtain ⟨p', hp', b', hb', rfl⟩ := Submodule.mem_sup.mp hpb
      obtain ⟨w, rfl⟩ := hp'
      have hkillP : opA k (m + 4) (by omega) (q + 3)
          (opB1 k (m + 3) (by omega) (q + 1) (opA k (m + 2) (by omega) q w)) = 0 :=
        opA_opB1_opA_eq_zero k (m + 3) (by omega) q w
      have hkillB : opA k (m + 4) (by omega) (q + 3)
          (opB1 k (m + 3) (by omega) (q + 1) b') = 0 := by
        cases q with
        | zero =>
          rw [show b' = 0 from hb', map_zero, map_zero]
        | succ r =>
          obtain ⟨⟨v₁, v₂⟩, rfl⟩ := hb'
          change opA k (m + 4) (by omega) (r + 4)
            (opB1 k (m + 3) (by omega) (r + 2)
              (opB1 k (m + 2) (by omega) r v₁ + opB2 k (m + 2) (by omega) r v₂)) = 0
          rw [map_add, map_add]
          have h1 : opA k (m + 4) (by omega) (r + 4)
              (opB1 k (m + 3) (by omega) (r + 2) (opB1 k (m + 2) (by omega) r v₁)) = 0 :=
            opA_opB1_opB1_eq_zero k (m + 3) (by omega) r v₁
          have h2 : opA k (m + 4) (by omega) (r + 4)
              (opB1 k (m + 3) (by omega) (r + 2) (opB2 k (m + 2) (by omega) r v₂)) = 0 :=
            opA_opB1_opB2_eq_zero k (m + 3) (by omega) r v₂
          rw [h1, h2, add_zero]
      simp only [map_add, hkillP, hkillB, zero_add]
      rw [opA_opB1_eq_opD_mulTopVert k (m + 3) (by omega) (q + 1) t]
      exact ⟨mulTopVert k (m + 2) (by omega) (q + 1) t,
        Submodule.mem_sup_left (Submodule.mem_sup_left ⟨t, ht, rfl⟩), rfl⟩
    · cases m with
      | zero =>
        cases q with
        | zero =>
          have hu2 : u₂ ∈ PSpace k 1 1 := (finrank_HEss_one_one_and_PSpace k).2 ▸ trivial
          obtain ⟨w, rfl⟩ := hu2
          rw [opA_opB2_opA_eq_zero k 3 (by omega) 0 w]
          exact Submodule.zero_mem _
        | succ r =>
          have h1 : Module.finrank k (HEss k 1 (r + 2)) = 0 :=
            finrank_PathE_eq_zero_of_card_gt k (by have := card_pathGenFinset_le 1; omega)
          have : Subsingleton (HEss k 1 (r + 2)) := Module.finrank_zero_iff.mp h1
          rw [Subsingleton.elim u₂ 0, map_zero, map_zero]
          exact Submodule.zero_mem _
      | succ j =>
        have hu2 : u₂ ∈ PSpace k (j + 2) (q + 1) ⊔ BSpace k (j + 2) (q + 1) ⊔
            TSpace k (j + 2) (q + 1) :=
          sup_PSpace_BSpace_TSpace_eq_top k j q ▸ trivial
        obtain ⟨pb, hpb, t, ht, rfl⟩ := Submodule.mem_sup.mp hu2
        obtain ⟨p', hp', b', hb', rfl⟩ := Submodule.mem_sup.mp hpb
        obtain ⟨w, rfl⟩ := hp'
        have hkillP : opA k (j + 5) (by omega) (q + 3)
            (opB2 k (j + 4) (by omega) (q + 1) (opA k (j + 2) (by omega) q w)) = 0 :=
          opA_opB2_opA_eq_zero k (j + 4) (by omega) q w
        simp only [map_add, hkillP, zero_add]
        rw [opA_opB2_eq_opD_opA k (j + 4) (by omega) (q + 1) b',
          opA_opB2_eq_opD_opA k (j + 4) (by omega) (q + 1) t]
        exact Submodule.add_mem _
          ⟨opA k (j + 3) (by omega) (q + 1) b',
            Submodule.mem_sup_left (Submodule.mem_sup_right ⟨b', hb', rfl⟩), rfl⟩
          ⟨opA k (j + 3) (by omega) (q + 1) t,
            Submodule.mem_sup_right ⟨t, ht, rfl⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s12, hs12, s3, hs3, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨s1, hs1, s2, hs2, rfl⟩ := Submodule.mem_sup.mp hs12
    simp only [map_add]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · obtain ⟨t, _, rfl⟩ := hs1
      have heq : opD k (m + 4) (by omega) (q + 2)
          (mulTopVert k (m + 2) (by omega) (q + 1) t) =
          opA k (m + 4) (by omega) (q + 3) (opB1 k (m + 3) (by omega) (q + 1) t) :=
        (opA_opB1_eq_opD_mulTopVert k (m + 3) (by omega) (q + 1) t).symm
      rw [heq]
      exact ⟨opB1 k (m + 3) (by omega) (q + 1) t, ⟨(t, 0), by simp [opBPair]⟩, rfl⟩
    · obtain ⟨b, _, rfl⟩ := hs2
      have heq : opD k (m + 4) (by omega) (q + 2)
          (opA k (m + 2) (by omega) (q + 1) b) =
          opA k (m + 4) (by omega) (q + 3) (opB2 k (m + 3) (by omega) (q + 1) b) :=
        (opA_opB2_eq_opD_opA k (m + 3) (by omega) (q + 1) b).symm
      rw [heq]
      exact ⟨opB2 k (m + 3) (by omega) (q + 1) b, ⟨(0, b), by simp [opBPair]⟩, rfl⟩
    · obtain ⟨t, _, rfl⟩ := hs3
      have heq : opD k (m + 4) (by omega) (q + 2)
          (opA k (m + 2) (by omega) (q + 1) t) =
          opA k (m + 4) (by omega) (q + 3) (opB2 k (m + 3) (by omega) (q + 1) t) :=
        (opA_opB2_eq_opD_opA k (m + 3) (by omega) (q + 1) t).symm
      rw [heq]
      exact ⟨opB2 k (m + 3) (by omega) (q + 1) t, ⟨(0, t), by simp [opBPair]⟩, rfl⟩

private lemma dimR_step (m q : ℕ) :
    dimR k (m + 3) (q + 3) =
      dimR k (m + 1) (q + 1) + dimT k (m + 2) (q + 1) + dimT k (m + 1) (q + 1) := by
  let S1 : Submodule k (HEss k (m + 2) (q + 2)) :=
    (TSpace k (m + 2) (q + 1)).map (mulTopVert k (m + 2) (by omega) (q + 1))
  let S2 : Submodule k (HEss k (m + 2) (q + 2)) := RSpace k (m + 1) (q + 1)
  let S3 : Submodule k (HEss k (m + 2) (q + 2)) :=
    (TSpace k (m + 1) (q + 1)).map (opA k (m + 2) (by omega) (q + 1))
  have hS1_le_B : S1 ≤ BSpace k (m + 2) (q + 2) := by
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨(u.fst.val, u.snd.val), ?_⟩
    simpa [LinearMap.comp_apply] using (mulTopVert_comp_opCPair k (m + 2) (by omega) q u).symm
  have hS2_le_P : S2 ≤ PSpace k (m + 2) (q + 2) := by
    rintro _ ⟨b, _, rfl⟩; exact ⟨b, rfl⟩
  have hS3_le_P : S3 ≤ PSpace k (m + 2) (q + 2) := by
    rintro _ ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
  have hdimD : Module.finrank k (RSpace k (m + 3) (q + 3)) =
      Module.finrank k (↥(S1 ⊔ S2 ⊔ S3)) := by
    have hmap : RSpace k (m + 3) (q + 3) =
        LinearMap.range ((opD k (m + 4) (by omega) (q + 2)).domRestrict (S1 ⊔ S2 ⊔ S3)) := by
      rw [RSpace_eq_map_opD k m q]; ext x; constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
      · rintro ⟨⟨y, hy⟩, rfl⟩; exact ⟨y, hy, rfl⟩
    rw [hmap]
    exact LinearMap.finrank_range_of_inj fun a b hab ↦
      Subtype.ext (opD_injective k (m + 4) (by omega) (q + 2) hab)
  have hdim1 : Module.finrank k S1 = dimT k (m + 2) (q + 1) := by
    let f := (mulTopVert k (m + 2) (by omega) (q + 1)).comp (opCPair k (m + 2) (by omega) q)
    have hinj : Function.Injective f := fun u v huv ↦ by
      have h1 : opBPair k (m + 2) (by omega) q (u.fst.val, u.snd.val) =
          opBPair k (m + 2) (by omega) q (v.fst.val, v.snd.val) := by
        rw [← mulTopVert_comp_opCPair k (m + 2) (by omega) q u,
          ← mulTopVert_comp_opCPair k (m + 2) (by omega) q v]
        exact huv
      have h2 := opBPair_injective k (m + 2) (by omega) q h1
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h2)) (Subtype.ext (congrArg Prod.snd h2))
    have hS1 : S1 = LinearMap.range f := by
      ext x; constructor
      · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨u, rfl⟩
      · rintro ⟨u, rfl⟩; exact ⟨_, ⟨u, rfl⟩, rfl⟩
    rw [hS1, LinearMap.finrank_range_of_inj hinj]
    exact (LinearMap.finrank_range_of_inj (opCPair_injective k (m + 2) (by omega) q)).symm
  have hdim3_and_disj23 :
      Module.finrank k S3 = dimT k (m + 1) (q + 1) ∧ Disjoint S2 S3 := by
    cases m with
    | zero =>
      have hS3 : S3 = ⊥ := Submodule.map_bot _
      have hT0 : TSpace k 1 (q + 1) = ⊥ := rfl
      refine ⟨?_, ?_⟩
      · exact (Submodule.finrank_eq_zero.mpr hS3).trans (Submodule.finrank_eq_zero.mpr hT0).symm
      · rw [hS3]; exact disjoint_bot_right
    | succ j =>
      have hdisj := disjoint_RSpace_map_TSpace k (j + 2) (by omega) q
      have hinj : Function.Injective ((opA k (j + 3) (by omega) (q + 1)).comp
          (opCPair k (j + 2) (by omega) q)) :=
        opA_comp_opCPair_injective k (j + 3) (by omega) q
      have hS3 : S3 = LinearMap.range ((opA k (j + 3) (by omega) (q + 1)).comp
          (opCPair k (j + 2) (by omega) q)) := by
        ext x; constructor
        · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨u, rfl⟩
        · rintro ⟨u, rfl⟩; exact ⟨_, ⟨u, rfl⟩, rfl⟩
      refine ⟨?_, hdisj⟩
      rw [hS3, LinearMap.finrank_range_of_inj hinj]
      exact (LinearMap.finrank_range_of_inj (opCPair_injective k (j + 2) (by omega) q)).symm
  have hdisj123 : Disjoint S1 (S2 ⊔ S3) :=
    (disjoint_PSpace_BSpace_of_finrank k (m + 2) (q + 2) (by omega) (by omega)).symm.mono
      hS1_le_B (sup_le hS2_le_P hS3_le_P)
  have hassoc : S1 ⊔ S2 ⊔ S3 = S1 ⊔ (S2 ⊔ S3) := sup_assoc S1 S2 S3
  have ha := Submodule.finrank_sup_add_finrank_inf_eq S1 (S2 ⊔ S3)
  have hb := Submodule.finrank_sup_add_finrank_inf_eq S2 S3
  rw [hdisj123.eq_bot, finrank_bot, add_zero, ← hassoc] at ha
  rw [hdim3_and_disj23.2.eq_bot, finrank_bot, add_zero, hdim3_and_disj23.1] at hb
  have hS2 : Module.finrank k S2 = dimR k (m + 1) (q + 1) := rfl
  rw [hS2] at hb
  rw [dimR, hdimD, ha, hdim1, hb]
  ring

/-! ### Main recurrence theorem (Theorem 3.10) -/

/-- Exact match between the geometric dimension tuple `(dim P, dim Q, dim R, dim T)`
and the combinatorial recurrence `pathPQRT n p` over any field `k`. -/
theorem pqrtDim_eq_pathPQRT (n p : ℕ) : pqrtDim k n p = pathPQRT n p := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    match n with
    | 0 => exact (pqrtDim_zero_left k p).trans (pathPQRT_zero_left p).symm
    | 1 =>
      rw [pqrtDim_one k p]
      cases p with
      | zero => simp
      | succ r => cases r <;> simp
    | 2 =>
      rw [pqrtDim_two k p]
      cases p with
      | zero => simp
      | succ r =>
        cases r with
        | zero => simp
        | succ r =>
          cases r with
          | zero => simp
          | succ r => cases r <;> simp
    | m + 3 =>
      match p with
      | 0 => simpa using pqrtDim_zero_right k (m + 3)
      | 1 => simpa using pqrtDim_ge_three_one k (m + 3) (by omega)
      | 2 =>
        rw [pqrtDim_ge_three_two k (m + 3) (by omega)]
        cases m <;> simp
      | q + 3 =>
        have h11 := ih (m + 2) (by omega) (q + 2)
        have h12 := ih (m + 2) (by omega) (q + 1)
        have h21 := ih (m + 1) (by omega) (q + 2)
        have h22 := ih (m + 1) (by omega) (q + 1)
        have hP : dimP k (m + 3) (q + 3) =
            dimR k (m + 2) (q + 2) + dimT k (m + 2) (q + 2) := dimP_step k m q
        have hT : dimT k (m + 3) (q + 3) =
            (dimP k (m + 2) (q + 2) + dimQ k (m + 2) (q + 2) + dimR k (m + 2) (q + 2)) +
            (dimP k (m + 1) (q + 2) + dimQ k (m + 1) (q + 2)) := dimT_step k m q
        have hR : dimR k (m + 3) (q + 3) =
            dimR k (m + 1) (q + 1) + dimT k (m + 2) (q + 1) + dimT k (m + 1) (q + 1) :=
          dimR_step k m q
        have hB : Module.finrank k (BSpace k (m + 3) (q + 3)) =
            Module.finrank k (HEss k (m + 2) (q + 1)) +
              Module.finrank k (HEss k (m + 1) (q + 1)) :=
          finrank_BSpace_eq k (m + 3) (q + 3) (by omega) (by omega)
        have hQR := dimB_eq_add k (m + 3) (q + 3)
        have hH12 := finrank_HEss_eq_pqrt k (m + 2) (q + 1) (by omega) (by omega)
        have hH22 : Module.finrank k (HEss k (m + 1) (q + 1)) =
            dimP k (m + 1) (q + 1) + dimQ k (m + 1) (q + 1) +
              dimR k (m + 1) (q + 1) + dimT k (m + 1) (q + 1) := by
          cases m with
          | zero =>
            have h1 := pqrtDim_one k (q + 1)
            cases q with
            | zero =>
              have h11' := (finrank_HEss_one_one_and_PSpace k).1
              simp only [pqrtDim, Prod.mk.injEq, ite_true] at h1
              obtain ⟨hp, hq, hr, ht⟩ := h1
              change Module.finrank k (HEss k 1 1) =
                dimP k 1 1 + dimQ k 1 1 + dimR k 1 1 + dimT k 1 1
              rw [h11', hp, hq, hr, ht]
            | succ r =>
              have h0 : Module.finrank k (HEss k 1 (r + 2)) = 0 :=
                finrank_PathE_eq_zero_of_card_gt k (by have := card_pathGenFinset_le 1; omega)
              simp only [pqrtDim, Prod.mk.injEq, show r + 2 ≠ 1 by omega, ite_false] at h1
              obtain ⟨hp, hq, hr, ht⟩ := h1
              change Module.finrank k (HEss k 1 (r + 2)) =
                dimP k 1 (r + 2) + dimQ k 1 (r + 2) + dimR k 1 (r + 2) + dimT k 1 (r + 2)
              rw [h0, hp, hq, hr, ht]
          | succ j => exact finrank_HEss_eq_pqrt k (j + 2) (q + 1) (by omega) (by omega)
        have hQ : dimQ k (m + 3) (q + 3) =
            dimP k (m + 2) (q + 1) + dimP k (m + 1) (q + 1) +
              dimQ k (m + 2) (q + 1) + dimQ k (m + 1) (q + 1) + dimR k (m + 2) (q + 1) := by
          omega
        change (dimP k (m + 3) (q + 3), dimQ k (m + 3) (q + 3),
          dimR k (m + 3) (q + 3), dimT k (m + 3) (q + 3)) = _
        rw [pathPQRT, ← h11, ← h12, ← h21, ← h22]
        dsimp only [pqrtDim]
        rw [hP, hQ, hR, hT]
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (by dsimp only; omega)))

end DaniMainkar.PathGraphs

namespace DaniMainkar

open PathGraphs

/-- Theorem 3.10 of `arXiv:2611.17014v2`: for all `n ≥ 1` and `p ≥ 1` over any field `k`,
the essential Betti number `β_p(P_n)` equals `pathEssBettiRec n p`. -/
theorem pathEssBetti_eq_rec (k : Type) [Field k] (n p : ℕ) (hn : 1 ≤ n) (hp : 1 ≤ p) :
    essentialBetti k (SimpleGraph.pathGraph n) p = pathEssBettiRec n p := by
  rw [essentialBetti_pathGraph_eq_finrank_HEss k n p]
  have heq := pqrtDim_eq_pathPQRT k n p
  have hsum : Module.finrank k (HEss k n p) =
      dimP k n p + dimQ k n p + dimR k n p + dimT k n p := by
    by_cases hn1 : n = 1
    · subst hn1
      have h1 := pqrtDim_one k p
      cases p with
      | zero => omega
      | succ r =>
        cases r with
        | zero =>
          simp only [pqrtDim, Prod.mk.injEq, ite_true] at h1
          obtain ⟨hp', hq', hr', ht'⟩ := h1
          rw [(finrank_HEss_one_one_and_PSpace k).1, hp', hq', hr', ht']
        | succ r =>
          have h0 : Module.finrank k (HEss k 1 (r + 2)) = 0 :=
            finrank_PathE_eq_zero_of_card_gt k (by have := card_pathGenFinset_le 1; omega)
          simp only [pqrtDim, Prod.mk.injEq, show r + 2 ≠ 1 by omega, ite_false] at h1
          obtain ⟨hp', hq', hr', ht'⟩ := h1
          rw [h0, hp', hq', hr', ht']
    · exact finrank_HEss_eq_pqrt k n p (by omega) hp
  rw [hsum, pathEssBettiRec_eq_sum]
  simp only [pathP, pathQ, pathR, pathT, ← heq, pqrtDim]

end DaniMainkar
