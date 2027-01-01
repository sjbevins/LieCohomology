/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.Hypergraph.DisjointUnionSign
public import LieCohomology.Hypergraph.LowDegree
public import LieCohomology.Hypergraph.GraphBridge
public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.KunnethEngine

/-!
# Disjoint union Künneth formula and Pouseele–Tirao `b_2` specialization (Aldi–Bevins 2024)

Completes Aldi–Bevins (2024), *2-step nilpotent `L_∞`-algebras and Hypergraphs*
(`arXiv:2212.13608`, *JPAA* **228**(6), 2024, 107593):

1. `Hypergraph.hyperBetti_disjointUnion`: Künneth formula
   `b_n(G₁ + G₂) = ∑_{p=0}^n b_p(G₁) * b_{n-p}(G₂)` for finite hypergraphs without `1`-edges over
   an arbitrary field `k` (via `LieModule.Cohomology.kunneth_finrank`).
2. `Hypergraph.hyperBetti_two_ofSimpleGraph_eq_pouseeleTirao` (Example 30): specializing
   `hyperBetti_minEdgeCard_of_isUniform` to `N = 2` recovers Pouseele–Tirao's formula for `b_2(G)`.
-/

@[expose] public section

universe u

open scoped TensorProduct

namespace Hypergraph

private lemma tcast_tmul_single {k : Type u} [Field k]
    {V₁ V₂ : Type u}
    {G₁ : SimpleHypergraph V₁} {G₂ : SimpleHypergraph V₂}
    {p q₁ q₂ : ℕ} (hq : q₁ = q₂) (m₁ : MCCochainIdx G₁ p) (m₂ : MCMonomial G₂)
    (h1 : m₂.deg = q₁) (h2 : m₂.deg = q₂) :
    LieModule.Cohomology.tcast (k := k)
      (C₁ := MCCochain k G₁) (C₂ := MCCochain k G₂) rfl hq
      (Finsupp.single m₁ (1 : k) ⊗ₜ[k] Finsupp.single (⟨m₂, h1⟩ : MCCochainIdx G₂ q₁) (1 : k)) =
    Finsupp.single m₁ (1 : k) ⊗ₜ[k] Finsupp.single (⟨m₂, h2⟩ : MCCochainIdx G₂ q₂) (1 : k) := by
  subst hq; rfl

private lemma edgeDec_le_one {V : Type u} {G : SimpleHypergraph V}
    (m : MCMonomial G) (e e' : G.Edge) (h : Even e'.val.card) :
    edgeDec m.edges e e' ≤ 1 := by
  rw [edgeDec_apply]; exact le_trans (Nat.sub_le _ _) (m.even_le_one e' h)

/-! ### 3. Künneth formula for disjoint unions -/

section Kunneth

variable {V₁ V₂ : Type u} [LinearOrder V₁] [LinearOrder V₂]

private noncomputable def disjointUnionIdxEquiv
    (G₁ : SimpleHypergraph V₁) (G₂ : SimpleHypergraph V₂) (m : ℕ) :
    (Σ p : Fin (m + 1), MCCochainIdx G₁ p.val × MCCochainIdx G₂ (m - p.val)) ≃
      MCCochainIdx (G₁.disjointUnion G₂) m :=
  let toF : (Σ p : Fin (m + 1), MCCochainIdx G₁ p.val × MCCochainIdx G₂ (m - p.val)) →
      MCCochainIdx (G₁.disjointUnion G₂) m :=
    fun ⟨_, m₁, m₂⟩ ↦ ⟨mergeMonomial G₁ G₂ m₁.val m₂.val, by
      rw [deg_mergeMonomial, m₁.property, m₂.property]; omega⟩
  have hinj : Function.Injective toF := by
    rintro ⟨p₁, ⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨p₂, ⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ hEq
    have hv : inlFinset a₁.verts ∪ inrFinset b₁.verts =
        inlFinset a₂.verts ∪ inrFinset b₂.verts :=
      congrArg (fun x : MCCochainIdx (G₁.disjointUnion G₂) m ↦ x.val.verts) hEq
    have haV : a₁.verts = a₂.verts := by
      ext v; simpa using Finset.ext_iff.mp hv (toLex (Sum.inl v))
    have hbV : b₁.verts = b₂.verts := by
      ext v; simpa using Finset.ext_iff.mp hv (toLex (Sum.inr v))
    have he : (mergeMonomial G₁ G₂ a₁ b₁).edges = (mergeMonomial G₁ G₂ a₂ b₂).edges :=
      congrArg (fun x : MCCochainIdx (G₁.disjointUnion G₂) m ↦ x.val.edges) hEq
    have haE : a₁.edges = a₂.edges := by
      ext e₁; simpa [mergeMonomial] using
        DFunLike.congr_fun he ((disjointUnionEdgeEquiv G₁ G₂).symm (Sum.inl e₁))
    have hbE : b₁.edges = b₂.edges := by
      ext e₂; simpa [mergeMonomial] using
        DFunLike.congr_fun he ((disjointUnionEdgeEquiv G₁ G₂).symm (Sum.inr e₂))
    have ha_eq : a₁ = a₂ := MCMonomial.ext haV haE
    have hb_eq : b₁ = b₂ := MCMonomial.ext hbV hbE
    have hp_eq : p₁ = p₂ := Fin.ext (ha₁.symm.trans (by rw [ha_eq, ha₂]))
    subst hp_eq; subst ha_eq; subst hb_eq; rfl
  have hsurj : Function.Surjective toF := by
    classical
    rintro ⟨⟨S, μ, hev⟩, hdeg⟩
    let S₁ : Finset V₁ := S.biUnion fun x ↦ match ofLex x with | Sum.inl v => {v} | Sum.inr _ => ∅
    let S₂ : Finset V₂ := S.biUnion fun x ↦ match ofLex x with | Sum.inl _ => ∅ | Sum.inr v => {v}
    have hS : inlFinset S₁ ∪ inrFinset S₂ = S := by
      ext x; cases hox : ofLex x with
      | inl v =>
        have hx : x = toLex (Sum.inl v) := by rw [← hox, toLex_ofLex]
        rw [hx]; simp only [Finset.mem_union, mem_inlFinset_inl, not_mem_inrFinset_inl,
          or_false, S₁, Finset.mem_biUnion]
        constructor
        · rintro ⟨y, hy, hay⟩
          cases hoy : ofLex y with
          | inl w =>
            simp only [hoy, Finset.mem_singleton] at hay
            have : y = toLex (Sum.inl v) := by rw [hay, ← hoy, toLex_ofLex]
            rwa [← this]
          | inr _ => simp [hoy] at hay
        · intro hmem; exact ⟨toLex (Sum.inl v), hmem, by simp⟩
      | inr v =>
        have hx : x = toLex (Sum.inr v) := by rw [← hox, toLex_ofLex]
        rw [hx]; simp only [Finset.mem_union, not_mem_inlFinset_inr, mem_inrFinset_inr,
          false_or, S₂, Finset.mem_biUnion]
        constructor
        · rintro ⟨y, hy, hay⟩
          cases hoy : ofLex y with
          | inl _ => simp [hoy] at hay
          | inr w =>
            simp only [hoy, Finset.mem_singleton] at hay
            have : y = toLex (Sum.inr v) := by rw [hay, ← hoy, toLex_ofLex]
            rwa [← this]
        · intro hmem; exact ⟨toLex (Sum.inr v), hmem, by simp⟩
    let μ₁ : G₁.Edge →₀ ℕ := μ.comapDomain
      (fun e₁ ↦ (disjointUnionEdgeEquiv G₁ G₂).symm (Sum.inl e₁))
      (fun _ _ _ _ h ↦ Sum.inl.inj ((disjointUnionEdgeEquiv G₁ G₂).symm.injective h))
    let μ₂ : G₂.Edge →₀ ℕ := μ.comapDomain
      (fun e₂ ↦ (disjointUnionEdgeEquiv G₁ G₂).symm (Sum.inr e₂))
      (fun _ _ _ _ h ↦ Sum.inr.inj ((disjointUnionEdgeEquiv G₁ G₂).symm.injective h))
    let m₁ : MCMonomial G₁ := ⟨S₁, μ₁, fun e₁ hev1 ↦
      hev _ (by simpa [card_inlFinset] using hev1)⟩
    let m₂ : MCMonomial G₂ := ⟨S₂, μ₂, fun e₂ hev2 ↦
      hev _ (by simpa [card_inrFinset] using hev2)⟩
    have hmerge : mergeMonomial G₁ G₂ m₁ m₂ = ⟨S, μ, hev⟩ := by
      apply MCMonomial.ext hS; ext e
      cases hd : disjointUnionEdgeEquiv G₁ G₂ e with
      | inl e₁ =>
        change (match disjointUnionEdgeEquiv G₁ G₂ e with
          | Sum.inl a => μ₁ a | Sum.inr a => μ₂ a) = μ e
        rw [hd]; exact congrArg μ ((disjointUnionEdgeEquiv G₁ G₂).symm_apply_eq.mpr hd.symm)
      | inr e₂ =>
        change (match disjointUnionEdgeEquiv G₁ G₂ e with
          | Sum.inl a => μ₁ a | Sum.inr a => μ₂ a) = μ e
        rw [hd]; exact congrArg μ ((disjointUnionEdgeEquiv G₁ G₂).symm_apply_eq.mpr hd.symm)
    have hdeg_sum : m₁.deg + m₂.deg = m := by
      have := deg_mergeMonomial G₁ G₂ m₁ m₂; rw [hmerge] at this; linarith
    refine ⟨⟨⟨m₁.deg, by omega⟩, ⟨m₁, rfl⟩, ⟨m₂, show m₂.deg = m - m₁.deg by omega⟩⟩,
      Subtype.ext hmerge⟩
  Equiv.ofBijective toF ⟨hinj, hsurj⟩

private noncomputable def duSgn (k : Type u) [Field k]
    {V₁ V₂ : Type u} {G₁ : SimpleHypergraph V₁} {G₂ : SimpleHypergraph V₂}
    (m₁ : MCMonomial G₁) (m₂ : MCMonomial G₂) : k :=
  (-1 : k) ^ (m₂.verts.card * evenEdgeCard m₁.edges)

private lemma duSgn_sq (k : Type u) [Field k]
    {V₁ V₂ : Type u} {G₁ : SimpleHypergraph V₁} {G₂ : SimpleHypergraph V₂}
    (m₁ : MCMonomial G₁) (m₂ : MCMonomial G₂) :
    duSgn k m₁ m₂ * duSgn k m₁ m₂ = 1 := by
  dsimp only [duSgn]; rw [← pow_add, ← two_mul, pow_mul]; norm_num

private noncomputable def duTensorEquiv (k : Type u) [Field k]
    (G₁ : SimpleHypergraph V₁) (G₂ : SimpleHypergraph V₂) (m : ℕ) :
    (∀ p : Fin (m + 1), MCCochain k G₁ p.val ⊗[k] MCCochain k G₂ (m - p.val)) ≃ₗ[k]
      MCCochain k (G₁.disjointUnion G₂) m :=
  let b₁ (p : ℕ) : Module.Basis (MCCochainIdx G₁ p) k (MCCochain k G₁ p) :=
    Finsupp.basisSingleOne
  let b₂ (q : ℕ) : Module.Basis (MCCochainIdx G₂ q) k (MCCochain k G₂ q) :=
    Finsupp.basisSingleOne
  let toF : (∀ p : Fin (m + 1), MCCochain k G₁ p.val ⊗[k] MCCochain k G₂ (m - p.val)) →ₗ[k]
      MCCochain k (G₁.disjointUnion G₂) m :=
    LinearMap.lsum k (fun p : Fin (m + 1) ↦
      MCCochain k G₁ p.val ⊗[k] MCCochain k G₂ (m - p.val)) k fun p ↦
      ((b₁ p.val).tensorProduct (b₂ (m - p.val))).constr k fun ⟨m₁, m₂⟩ ↦
        duSgn k m₁.val m₂.val •
          Finsupp.single (disjointUnionIdxEquiv G₁ G₂ m ⟨p, m₁, m₂⟩) (1 : k)
  let invF : MCCochain k (G₁.disjointUnion G₂) m →ₗ[k]
      (∀ p : Fin (m + 1), MCCochain k G₁ p.val ⊗[k] MCCochain k G₂ (m - p.val)) :=
    Finsupp.lsum k fun x ↦ LinearMap.toSpanSingleton k _ <|
      let ⟨p, m₁, m₂⟩ := (disjointUnionIdxEquiv G₁ G₂ m).symm x
      Pi.single p (duSgn k m₁.val m₂.val •
        (Finsupp.single m₁ (1 : k) ⊗ₜ[k] Finsupp.single m₂ (1 : k)))
  have htoF_single : ∀ (p : Fin (m + 1))
      (u : MCCochain k G₁ p.val ⊗[k] MCCochain k G₂ (m - p.val)),
      toF (Pi.single p u) =
        (((b₁ p.val).tensorProduct (b₂ (m - p.val))).constr k fun ⟨m₁, m₂⟩ ↦
          duSgn k m₁.val m₂.val •
            Finsupp.single (disjointUnionIdxEquiv G₁ G₂ m ⟨p, m₁, m₂⟩) (1 : k)) u :=
    fun p u ↦ by
      dsimp only [toF]
      rw [LinearMap.lsum_apply, LinearMap.sum_apply, Finset.sum_eq_single p]
      · simp
      · intro q _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ p) h
  LinearEquiv.ofLinearMap toF invF
    (Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring <| by
      change toF (invF (Finsupp.single x (1 : k))) = Finsupp.single x (1 : k)
      dsimp only [invF]; rw [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]
      rcases h : (disjointUnionIdxEquiv G₁ G₂ m).symm x with ⟨p, m₁, m₂⟩
      have hx : disjointUnionIdxEquiv G₁ G₂ m ⟨p, m₁, m₂⟩ = x := by
        have := (disjointUnionIdxEquiv G₁ G₂ m).apply_symm_apply x; rwa [h] at this
      rw [htoF_single, map_smul,
        show (Finsupp.single m₁ (1 : k) ⊗ₜ[k] Finsupp.single m₂ (1 : k)) =
          ((b₁ p.val).tensorProduct (b₂ (m - p.val))) (m₁, m₂) by
            simp [b₁, b₂, Module.Basis.tensorProduct_apply],
        Module.Basis.constr_basis]
      dsimp only; rw [hx, smul_smul, duSgn_sq, one_smul])
    (LinearMap.pi_ext' fun p ↦ ((b₁ p.val).tensorProduct (b₂ (m - p.val))).ext fun ⟨m₁, m₂⟩ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.single_apply,
        Module.Basis.tensorProduct_apply]
      have hb1 : b₁ p.val m₁ = Finsupp.single m₁ (1 : k) := by simp [b₁]
      have hb2 : b₂ (m - p.val) m₂ = Finsupp.single m₂ (1 : k) := by simp [b₂]
      rw [hb1, hb2, htoF_single,
        show (Finsupp.single m₁ (1 : k) ⊗ₜ[k] Finsupp.single m₂ (1 : k)) =
          ((b₁ p.val).tensorProduct (b₂ (m - p.val))) (m₁, m₂) by
            simp [b₁, b₂, Module.Basis.tensorProduct_apply],
        Module.Basis.constr_basis, map_smul]
      dsimp only [invF]
      rw [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul,
        (disjointUnionIdxEquiv G₁ G₂ m).symm_apply_apply]
      dsimp only; rw [← Pi.single_smul, smul_smul, duSgn_sq, one_smul,
        ← hb1, ← hb2, ← Module.Basis.tensorProduct_apply])

private lemma duTensorEquiv_single (k : Type u) [Field k]
    (G₁ : SimpleHypergraph V₁) (G₂ : SimpleHypergraph V₂)
    (m : ℕ) (p : Fin (m + 1)) (m₁ : MCCochainIdx G₁ p.val) (m₂ : MCCochainIdx G₂ (m - p.val)) :
    duTensorEquiv k G₁ G₂ m
      (Pi.single p (Finsupp.single m₁ (1 : k) ⊗ₜ[k] Finsupp.single m₂ (1 : k))) =
      duSgn k m₁.val m₂.val •
        Finsupp.single (disjointUnionIdxEquiv G₁ G₂ m ⟨p, m₁, m₂⟩) (1 : k) := by
  let b₁ : Module.Basis (MCCochainIdx G₁ p.val) k (MCCochain k G₁ p.val) :=
    Finsupp.basisSingleOne
  let b₂ : Module.Basis (MCCochainIdx G₂ (m - p.val)) k (MCCochain k G₂ (m - p.val)) :=
    Finsupp.basisSingleOne
  change (LinearMap.lsum k (fun q : Fin (m + 1) ↦
      MCCochain k G₁ q.val ⊗[k] MCCochain k G₂ (m - q.val)) k _)
    (Pi.single p (Finsupp.single m₁ (1 : k) ⊗ₜ[k] Finsupp.single m₂ (1 : k))) = _
  rw [LinearMap.lsum_apply, LinearMap.sum_apply, Finset.sum_eq_single p]
  · simp only [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same]
    rw [show (Finsupp.single m₁ (1 : k) ⊗ₜ[k] Finsupp.single m₂ (1 : k)) =
        (b₁.tensorProduct b₂) (m₁, m₂) by
          simp [b₁, b₂, Module.Basis.tensorProduct_apply], Module.Basis.constr_basis]
  · intro q _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact absurd (Finset.mem_univ p) h

private lemma duTensorDiff_single (k : Type u) [Field k]
    (G₁ : SimpleHypergraph V₁) (G₂ : SimpleHypergraph V₂)
    (m : ℕ) (p : Fin (m + 1)) (m₁ : MCCochainIdx G₁ p.val) (m₂ : MCCochainIdx G₂ (m - p.val)) :
    let r1 : Fin (m + 2) := ⟨p.val + 1, by omega⟩
    let r2 : Fin (m + 2) := ⟨p.val, by omega⟩
    LieModule.Cohomology.tensorDiff (mcDiff k G₁) (mcDiff k G₂) m
      (Pi.single p (Finsupp.single m₁ (1 : k) ⊗ₜ[k] Finsupp.single m₂ (1 : k))) =
      Pi.single (M := fun q : Fin (m + 2) ↦
          MCCochain k G₁ q.val ⊗[k] MCCochain k G₂ (m + 1 - q.val))
        r1 (LieModule.Cohomology.tcast (k := k) rfl (by dsimp only [r1]; omega)
          (mcDiffBasis k G₁ m₁ ⊗ₜ[k] Finsupp.single m₂ (1 : k))) +
      Pi.single (M := fun q : Fin (m + 2) ↦
          MCCochain k G₁ q.val ⊗[k] MCCochain k G₂ (m + 1 - q.val))
        r2 ((-1 : k) ^ p.val •
          LieModule.Cohomology.tcast (k := k) rfl (by dsimp only [r2]; omega)
            (Finsupp.single m₁ (1 : k) ⊗ₜ[k] mcDiffBasis k G₂ m₂)) := by
  intro r1 r2
  have hr1_eq : m - p.val = m + 1 - r1.val := by dsimp only [r1]; omega
  have hr2_eq : m - p.val + 1 = m + 1 - r2.val := by dsimp only [r2]; omega
  have ht1 : ∀ (q : Fin (m + 2)),
      (if h : 0 < q.val then
        LieModule.Cohomology.tcast (k := k) (by omega : q.val - 1 + 1 = q.val)
          (by omega : m - (q.val - 1) = m + 1 - q.val)
          (TensorProduct.map (mcDiff k G₁ (q.val - 1)) LinearMap.id
            (Pi.single (M := fun i : Fin (m + 1) ↦
                MCCochain k G₁ i.val ⊗[k] MCCochain k G₂ (m - i.val))
              p (Finsupp.single m₁ (1 : k) ⊗ₜ[k] Finsupp.single m₂ (1 : k))
              ⟨q.val - 1, by omega⟩))
       else 0) =
      Pi.single (M := fun q : Fin (m + 2) ↦
          MCCochain k G₁ q.val ⊗[k] MCCochain k G₂ (m + 1 - q.val))
        r1 (LieModule.Cohomology.tcast (k := k) rfl hr1_eq
          (mcDiffBasis k G₁ m₁ ⊗ₜ[k] Finsupp.single m₂ (1 : k))) q := by
    intro q
    by_cases hq : q = r1
    · subst hq
      have hpos : 0 < r1.val := by dsimp only [r1]; omega
      rw [dite_eq_left hpos, Pi.single_eq_same]
      have haux : ∀ (a s : ℕ) (x : MCCochain k G₁ a) (y : MCCochain k G₂ s),
          TensorProduct.map (mcDiff k G₁ a) LinearMap.id (x ⊗ₜ[k] y) =
            mcDiff k G₁ a x ⊗ₜ[k] y := fun _ _ _ _ ↦ rfl
      change LieModule.Cohomology.tcast (k := k) rfl hr1_eq
        (TensorProduct.map (mcDiff k G₁ p.val) LinearMap.id
          (Pi.single (M := fun i : Fin (m + 1) ↦
            MCCochain k G₁ i.val ⊗[k] MCCochain k G₂ (m - i.val))
            p (Finsupp.single m₁ (1 : k) ⊗ₜ[k] Finsupp.single m₂ (1 : k)) p)) = _
      rw [Pi.single_eq_same, haux, mcDiff_single, one_smul]
    · rw [Pi.single_eq_of_ne hq]
      by_cases h0 : 0 < q.val
      · rw [dite_eq_left h0]
        have hne : (⟨q.val - 1, by omega⟩ : Fin (m + 1)) ≠ p :=
          fun h ↦ hq (Fin.ext (by
            have hval : q.val - 1 = p.val := congrArg Fin.val h
            dsimp only [r1]; omega))
        rw [Pi.single_eq_of_ne hne, map_zero, map_zero]
      · rw [dite_eq_right h0]
  have ht2 : ∀ (q : Fin (m + 2)),
      (if h : q.val ≤ m then
        (-1 : k) ^ q.val •
          LieModule.Cohomology.tcast (k := k) rfl (by omega : m - q.val + 1 = m + 1 - q.val)
            (TensorProduct.map LinearMap.id (mcDiff k G₂ (m - q.val))
              (Pi.single (M := fun i : Fin (m + 1) ↦
                  MCCochain k G₁ i.val ⊗[k] MCCochain k G₂ (m - i.val))
                p (Finsupp.single m₁ (1 : k) ⊗ₜ[k] Finsupp.single m₂ (1 : k))
                ⟨q.val, by omega⟩))
       else 0) =
      Pi.single (M := fun q : Fin (m + 2) ↦
          MCCochain k G₁ q.val ⊗[k] MCCochain k G₂ (m + 1 - q.val))
        r2 ((-1 : k) ^ p.val •
          LieModule.Cohomology.tcast (k := k) rfl hr2_eq
            (Finsupp.single m₁ (1 : k) ⊗ₜ[k] mcDiffBasis k G₂ m₂)) q := by
    intro q
    by_cases hq : q = r2
    · subst hq
      have hle : r2.val ≤ m := by dsimp only [r2]; omega
      rw [dite_eq_left hle, Pi.single_eq_same]
      have haux2 : ∀ (a s : ℕ) (x : MCCochain k G₁ a) (y : MCCochain k G₂ s),
          TensorProduct.map LinearMap.id (mcDiff k G₂ s) (x ⊗ₜ[k] y) =
            x ⊗ₜ[k] mcDiff k G₂ s y := fun _ _ _ _ ↦ rfl
      have hlhs : (-1 : k) ^ r2.val • LieModule.Cohomology.tcast (k := k)
          (C₁ := MCCochain k G₁) (C₂ := MCCochain k G₂) rfl hr2_eq
          (TensorProduct.map LinearMap.id (mcDiff k G₂ (m - r2.val))
            (Finsupp.single m₁ (1 : k) ⊗ₜ[k] Finsupp.single m₂ (1 : k))) =
        (-1 : k) ^ p.val • LieModule.Cohomology.tcast (k := k)
          (C₁ := MCCochain k G₁) (C₂ := MCCochain k G₂) rfl hr2_eq
          (Finsupp.single m₁ (1 : k) ⊗ₜ[k] mcDiffBasis k G₂ m₂) := by
        rw [haux2, mcDiff_single, one_smul]
      rw [Pi.single_eq_same]; exact hlhs
    · rw [Pi.single_eq_of_ne hq]
      by_cases hle : q.val ≤ m
      · rw [dite_eq_left hle]
        have hne : (⟨q.val, by omega⟩ : Fin (m + 1)) ≠ p :=
          fun h ↦ hq (Fin.ext (by
            have := congrArg Fin.val h; dsimp only [r2]; exact this))
        rw [Pi.single_eq_of_ne hne, map_zero, map_zero, smul_zero]
      · rw [dite_eq_right hle]
  funext q
  exact congrArg₂ (· + ·) (ht1 q) (ht2 q)

private lemma duTensor_sum_left (k : Type u) [Field k]
    (G₁ : SimpleHypergraph V₁) (G₂ : SimpleHypergraph V₂)
    (m : ℕ) (p : Fin (m + 1)) (m₁ : MCCochainIdx G₁ p.val) (m₂ : MCCochainIdx G₂ (m - p.val)) :
    let r1 : Fin (m + 2) := ⟨p.val + 1, by omega⟩
    duTensorEquiv k G₁ G₂ (m + 1)
      (Pi.single (M := fun q : Fin (m + 2) ↦
          MCCochain k G₁ q.val ⊗[k] MCCochain k G₂ (m + 1 - q.val))
        r1 (LieModule.Cohomology.tcast (k := k) rfl (by dsimp only [r1]; omega)
          (mcDiffBasis k G₁ m₁ ⊗ₜ[k] Finsupp.single m₂ (1 : k)))) =
      m₁.val.edges.support.attach.sum fun ⟨e₁, he₁⟩ ↦
        if hd : Disjoint m₁.val.verts e₁.val then
          ((m₁.val.edges e₁ : k) * (-1 : k) ^ diffSignExp m₁.val e₁ *
            duSgn k ⟨m₁.val.verts ∪ e₁.val, edgeDec m₁.val.edges e₁,
              fun e' h ↦ edgeDec_le_one _ _ e' h⟩ m₂.val) •
          Finsupp.single (disjointUnionIdxEquiv G₁ G₂ (m + 1) ⟨r1,
            ⟨⟨m₁.val.verts ∪ e₁.val, edgeDec m₁.val.edges e₁,
              fun e' h ↦ edgeDec_le_one _ _ e' h⟩,
              (deg_diff_step m₁.val e₁ he₁ hd).trans (congrArg (· + 1) m₁.property)⟩,
            ⟨m₂.val, by have := m₂.property; simp only [r1]; omega⟩⟩) (1 : k)
        else 0 := by
  intro r1
  have hr1_eq : m - p.val = m + 1 - r1.val := by dsimp only [r1]; omega
  have hpi : Pi.single r1 (LieModule.Cohomology.tcast (k := k) rfl hr1_eq
      (mcDiffBasis k G₁ m₁ ⊗ₜ[k] Finsupp.single m₂ (1 : k))) =
    m₁.val.edges.support.attach.sum fun (x : { e // e ∈ m₁.val.edges.support }) ↦
      Pi.single (M := fun q : Fin (m + 2) ↦
          MCCochain k G₁ q.val ⊗[k] MCCochain k G₂ (m + 1 - q.val))
        r1 (LieModule.Cohomology.tcast (k := k) rfl hr1_eq
          ((if hd : Disjoint m₁.val.verts x.val.val then
            ((m₁.val.edges x.val : k) * (-1 : k) ^ diffSignExp m₁.val x.val) •
              Finsupp.single (⟨⟨m₁.val.verts ∪ x.val.val, edgeDec m₁.val.edges x.val,
                fun e' h ↦ edgeDec_le_one _ _ e' h⟩,
                (deg_diff_step m₁.val x.val x.property hd).trans
                  (congrArg (· + 1) m₁.property)⟩ : MCCochainIdx G₁ r1.val) (1 : k)
            else 0) ⊗ₜ[k] Finsupp.single m₂ (1 : k))) := by
    rw [mcDiffBasis, TensorProduct.sum_tmul, map_sum]
    funext q; by_cases hq : q = r1
    · subst hq; simp
    · simp [Pi.single_eq_of_ne hq]
  rw [hpi, map_sum]; refine Finset.sum_congr rfl fun ⟨e₁, he₁⟩ _ ↦ ?_
  dsimp only
  by_cases hd : Disjoint m₁.val.verts e₁.val
  · rw [dite_eq_left hd, dite_eq_left hd]
    have hsm : (((m₁.val.edges e₁ : k) * (-1 : k) ^ diffSignExp m₁.val e₁) •
        Finsupp.single (⟨⟨m₁.val.verts ∪ e₁.val, edgeDec m₁.val.edges e₁,
          fun e' h ↦ edgeDec_le_one m₁.val e₁ e' h⟩,
          (deg_diff_step m₁.val e₁ he₁ hd).trans
            (congrArg (· + 1) m₁.property)⟩ : MCCochainIdx G₁ r1.val) (1 : k)) ⊗ₜ[k]
        Finsupp.single m₂ (1 : k) =
      ((m₁.val.edges e₁ : k) * (-1 : k) ^ diffSignExp m₁.val e₁) •
        (Finsupp.single (⟨⟨m₁.val.verts ∪ e₁.val, edgeDec m₁.val.edges e₁,
          fun e' h ↦ edgeDec_le_one m₁.val e₁ e' h⟩,
          (deg_diff_step m₁.val e₁ he₁ hd).trans
            (congrArg (· + 1) m₁.property)⟩ : MCCochainIdx G₁ r1.val) (1 : k) ⊗ₜ[k]
          Finsupp.single m₂ (1 : k)) :=
      TensorProduct.smul_tmul' _ _ _
    rw [hsm, map_smul, Pi.single_smul, map_smul]
    have hs_eq := tcast_tmul_single (k := k) hr1_eq
      (⟨⟨m₁.val.verts ∪ e₁.val, edgeDec m₁.val.edges e₁,
        fun e' h ↦ edgeDec_le_one m₁.val e₁ e' h⟩,
        (deg_diff_step m₁.val e₁ he₁ hd).trans
          (congrArg (· + 1) m₁.property)⟩ : MCCochainIdx G₁ r1.val)
      m₂.val m₂.property (by have := m₂.property; dsimp only [r1]; omega)
    rw [hs_eq, duTensorEquiv_single, smul_smul]
  · rw [dite_eq_right hd, dite_eq_right hd, TensorProduct.zero_tmul, map_zero,
      Pi.single_zero, map_zero]

private lemma duTensor_sum_right (k : Type u) [Field k]
    (G₁ : SimpleHypergraph V₁) (G₂ : SimpleHypergraph V₂)
    (m : ℕ) (p : Fin (m + 1)) (m₁ : MCCochainIdx G₁ p.val) (m₂ : MCCochainIdx G₂ (m - p.val)) :
    let r2 : Fin (m + 2) := ⟨p.val, by omega⟩
    duTensorEquiv k G₁ G₂ (m + 1)
      (Pi.single (M := fun q : Fin (m + 2) ↦
          MCCochain k G₁ q.val ⊗[k] MCCochain k G₂ (m + 1 - q.val))
        r2 ((-1 : k) ^ p.val •
          LieModule.Cohomology.tcast (k := k) rfl (by dsimp only [r2]; omega)
            (Finsupp.single m₁ (1 : k) ⊗ₜ[k] mcDiffBasis k G₂ m₂))) =
      m₂.val.edges.support.attach.sum fun ⟨e₂, he₂⟩ ↦
        if hd : Disjoint m₂.val.verts e₂.val then
          ((-1 : k) ^ p.val * ((m₂.val.edges e₂ : k) * (-1 : k) ^ diffSignExp m₂.val e₂) *
            duSgn k m₁.val ⟨m₂.val.verts ∪ e₂.val, edgeDec m₂.val.edges e₂,
              fun e' h ↦ edgeDec_le_one _ _ e' h⟩) •
          Finsupp.single (disjointUnionIdxEquiv G₁ G₂ (m + 1) ⟨r2, m₁,
            ⟨⟨m₂.val.verts ∪ e₂.val, edgeDec m₂.val.edges e₂,
              fun e' h ↦ edgeDec_le_one _ _ e' h⟩,
              (deg_diff_step m₂.val e₂ he₂ hd).trans (by
                have := m₂.property; simp only [r2]; omega)⟩⟩) (1 : k)
        else 0 := by
  intro r2
  have hr2_eq : m - p.val + 1 = m + 1 - r2.val := by dsimp only [r2]; omega
  have hpi : Pi.single r2 ((-1 : k) ^ p.val •
      LieModule.Cohomology.tcast (k := k) rfl hr2_eq
        (Finsupp.single m₁ (1 : k) ⊗ₜ[k] mcDiffBasis k G₂ m₂)) =
    m₂.val.edges.support.attach.sum fun (x : { e // e ∈ m₂.val.edges.support }) ↦
      Pi.single (M := fun q : Fin (m + 2) ↦
          MCCochain k G₁ q.val ⊗[k] MCCochain k G₂ (m + 1 - q.val))
        r2 ((-1 : k) ^ p.val •
          LieModule.Cohomology.tcast (k := k) rfl hr2_eq
            (Finsupp.single m₁ (1 : k) ⊗ₜ[k]
              if hd : Disjoint m₂.val.verts x.val.val then
                ((m₂.val.edges x.val : k) * (-1 : k) ^ diffSignExp m₂.val x.val) •
                  Finsupp.single (⟨⟨m₂.val.verts ∪ x.val.val, edgeDec m₂.val.edges x.val,
                    fun e' h ↦ edgeDec_le_one _ _ e' h⟩,
                    (deg_diff_step m₂.val x.val x.property hd).trans
                      (congrArg (· + 1) m₂.property)⟩ : MCCochainIdx G₂ (m - p.val + 1))
                    (1 : k)
              else 0)) := by
    rw [mcDiffBasis, TensorProduct.tmul_sum, map_sum, Finset.smul_sum]
    funext q; by_cases hq : q = r2
    · subst hq; simp
    · simp [Pi.single_eq_of_ne hq]
  rw [hpi, map_sum]; refine Finset.sum_congr rfl fun ⟨e₂, he₂⟩ _ ↦ ?_
  dsimp only
  by_cases hd : Disjoint m₂.val.verts e₂.val
  · rw [dite_eq_left hd, dite_eq_left hd]
    have hsm : Finsupp.single m₁ (1 : k) ⊗ₜ[k]
        (((m₂.val.edges e₂ : k) * (-1 : k) ^ diffSignExp m₂.val e₂) •
          Finsupp.single (⟨⟨m₂.val.verts ∪ e₂.val, edgeDec m₂.val.edges e₂,
            fun e' h ↦ edgeDec_le_one m₂.val e₂ e' h⟩,
            (deg_diff_step m₂.val e₂ he₂ hd).trans
              (congrArg (· + 1) m₂.property)⟩ : MCCochainIdx G₂ (m - p.val + 1)) (1 : k)) =
      ((m₂.val.edges e₂ : k) * (-1 : k) ^ diffSignExp m₂.val e₂) •
        (Finsupp.single m₁ (1 : k) ⊗ₜ[k]
          Finsupp.single (⟨⟨m₂.val.verts ∪ e₂.val, edgeDec m₂.val.edges e₂,
            fun e' h ↦ edgeDec_le_one m₂.val e₂ e' h⟩,
            (deg_diff_step m₂.val e₂ he₂ hd).trans
              (congrArg (· + 1) m₂.property)⟩ : MCCochainIdx G₂ (m - p.val + 1)) (1 : k)) :=
      TensorProduct.tmul_smul _ _ _
    rw [hsm, map_smul, smul_comm, Pi.single_smul, Pi.single_smul, map_smul, map_smul]
    have hs_eq := tcast_tmul_single (k := k) hr2_eq m₁
      ⟨m₂.val.verts ∪ e₂.val, edgeDec m₂.val.edges e₂,
        fun e' h ↦ edgeDec_le_one m₂.val e₂ e' h⟩
      ((deg_diff_step m₂.val e₂ he₂ hd).trans (congrArg (· + 1) m₂.property))
      (by have := m₂.property; change m₂.val.deg = m - p.val at this
          dsimp only [r2]; rw [deg_diff_step m₂.val e₂ he₂ hd, this]; omega)
    rw [hs_eq, duTensorEquiv_single, smul_smul, smul_smul]
    congr 1; ring
  · rw [dite_eq_right hd, dite_eq_right hd, TensorProduct.tmul_zero, map_zero,
      smul_zero, Pi.single_zero, map_zero]

private lemma duTensor_term_inl (k : Type u) [Field k]
    (G₁ : SimpleHypergraph V₁) (G₂ : SimpleHypergraph V₂)
    (m : ℕ) (p : Fin (m + 1)) (m₁ : MCCochainIdx G₁ p.val) (m₂ : MCCochainIdx G₂ (m - p.val))
    (e₁ : G₁.Edge) (he₁ : e₁ ∈ m₁.val.edges.support) :
    let r1 : Fin (m + 2) := ⟨p.val + 1, by omega⟩
    let φ₁ : G₁.Edge → (G₁.disjointUnion G₂).Edge :=
      fun a ↦ (disjointUnionEdgeEquiv G₁ G₂).symm (Sum.inl a)
    (if hd : Disjoint m₁.val.verts e₁.val then
      ((m₁.val.edges e₁ : k) * (-1 : k) ^ diffSignExp m₁.val e₁ *
        duSgn k ⟨m₁.val.verts ∪ e₁.val, edgeDec m₁.val.edges e₁,
          fun e' h ↦ edgeDec_le_one _ _ e' h⟩ m₂.val) •
      Finsupp.single (disjointUnionIdxEquiv G₁ G₂ (m + 1) ⟨r1,
        ⟨⟨m₁.val.verts ∪ e₁.val, edgeDec m₁.val.edges e₁,
          fun e' h ↦ edgeDec_le_one _ _ e' h⟩,
          (deg_diff_step m₁.val e₁ he₁ hd).trans (congrArg (· + 1) m₁.property)⟩,
        ⟨m₂.val, by have := m₂.property; simp only [r1]; omega⟩⟩) (1 : k)
    else 0) =
    duSgn k m₁.val m₂.val •
      if he : φ₁ e₁ ∈ (mergeMonomial G₁ G₂ m₁.val m₂.val).edges.support then
        if hd : Disjoint (mergeMonomial G₁ G₂ m₁.val m₂.val).verts (φ₁ e₁).val then
          (((mergeMonomial G₁ G₂ m₁.val m₂.val).edges (φ₁ e₁) : k) *
            (-1 : k) ^ diffSignExp (mergeMonomial G₁ G₂ m₁.val m₂.val) (φ₁ e₁)) •
          Finsupp.single ⟨⟨(mergeMonomial G₁ G₂ m₁.val m₂.val).verts ∪ (φ₁ e₁).val,
            edgeDec (mergeMonomial G₁ G₂ m₁.val m₂.val).edges (φ₁ e₁),
            fun e' h ↦ edgeDec_le_one _ _ e' h⟩,
            (deg_diff_step _ (φ₁ e₁) he hd).trans
              (by rw [deg_mergeMonomial, m₁.property, m₂.property]; omega)⟩ (1 : k)
        else 0
      else 0 := by
  intro r1 φ₁
  have hm1 : φ₁ e₁ ∈ (mergeMonomial G₁ G₂ m₁.val m₂.val).edges.support := by
    rw [mergeEdges_support]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem φ₁ he₁)
  have hdisj_iff : Disjoint (mergeMonomial G₁ G₂ m₁.val m₂.val).verts (φ₁ e₁).val ↔
      Disjoint m₁.val.verts e₁.val := by
    dsimp only [mergeMonomial, φ₁]
    rw [disjointUnionEdgeEquiv_symm_inl, Finset.disjoint_union_left]
    refine ⟨fun h ↦ Finset.disjoint_left.mpr fun v hv1 hv2 ↦
        Finset.disjoint_left.mp h.1 (mem_inlFinset_inl.mpr hv1) (mem_inlFinset_inl.mpr hv2),
      fun h ↦ ⟨Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        obtain ⟨v1, hv1, rfl⟩ := Finset.mem_map.mp h1
        exact Finset.disjoint_left.mp h hv1 (mem_inlFinset_inl.mp h2),
        (disjoint_inlFinset_inrFinset e₁.val m₂.val.verts).symm⟩⟩
  rw [dite_eq_left hm1]
  by_cases hd : Disjoint m₁.val.verts e₁.val
  · rw [dite_eq_left hd, dite_eq_left (hdisj_iff.mpr hd), smul_smul]
    have heval : (mergeMonomial G₁ G₂ m₁.val m₂.val).edges (φ₁ e₁) = m₁.val.edges e₁ := by
      change (match disjointUnionEdgeEquiv G₁ G₂ (φ₁ e₁) with
        | Sum.inl a => m₁.val.edges a | Sum.inr a => m₂.val.edges a) = _; simp [φ₁]
    rw [heval]
    have hidx : (⟨⟨(mergeMonomial G₁ G₂ m₁.val m₂.val).verts ∪ (φ₁ e₁).val,
        edgeDec (mergeMonomial G₁ G₂ m₁.val m₂.val).edges (φ₁ e₁),
        fun e' h ↦ edgeDec_le_one _ _ e' h⟩,
        (deg_diff_step _ (φ₁ e₁) hm1 (hdisj_iff.mpr hd)).trans
          (by rw [deg_mergeMonomial, m₁.property, m₂.property]; omega)⟩ :
        MCCochainIdx (G₁.disjointUnion G₂) (m + 1)) =
      disjointUnionIdxEquiv G₁ G₂ (m + 1) ⟨r1,
        ⟨⟨m₁.val.verts ∪ e₁.val, edgeDec m₁.val.edges e₁,
          fun e' h ↦ edgeDec_le_one _ _ e' h⟩,
          (deg_diff_step m₁.val e₁ he₁ hd).trans (congrArg (· + 1) m₁.property)⟩,
        ⟨m₂.val, by have := m₂.property; dsimp only [r1]; omega⟩⟩ := Subtype.ext (MCMonomial.ext
      (by dsimp only [mergeMonomial, φ₁]
          rw [disjointUnionEdgeEquiv_symm_inl]
          change inlFinset m₁.val.verts ∪ inrFinset m₂.val.verts ∪ inlFinset e₁.val =
            inlFinset (m₁.val.verts ∪ e₁.val) ∪ inrFinset m₂.val.verts
          ext x; simp only [Finset.mem_union, inlFinset, inrFinset, Finset.mem_map,
            inlEmb_apply, inrEmb_apply, or_and_right, exists_or]
          exact or_assoc.trans ((or_congr_right or_comm).trans or_assoc.symm))
      (by ext e; rw [edgeDec_apply]
          rw [show (disjointUnionIdxEquiv G₁ G₂ (m + 1) ⟨r1,
            ⟨⟨m₁.val.verts ∪ e₁.val, edgeDec m₁.val.edges e₁, _⟩, _⟩,
            ⟨m₂.val, _⟩⟩).val.edges e =
            (mergeMonomial G₁ G₂
              ⟨m₁.val.verts ∪ e₁.val, edgeDec m₁.val.edges e₁, _⟩ m₂.val).edges e from rfl]
          dsimp only [mergeMonomial]
          rw [Finsupp.onFinset_apply, Finsupp.onFinset_apply]
          cases hd' : disjointUnionEdgeEquiv G₁ G₂ e with
          | inl a =>
            dsimp only; rw [edgeDec_apply]
            by_cases ha : a = e₁
            · subst ha; have : e = φ₁ a :=
                ((disjointUnionEdgeEquiv G₁ G₂).symm_apply_eq.mpr hd'.symm).symm
              simp [this]
            · have hne : e ≠ φ₁ e₁ := fun heq ↦ ha (Sum.inl.inj (by rw [← hd', heq]; simp [φ₁]))
              simp [hne, ha]
          | inr a =>
            dsimp only
            have hne : e ≠ φ₁ e₁ := fun heq ↦ by
              have := congrArg (disjointUnionEdgeEquiv G₁ G₂) heq; simp [hd', φ₁] at this
            simp [hne]))
    rw [hidx]; refine congrArg (· • Finsupp.single _ (1 : k)) ?_
    dsimp only [duSgn, φ₁]
    have hs := sign_match_inl (k := k) G₁ G₂ m₁.val m₂.val e₁ he₁
    calc _ = (m₁.val.edges e₁ : k) * ((-1 : k) ^ diffSignExp m₁.val e₁ *
          (-1 : k) ^ (m₂.val.verts.card * evenEdgeCard (edgeDec m₁.val.edges e₁))) := by ring
      _ = _ := by rw [hs]; ring
  · rw [dite_eq_right hd, dite_eq_right (fun h ↦ hd (hdisj_iff.mp h)), smul_zero]

private lemma duTensor_term_inr (k : Type u) [Field k]
    (G₁ : SimpleHypergraph V₁) (G₂ : SimpleHypergraph V₂)
    (m : ℕ) (p : Fin (m + 1)) (m₁ : MCCochainIdx G₁ p.val) (m₂ : MCCochainIdx G₂ (m - p.val))
    (e₂ : G₂.Edge) (he₂ : e₂ ∈ m₂.val.edges.support) :
    let r2 : Fin (m + 2) := ⟨p.val, by omega⟩
    let φ₂ : G₂.Edge → (G₁.disjointUnion G₂).Edge :=
      fun a ↦ (disjointUnionEdgeEquiv G₁ G₂).symm (Sum.inr a)
    (if hd : Disjoint m₂.val.verts e₂.val then
      ((-1 : k) ^ p.val * ((m₂.val.edges e₂ : k) * (-1 : k) ^ diffSignExp m₂.val e₂) *
        duSgn k m₁.val ⟨m₂.val.verts ∪ e₂.val, edgeDec m₂.val.edges e₂,
          fun e' h ↦ edgeDec_le_one _ _ e' h⟩) •
      Finsupp.single (disjointUnionIdxEquiv G₁ G₂ (m + 1) ⟨r2, m₁,
        ⟨⟨m₂.val.verts ∪ e₂.val, edgeDec m₂.val.edges e₂,
          fun e' h ↦ edgeDec_le_one _ _ e' h⟩,
          (deg_diff_step m₂.val e₂ he₂ hd).trans (by
            have := m₂.property; simp only [r2]; omega)⟩⟩) (1 : k)
    else 0) =
    duSgn k m₁.val m₂.val •
      if he : φ₂ e₂ ∈ (mergeMonomial G₁ G₂ m₁.val m₂.val).edges.support then
        if hd : Disjoint (mergeMonomial G₁ G₂ m₁.val m₂.val).verts (φ₂ e₂).val then
          (((mergeMonomial G₁ G₂ m₁.val m₂.val).edges (φ₂ e₂) : k) *
            (-1 : k) ^ diffSignExp (mergeMonomial G₁ G₂ m₁.val m₂.val) (φ₂ e₂)) •
          Finsupp.single ⟨⟨(mergeMonomial G₁ G₂ m₁.val m₂.val).verts ∪ (φ₂ e₂).val,
            edgeDec (mergeMonomial G₁ G₂ m₁.val m₂.val).edges (φ₂ e₂),
            fun e' h ↦ edgeDec_le_one _ _ e' h⟩,
            (deg_diff_step _ (φ₂ e₂) he hd).trans
              (by rw [deg_mergeMonomial, m₁.property, m₂.property]; omega)⟩ (1 : k)
        else 0
      else 0 := by
  intro r2 φ₂
  have hm2 : φ₂ e₂ ∈ (mergeMonomial G₁ G₂ m₁.val m₂.val).edges.support := by
    rw [mergeEdges_support]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem φ₂ he₂)
  have hdisj_iff : Disjoint (mergeMonomial G₁ G₂ m₁.val m₂.val).verts (φ₂ e₂).val ↔
      Disjoint m₂.val.verts e₂.val := by
    dsimp only [mergeMonomial, φ₂]
    rw [disjointUnionEdgeEquiv_symm_inr, Finset.disjoint_union_left]
    refine ⟨fun h ↦ Finset.disjoint_left.mpr fun v hv1 hv2 ↦
        Finset.disjoint_left.mp h.2 (mem_inrFinset_inr.mpr hv1) (mem_inrFinset_inr.mpr hv2),
      fun h ↦ ⟨disjoint_inlFinset_inrFinset m₁.val.verts e₂.val,
        Finset.disjoint_left.mpr fun x h1 h2 ↦ by
          obtain ⟨v1, hv1, rfl⟩ := Finset.mem_map.mp h1
          exact Finset.disjoint_left.mp h hv1 (mem_inrFinset_inr.mp h2)⟩⟩
  rw [dite_eq_left hm2]
  by_cases hd : Disjoint m₂.val.verts e₂.val
  · rw [dite_eq_left hd, dite_eq_left (hdisj_iff.mpr hd), smul_smul]
    have heval : (mergeMonomial G₁ G₂ m₁.val m₂.val).edges (φ₂ e₂) = m₂.val.edges e₂ := by
      change (match disjointUnionEdgeEquiv G₁ G₂ (φ₂ e₂) with
        | Sum.inl a => m₁.val.edges a | Sum.inr a => m₂.val.edges a) = _; simp [φ₂]
    rw [heval]
    have hidx : (⟨⟨(mergeMonomial G₁ G₂ m₁.val m₂.val).verts ∪ (φ₂ e₂).val,
        edgeDec (mergeMonomial G₁ G₂ m₁.val m₂.val).edges (φ₂ e₂),
        fun e' h ↦ edgeDec_le_one _ _ e' h⟩,
        (deg_diff_step _ (φ₂ e₂) hm2 (hdisj_iff.mpr hd)).trans
          (by rw [deg_mergeMonomial, m₁.property, m₂.property]; omega)⟩ :
        MCCochainIdx (G₁.disjointUnion G₂) (m + 1)) =
      disjointUnionIdxEquiv G₁ G₂ (m + 1) ⟨r2, m₁,
        ⟨⟨m₂.val.verts ∪ e₂.val, edgeDec m₂.val.edges e₂,
          fun e' h ↦ edgeDec_le_one _ _ e' h⟩,
          (deg_diff_step m₂.val e₂ he₂ hd).trans (by
            have := m₂.property; change m₂.val.deg = m - p.val at this
            dsimp only [r2]; rw [this]; omega)⟩⟩ := Subtype.ext (MCMonomial.ext
      (by dsimp only [disjointUnionIdxEquiv, Equiv.ofBijective_apply, mergeMonomial, φ₂]
          rw [disjointUnionEdgeEquiv_symm_inr]
          ext x; simp [inlFinset, inrFinset, or_and_right, exists_or])
      (by ext e; rw [edgeDec_apply]
          rw [show (disjointUnionIdxEquiv G₁ G₂ (m + 1) ⟨r2, m₁,
            ⟨⟨m₂.val.verts ∪ e₂.val, edgeDec m₂.val.edges e₂, _⟩, _⟩⟩).val.edges e =
            (mergeMonomial G₁ G₂ m₁.val
              ⟨m₂.val.verts ∪ e₂.val, edgeDec m₂.val.edges e₂, _⟩).edges e from rfl]
          dsimp only [mergeMonomial]
          rw [Finsupp.onFinset_apply, Finsupp.onFinset_apply]
          cases hd' : disjointUnionEdgeEquiv G₁ G₂ e with
          | inl a =>
            dsimp only
            have hne : e ≠ φ₂ e₂ := fun heq ↦ by
              have := congrArg (disjointUnionEdgeEquiv G₁ G₂) heq; simp [hd', φ₂] at this
            simp [hne]
          | inr a =>
            dsimp only; rw [edgeDec_apply]
            by_cases ha : a = e₂
            · subst ha; have : e = φ₂ a :=
                ((disjointUnionEdgeEquiv G₁ G₂).symm_apply_eq.mpr hd'.symm).symm
              simp [this]
            · have hne : e ≠ φ₂ e₂ := fun heq ↦ ha (Sum.inr.inj (by rw [← hd', heq]; simp [φ₂]))
              simp [hne, ha]))
    rw [hidx]; refine congrArg (· • Finsupp.single _ (1 : k)) ?_
    dsimp only [duSgn, φ₂]
    have hs := sign_match_inr (k := k) G₁ G₂ m₁.val m₂.val e₂ hd
    have hp_pow : (-1 : k) ^ p.val = (-1 : k) ^ m₁.val.deg :=
      congrArg ((-1 : k) ^ ·) m₁.property.symm
    calc (-1 : k) ^ p.val * ((m₂.val.edges e₂ : k) * (-1 : k) ^ diffSignExp m₂.val e₂) *
          (-1 : k) ^ ((m₂.val.verts ∪ e₂.val).card * evenEdgeCard m₁.val.edges)
        = (m₂.val.edges e₂ : k) * ((-1 : k) ^ p.val * (-1 : k) ^ diffSignExp m₂.val e₂ *
          (-1 : k) ^ ((m₂.val.verts ∪ e₂.val).card * evenEdgeCard m₁.val.edges)) := by ring
      _ = (m₂.val.edges e₂ : k) * ((-1 : k) ^ m₁.val.deg * (-1 : k) ^ diffSignExp m₂.val e₂ *
          (-1 : k) ^ ((m₂.val.verts ∪ e₂.val).card * evenEdgeCard m₁.val.edges)) := by
          rw [hp_pow]
      _ = (m₂.val.edges e₂ : k) * ((-1 : k) ^ (m₂.val.verts.card * evenEdgeCard m₁.val.edges) *
          (-1 : k) ^ diffSignExp (mergeMonomial G₁ G₂ m₁.val m₂.val)
            ((disjointUnionEdgeEquiv G₁ G₂).symm (Sum.inr e₂))) := by rw [hs]
      _ = _ := by ring
  · rw [dite_eq_right hd, dite_eq_right (fun h ↦ hd (hdisj_iff.mp h)), smul_zero]

private lemma duTensorDiff_intertwine (k : Type u) [Field k]
    (G₁ : SimpleHypergraph V₁) (G₂ : SimpleHypergraph V₂) (m : ℕ) :
    (duTensorEquiv k G₁ G₂ (m + 1)).toLinearMap.comp
        (LieModule.Cohomology.tensorDiff (mcDiff k G₁) (mcDiff k G₂) m) =
      (mcDiff k (G₁.disjointUnion G₂) m).comp (duTensorEquiv k G₁ G₂ m).toLinearMap := by
  let b₁ (p : ℕ) : Module.Basis (MCCochainIdx G₁ p) k (MCCochain k G₁ p) :=
    Finsupp.basisSingleOne
  let b₂ (q : ℕ) : Module.Basis (MCCochainIdx G₂ q) k (MCCochain k G₂ q) :=
    Finsupp.basisSingleOne
  refine LinearMap.pi_ext' fun p ↦
    ((b₁ p.val).tensorProduct (b₂ (m - p.val))).ext fun ⟨m₁, m₂⟩ ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.single_apply,
    Module.Basis.tensorProduct_apply]
  have hb1 : b₁ p.val m₁ = Finsupp.single m₁ (1 : k) := by simp [b₁]
  have hb2 : b₂ (m - p.val) m₂ = Finsupp.single m₂ (1 : k) := by simp [b₂]
  rw [hb1, hb2, duTensorDiff_single, map_add, duTensor_sum_left, duTensor_sum_right,
    duTensorEquiv_single, map_smul, mcDiff_single, one_smul]
  let φ₁ : G₁.Edge → (G₁.disjointUnion G₂).Edge :=
    fun e₁ ↦ (disjointUnionEdgeEquiv G₁ G₂).symm (Sum.inl e₁)
  let φ₂ : G₂.Edge → (G₁.disjointUnion G₂).Edge :=
    fun e₂ ↦ (disjointUnionEdgeEquiv G₁ G₂).symm (Sum.inr e₂)
  have hdisj_im : Disjoint (m₁.val.edges.support.image φ₁) (m₂.val.edges.support.image φ₂) :=
    Finset.disjoint_left.mpr fun e h1 h2 ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b, _, hEq⟩ := Finset.mem_image.mp h2
      have := congrArg (disjointUnionEdgeEquiv G₁ G₂) hEq; simp [φ₁, φ₂] at this
  dsimp only [mcDiffBasis]
  let term (e : (G₁.disjointUnion G₂).Edge) : MCCochain k (G₁.disjointUnion G₂) (m + 1) :=
    if he : e ∈ (mergeMonomial G₁ G₂ m₁.val m₂.val).edges.support then
      if hd : Disjoint (mergeMonomial G₁ G₂ m₁.val m₂.val).verts e.val then
        (((mergeMonomial G₁ G₂ m₁.val m₂.val).edges e : k) *
          (-1 : k) ^ diffSignExp (mergeMonomial G₁ G₂ m₁.val m₂.val) e) •
        Finsupp.single ⟨⟨(mergeMonomial G₁ G₂ m₁.val m₂.val).verts ∪ e.val,
          edgeDec (mergeMonomial G₁ G₂ m₁.val m₂.val).edges e,
          fun e' h ↦ edgeDec_le_one _ _ e' h⟩,
          (deg_diff_step _ e he hd).trans
            (by rw [deg_mergeMonomial, m₁.property, m₂.property]; omega)⟩ (1 : k)
      else 0
    else 0
  have hR : ((mergeMonomial G₁ G₂ m₁.val m₂.val).edges.support.attach.sum fun ⟨e, he⟩ ↦
      if hd : Disjoint (mergeMonomial G₁ G₂ m₁.val m₂.val).verts e.val then
        (((mergeMonomial G₁ G₂ m₁.val m₂.val).edges e : k) *
          (-1 : k) ^ diffSignExp (mergeMonomial G₁ G₂ m₁.val m₂.val) e) •
        Finsupp.single ⟨⟨(mergeMonomial G₁ G₂ m₁.val m₂.val).verts ∪ e.val,
          edgeDec (mergeMonomial G₁ G₂ m₁.val m₂.val).edges e,
          fun e' h ↦ edgeDec_le_one _ _ e' h⟩,
          (deg_diff_step _ e he hd).trans
            (by rw [deg_mergeMonomial, m₁.property, m₂.property]; omega)⟩ (1 : k)
      else 0) =
    (m₁.val.edges.support.attach.sum fun ⟨e₁, _⟩ ↦ term (φ₁ e₁)) +
    (m₂.val.edges.support.attach.sum fun ⟨e₂, _⟩ ↦ term (φ₂ e₂)) := calc
    _ = (mergeMonomial G₁ G₂ m₁.val m₂.val).edges.support.attach.sum (fun x ↦ term x.val) :=
      Finset.sum_congr rfl fun ⟨e, he⟩ _ ↦ by dsimp only [term]; rw [dite_eq_left he]
    _ = ∑ e ∈ (mergeMonomial G₁ G₂ m₁.val m₂.val).edges.support, term e :=
      Finset.sum_attach _ term
    _ = _ := by
      rw [mergeEdges_support, Finset.sum_union hdisj_im,
        Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj
          ((disjointUnionEdgeEquiv G₁ G₂).symm.injective h)),
        Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj
          ((disjointUnionEdgeEquiv G₁ G₂).symm.injective h)),
        ← Finset.sum_attach m₁.val.edges.support (fun e₁ ↦ term (φ₁ e₁)),
        ← Finset.sum_attach m₂.val.edges.support (fun e₂ ↦ term (φ₂ e₂))]
  have hR' := congrArg (duSgn k m₁.val m₂.val • ·) hR
  rw [show duSgn k m₁.val m₂.val • _ =
      duSgn k m₁.val m₂.val •
        ((m₁.val.edges.support.attach.sum fun ⟨e₁, _⟩ ↦ term (φ₁ e₁)) +
         (m₂.val.edges.support.attach.sum fun ⟨e₂, _⟩ ↦ term (φ₂ e₂))) from hR',
    smul_add, Finset.smul_sum, Finset.smul_sum]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun ⟨e₁, he₁⟩ _ ↦ duTensor_term_inl k G₁ G₂ m p m₁ m₂ e₁ he₁)
    (Finset.sum_congr rfl fun ⟨e₂, he₂⟩ _ ↦ duTensor_term_inr k G₁ G₂ m p m₁ m₂ e₂ he₂)

/-- **Aldi–Bevins (2024), Künneth formula for disjoint unions** (Section 4):
for any two finite simple hypergraphs `G₁, G₂` without `1`-edges and any field `k`,
`b_n(G₁ + G₂) = ∑_{p=0}^n b_p(G₁) * b_{n-p}(G₂)`. -/
theorem hyperBetti_disjointUnion (k : Type u) [Field k]
    {V₁ V₂ : Type u} [Finite V₁] [LinearOrder V₁] [Finite V₂] [LinearOrder V₂]
    (G₁ : SimpleHypergraph V₁) (G₂ : SimpleHypergraph V₂)
    (h₁ : ∀ e ∈ G₁.edges, 2 ≤ e.card) (h₂ : ∀ e ∈ G₂.edges, 2 ≤ e.card) (n : ℕ) :
    hyperBetti k (G₁.disjointUnion G₂) n =
      ∑ p : Fin (n + 1), hyperBetti k G₁ p.val * hyperBetti k G₂ (n - p.val) := by
  classical
  have _ : ∀ p, Module.Finite k (MCCochain k G₁ p) := fun p ↦ by
    have _ : Finite (MCCochainIdx G₁ p) := finite_mcCochainIdx_of_no_singleton G₁ h₁ p
    let _ := Fintype.ofFinite (MCCochainIdx G₁ p)
    exact Module.Finite.of_basis Finsupp.basisSingleOne
  have _ : ∀ q, Module.Finite k (MCCochain k G₂ q) := fun q ↦ by
    have _ : Finite (MCCochainIdx G₂ q) := finite_mcCochainIdx_of_no_singleton G₂ h₂ q
    let _ := Fintype.ofFinite (MCCochainIdx G₂ q)
    exact Module.Finite.of_basis Finsupp.basisSingleOne
  have _ := fun p ↦ moduleFinite_hyperCohomology_of_no_singleton k G₁ h₁ p
  have _ := fun q ↦ moduleFinite_hyperCohomology_of_no_singleton k G₂ h₂ q
  let eT := duTensorEquiv k G₁ G₂
  have hinter := duTensorDiff_intertwine k G₁ G₂
  have hK := LieModule.Cohomology.kunneth_finrank (k := k)
    (fun p ↦ MCCochain k G₁ p) (fun q ↦ MCCochain k G₂ q)
    (mcDiff k G₁) (mcDiff_comp_mcDiff k G₁)
    (mcDiff k G₂) (mcDiff_comp_mcDiff k G₂) n
  let dT := LieModule.Cohomology.tensorDiff (mcDiff k G₁) (mcDiff k G₂)
  let BT (r : ℕ) : Submodule k
      (∀ p : Fin (r + 1), MCCochain k G₁ p.val ⊗[k] MCCochain k G₂ (r - p.val)) :=
    match r with | 0 => ⊥ | m + 1 => LinearMap.range (dT m)
  let eKer : LinearMap.ker (dT n) ≃ₗ[k] LinearMap.ker (mcDiff k (G₁.disjointUnion G₂) n) :=
    LinearEquiv.ofLinearMap
      (LinearMap.codRestrict _ ((eT n).toLinearMap.comp (LinearMap.ker _).subtype) fun ⟨t, ht⟩ ↦ by
        change mcDiff k (G₁.disjointUnion G₂) n (eT n t) = 0
        rw [show mcDiff k (G₁.disjointUnion G₂) n (eT n t) = eT (n + 1) (dT n t) from
          (LinearMap.congr_fun (hinter n) t).symm, ht, map_zero])
      (LinearMap.codRestrict _ ((eT n).symm.toLinearMap.comp (LinearMap.ker _).subtype)
        fun ⟨u, hu⟩ ↦ by
          apply (eT (n + 1)).injective; rw [map_zero]
          exact (LinearMap.congr_fun (hinter n) ((eT n).symm u)).trans (by
            rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
              LinearEquiv.apply_symm_apply]; exact hu))
      (LinearMap.ext fun ⟨u, _⟩ ↦ Subtype.ext ((eT n).apply_symm_apply u))
      (LinearMap.ext fun ⟨t, _⟩ ↦ Subtype.ext ((eT n).symm_apply_apply t))
  have hfin : hyperBetti k (G₁.disjointUnion G₂) n =
      Module.finrank k (LinearMap.ker (dT n) ⧸ (BT n).comap (LinearMap.ker (dT n)).subtype) := by
    exact (Submodule.Quotient.equiv _ _ eKer (by
      ext ⟨u, hu⟩; cases n with
      | zero =>
        simp only [BT, mcCoboundaries, Submodule.mem_map, Submodule.mem_comap, Submodule.mem_bot]
        exact ⟨by rintro ⟨⟨t, _⟩, ht, hEq⟩
                  have ht0 : t = 0 := ht
                  have h := congrArg Subtype.val hEq
                  have he0 : eT 0 t = u := h
                  rw [ht0, map_zero] at he0
                  exact he0.symm,
               fun hu0 ↦ ⟨0, rfl, Subtype.ext (by
                 have h0 : u = 0 := (Submodule.mem_bot (R := k)).mp hu0
                 change eT 0 0 = u; rw [map_zero, h0])⟩⟩
      | succ m =>
        simp only [Submodule.mem_map, Submodule.mem_comap, LinearMap.mem_range, BT, mcCoboundaries]
        constructor
        · rintro ⟨⟨t, _⟩, ⟨s, rfl⟩, hEq⟩
          exact ⟨eT m s, (LinearMap.congr_fun (hinter m) s).symm.trans (congrArg Subtype.val hEq)⟩
        · rintro ⟨s, hs⟩
          refine ⟨⟨dT m ((eT m).symm s), by
            apply (eT (m + 2)).injective
            rw [map_zero]
            rw [show eT (m + 2) (dT (m + 1) _) =
                  mcDiff k (G₁.disjointUnion G₂) (m + 1) (eT (m + 1) _)
                from LinearMap.congr_fun (hinter (m + 1)) _,
              show eT (m + 1) (dT m _) = mcDiff k (G₁.disjointUnion G₂) m (eT m ((eT m).symm s))
                from LinearMap.congr_fun (hinter m) ((eT m).symm s)]
            exact LinearMap.congr_fun (mcDiff_comp_mcDiff k (G₁.disjointUnion G₂) m) _⟩,
            ⟨(eT m).symm s, rfl⟩,
            Subtype.ext ((LinearMap.congr_fun (hinter m) ((eT m).symm s)).trans
              (by rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
                LinearEquiv.apply_symm_apply]; exact hs))⟩)).symm.finrank_eq
  exact hfin.trans hK

end Kunneth

/-! ### 4. Example 30: Pouseele–Tirao `b_2(G)` specialization -/

section Example30

/-- **Aldi–Bevins (2024), Example 30**: specializing `hyperBetti_minEdgeCard_of_isUniform` to
`N = 2` and a finite simple graph `G` recovers Pouseele–Tirao's formula for `b_2(G)` over every
field `k`. -/
theorem hyperBetti_two_ofSimpleGraph_eq_pouseeleTirao (k : Type u) [Field k]
    {V : Type u} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    hyperBetti k (SimpleHypergraph.ofSimpleGraph G) 2 +
      (((Finset.univ : Finset V).powersetCard 3).filter
        fun S ↦ ∃ e ∈ (SimpleHypergraph.ofSimpleGraph G).edges, e ⊆ S).card =
      (Fintype.card V).choose 2 +
        (Fintype.card V - 1) * (SimpleHypergraph.ofSimpleGraph G).edges.card :=
  hyperBetti_minEdgeCard_of_isUniform k (SimpleHypergraph.ofSimpleGraph G) (N := 2) le_rfl
    (SimpleHypergraph.ofSimpleGraph_isUniform G)

end Example30

end Hypergraph

