/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.Literature.RigidityDeriv

/-!
# Graph-isomorphism rigidity for Dani–Mainkar Lie algebras

Proves `DaniMainkar.iso_iff_lieEquiv` (Mainkar 2015; Aldi–Bevins 2024) over every field `k`
(no characteristic-zero assumption) and for any finite types `V`, `W`: two finite simple graphs
are isomorphic iff their Dani–Mainkar Lie algebras are isomorphic.
-/

@[expose] public section

universe u

namespace DaniMainkar

open DaniMainkar.Literature

section Rigidity

private lemma stepA_vert_equiv (k : Type u) [Field k] {V W : Type u} [Fintype V] [Fintype W]
    [LinearOrder V] [LinearOrder W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : DaniMainkar k G ≃ₗ⁅k⁆ DaniMainkar k H) :
    Fintype.card (OrderedEdge G) = Fintype.card (OrderedEdge H) ∧
    (∀ x : DaniMainkar k G, x ∈ edgeSubmodule k G ↔ φ x ∈ edgeSubmodule k H) ∧
    ∃ f : (V → k) ≃ₗ[k] (W → k),
      (∀ x : DaniMainkar k G, (φ x).vert = f x.vert) ∧
      (∀ y : DaniMainkar k H, (φ.symm y).vert = f.symm y.vert) := by
  have hsub : ∀ {A B : Type u} [LinearOrder A] [LinearOrder B]
      (GA : SimpleGraph A) (GB : SimpleGraph B) (ψ : DaniMainkar k GA ≃ₗ⁅k⁆ DaniMainkar k GB)
      (z : DaniMainkar k GA),
      z ∈ LieModule.lowerCentralSeries k (DaniMainkar k GA) (DaniMainkar k GA) 1 →
      ψ z ∈ LieModule.lowerCentralSeries k (DaniMainkar k GB) (DaniMainkar k GB) 1 := by
    intro A B _ _ GA GB ψ z hz
    let L_B := LieModule.lowerCentralSeries k (DaniMainkar k GB) (DaniMainkar k GB) 1
    let J : LieSubmodule k (DaniMainkar k GA) (DaniMainkar k GA) :=
      { carrier := { x : DaniMainkar k GA | ψ x ∈ L_B }
        add_mem' := fun {a b} ha hb ↦ by
          change ψ (a + b) ∈ L_B; rw [map_add]; exact add_mem ha hb
        zero_mem' := by change ψ 0 ∈ L_B; rw [map_zero]; exact zero_mem L_B
        smul_mem' := fun r x hx ↦ by
          change ψ (r • x) ∈ L_B; rw [map_smul]; exact L_B.smul_mem r hx
        lie_mem := fun {a m} hm ↦ by
          change ψ ⁅a, m⁆ ∈ L_B; rw [ψ.map_lie]; exact LieSubmodule.lie_mem L_B hm }
    have hle : LieModule.lowerCentralSeries k (DaniMainkar k GA) (DaniMainkar k GA) 1 ≤ J := by
      rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
        LieSubmodule.lie_le_iff]
      intro a _ b _
      change ψ ⁅a, b⁆ ∈ LieModule.lowerCentralSeries k (DaniMainkar k GB) (DaniMainkar k GB) 1
      rw [ψ.map_lie, LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
    exact hle hz
  have hmap : ∀ x : DaniMainkar k G, x ∈ edgeSubmodule k G ↔ φ x ∈ edgeSubmodule k H := fun x ↦ by
    rw [← lcs_one_eq_edge k G, ← lcs_one_eq_edge k H]
    exact ⟨hsub G H φ x, fun h ↦ by simpa using hsub H G φ.symm (φ x) h⟩
  have hcardE : Fintype.card (OrderedEdge G) = Fintype.card (OrderedEdge H) := by
    let eEdge : edgeSubmodule k G ≃ₗ[k] edgeSubmodule k H :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨φ x, (hmap x).mp hx⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨φ.symm y, (hmap (φ.symm y)).mpr (by simpa using hy)⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (φ.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (φ.apply_symm_apply y)
        map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ Subtype.ext (map_add φ _ _)
        map_smul' := fun _ ⟨_, _⟩ ↦ Subtype.ext (map_smul φ _ _) }
    have hdim : ∀ {A : Type u} [Fintype A] [LinearOrder A] (GA : SimpleGraph A)
        [DecidableRel GA.Adj],
        Module.finrank k (edgeSubmodule k GA) = Fintype.card (OrderedEdge GA) := fun GA _ ↦ by
      let e : edgeSubmodule k GA ≃ₗ[k] (OrderedEdge GA → k) :=
        { toFun := fun x ↦ x.val.edge, invFun := fun g ↦ ⟨⟨0, g⟩, rfl⟩
          left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
            ext i
            · exact congrFun hx.symm i
            · rfl)
          right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      rw [e.finrank_eq, Module.finrank_pi k]
    rw [← hdim G, eEdge.finrank_eq, hdim H]
  let f : (V → k) ≃ₗ[k] (W → k) :=
    { toFun := fun x ↦ (φ ⟨x, 0⟩).vert
      invFun := fun y ↦ (φ.symm ⟨y, 0⟩).vert
      left_inv := fun x ↦ by
        have hmem : φ ⟨x, 0⟩ - ⟨(φ ⟨x, 0⟩).vert, 0⟩ ∈ edgeSubmodule k H := by
          change (φ ⟨x, 0⟩ - ⟨(φ ⟨x, 0⟩).vert, 0⟩).vert = 0; simp
        have h0 : (φ.symm (φ ⟨x, 0⟩ - ⟨(φ ⟨x, 0⟩).vert, 0⟩)).vert = 0 :=
          (hmap _).mpr (by simpa using hmem)
        rw [map_sub, φ.symm_apply_apply] at h0; exact (sub_eq_zero.mp h0).symm
      right_inv := fun y ↦ by
        have hmem : φ.symm ⟨y, 0⟩ - ⟨(φ.symm ⟨y, 0⟩).vert, 0⟩ ∈ edgeSubmodule k G := by
          change (φ.symm ⟨y, 0⟩ - ⟨(φ.symm ⟨y, 0⟩).vert, 0⟩).vert = 0; simp
        have h0 : (φ (φ.symm ⟨y, 0⟩ - ⟨(φ.symm ⟨y, 0⟩).vert, 0⟩)).vert = 0 := (hmap _).mp hmem
        rw [map_sub, φ.apply_symm_apply] at h0; exact (sub_eq_zero.mp h0).symm
      map_add' := fun x₁ x₂ ↦ by
        have h : (⟨x₁ + x₂, 0⟩ : DaniMainkar k G) = ⟨x₁, 0⟩ + ⟨x₂, 0⟩ := by ext i <;> simp
        change (φ ⟨x₁ + x₂, 0⟩).vert = _; rw [h, map_add]; rfl
      map_smul' := fun r x ↦ by
        have h : (⟨r • x, 0⟩ : DaniMainkar k G) = r • ⟨x, 0⟩ := by ext i <;> simp
        change (φ ⟨r • x, 0⟩).vert = _; rw [h, map_smul]; rfl }
  have hbr_f : ∀ x : DaniMainkar k G, (φ x).vert = f x.vert := fun x ↦ by
    have hmem : x - ⟨x.vert, 0⟩ ∈ edgeSubmodule k G := by change (x - ⟨x.vert, 0⟩).vert = 0; simp
    have h0 : (φ (x - ⟨x.vert, 0⟩)).vert = 0 := (hmap _).mp hmem
    rw [map_sub] at h0; exact sub_eq_zero.mp h0
  have hbr_fsymm : ∀ y : DaniMainkar k H, (φ.symm y).vert = f.symm y.vert := fun y ↦ by
    have h := hbr_f (φ.symm y); rw [φ.apply_symm_apply] at h
    exact f.injective (h.symm.trans (f.apply_symm_apply y.vert).symm)
  exact ⟨hcardE, hmap, f, hbr_f, hbr_fsymm⟩

private def stepB_derivAlgEquiv (k : Type u) [Field k] {V W : Type u} [Fintype V] [Fintype W]
    [LinearOrder V] [LinearOrder W] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : DaniMainkar k G ≃ₗ⁅k⁆ DaniMainkar k H)
    (hmap : ∀ x : DaniMainkar k G, x ∈ edgeSubmodule k G ↔ φ x ∈ edgeSubmodule k H)
    (f : (V → k) ≃ₗ[k] (W → k))
    (hbr_f : ∀ x : DaniMainkar k G, (φ x).vert = f x.vert)
    (hbr_fsymm : ∀ y : DaniMainkar k H, (φ.symm y).vert = f.symm y.vert) :
    derivAlg k G ≃ₐ[k] derivAlg k H := by
  have hconj : ∀ {A B : Type u} [Fintype A] [Fintype B] [LinearOrder A] [LinearOrder B]
      {GA : SimpleGraph A} {GB : SimpleGraph B}
      (ψ : DaniMainkar k GA ≃ₗ⁅k⁆ DaniMainkar k GB)
      (hm : ∀ x, x ∈ edgeSubmodule k GA ↔ ψ x ∈ edgeSubmodule k GB)
      (g : (A → k) ≃ₗ[k] (B → k))
      (hg_f : ∀ z : DaniMainkar k GA, (ψ z).vert = g z.vert)
      (hg_s : ∀ y, (ψ.symm y).vert = g.symm y.vert)
      (D : Module.End k (A → k)),
      IsBracketDeriv k GA D →
        IsBracketDeriv k GB (g.toLinearMap.comp (D.comp g.symm.toLinearMap)) := by
    intro A B _ _ _ _ GA GB ψ hm g hg_f hg_s D ⟨D₂, hD₂⟩
    let D₂' : edgeSubmodule k GB →ₗ[k] edgeSubmodule k GB :=
      { toFun := fun z ↦ ⟨ψ (D₂ ⟨ψ.symm z.val, (hm _).mpr (by simp [z.property])⟩).val,
          (hm _).mp (D₂ _).property⟩
        map_add' := fun a b ↦ Subtype.ext <| by
          change ψ (D₂ ⟨ψ.symm (a.val + b.val), _⟩).val =
            ψ (D₂ ⟨ψ.symm a.val, _⟩).val + ψ (D₂ ⟨ψ.symm b.val, _⟩).val
          have h1 : (⟨ψ.symm (a.val + b.val),
              (hm _).mpr (by simp [add_mem a.property b.property])⟩ :
              edgeSubmodule k GA) =
              ⟨ψ.symm a.val, (hm _).mpr (by simp [a.property])⟩ +
              ⟨ψ.symm b.val, (hm _).mpr (by simp [b.property])⟩ := Subtype.ext (map_add ψ.symm _ _)
          rw [h1, map_add, Submodule.coe_add, map_add]
        map_smul' := fun r a ↦ Subtype.ext <| by
          change ψ (D₂ ⟨ψ.symm (r • a.val), _⟩).val = r • ψ (D₂ ⟨ψ.symm a.val, _⟩).val
          have h1 : (⟨ψ.symm (r • a.val),
              (hm _).mpr (by simp [Submodule.smul_mem _ r a.property])⟩ :
              edgeSubmodule k GA) = r • ⟨ψ.symm a.val, (hm _).mpr (by simp [a.property])⟩ :=
            Subtype.ext (map_smul ψ.symm r a.val)
          rw [h1, map_smul, SetLike.val_smul, map_smul] }
    refine ⟨D₂', fun x y ↦ ?_⟩
    change ψ (D₂ ⟨ψ.symm ⁅x, y⁆, _⟩).val = _
    have h1 : (⟨ψ.symm ⁅x, y⁆, (hm _).mpr (by simp [bracket_mem_edgeSubmodule x y])⟩ :
        edgeSubmodule k GA) = ⟨⁅ψ.symm x, ψ.symm y⁆, bracket_mem_edgeSubmodule _ _⟩ :=
      Subtype.ext (ψ.symm.map_lie x y)
    rw [h1, hD₂, map_add, ψ.map_lie, ψ.map_lie, ψ.apply_symm_apply, ψ.apply_symm_apply]
    have hx : ⁅ψ ⟨D (ψ.symm x).vert, 0⟩, y⁆ =
        ⁅(⟨g (D (g.symm x.vert)), 0⟩ : DaniMainkar k GB), y⁆ := by
      rw [← hg_s x]; ext i; · simp
      · simp [bracket_edge, hg_f ⟨D (ψ.symm x).vert, 0⟩]
    have hy : ⁅x, ψ ⟨D (ψ.symm y).vert, 0⟩⁆ =
        ⁅x, (⟨g (D (g.symm y.vert)), 0⟩ : DaniMainkar k GB)⁆ := by
      rw [← hg_s y]; ext i; · simp
      · simp [bracket_edge, hg_f ⟨D (ψ.symm y).vert, 0⟩]
    rw [hx, hy]; rfl
  exact
    { toFun := fun D ↦ ⟨f.toLinearMap.comp (D.val.comp f.symm.toLinearMap),
        hconj φ hmap f hbr_f hbr_fsymm D.val D.property⟩
      invFun := fun E ↦ ⟨f.symm.toLinearMap.comp (E.val.comp f.toLinearMap),
        hconj φ.symm (fun y ↦ by simpa using (hmap (φ.symm y)).symm) f.symm
          hbr_fsymm (fun x ↦ by simpa using hbr_f x) E.val E.property⟩
      left_inv := fun D ↦ Subtype.ext (LinearMap.ext fun _ ↦ by simp)
      right_inv := fun E ↦ Subtype.ext (LinearMap.ext fun _ ↦ by simp)
      map_mul' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ by simp)
      map_add' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ by simp)
      map_smul' := fun r D ↦ Subtype.ext (LinearMap.ext fun w ↦ by simp) }

private lemma stepC_block_equiv (k : Type u) [Field k] {V W : Type u} [Fintype V] [Fintype W]
    [LinearOrder V] [LinearOrder W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableEq (TwinClass G)] [DecidableEq (TwinClass H)]
    [∀ C : TwinClass G, Fintype (TwinBlk G C)] [∀ D : TwinClass H, Fintype (TwinBlk H D)]
    (Ψ : derivAlg k G ≃ₐ[k] derivAlg k H) :
    ∃ (Θ : BlockAlg k G ≃ₐ[k] BlockAlg k H) (β : TwinClass G ≃ TwinClass H),
      (∀ D : derivAlg k G, Θ (blockProj k G D) = blockProj k H (Ψ D)) ∧
      (∀ C : TwinClass G, Θ (Pi.single C 1) = Pi.single (β C) 1) ∧
      (∀ C : TwinClass G, Fintype.card (TwinBlk G C) = Fintype.card (TwinBlk H (β C))) := by
  let _ : Fintype (TwinClass G) := Fintype.ofFinite _
  let _ : Fintype (TwinClass H) := Fintype.ofFinite _
  classical
  have : ∀ C : TwinClass G, Nonempty (TwinBlk G C) := Quotient.ind fun v ↦ ⟨⟨v, rfl⟩⟩
  have : ∀ D : TwinClass H, Nonempty (TwinBlk H D) := Quotient.ind fun w ↦ ⟨⟨w, rfl⟩⟩
  have hker : ∀ D : derivAlg k G, blockProj k G D = 0 ↔ blockProj k H (Ψ D) = 0 := fun D ↦ by
    rw [blockProj_ker_iff_nil k G D, blockProj_ker_iff_nil k H (Ψ D)]
    exact ⟨fun h Y ↦ let ⟨m, h1, h0⟩ := h (Ψ.symm Y); ⟨m, h1, by
        simpa [map_pow, map_mul] using congrArg Ψ h0⟩,
      fun h Y ↦ let ⟨m, h1, h0⟩ := h (Ψ Y); ⟨m, h1, by
        simpa [map_pow, map_mul] using congrArg Ψ.symm h0⟩⟩
  let secG (M : BlockAlg k G) : derivAlg k G := (blockProj_surj k G M).choose
  have hsecG : ∀ M, blockProj k G (secG M) = M := fun M ↦ (blockProj_surj k G M).choose_spec
  let secH (N : BlockAlg k H) : derivAlg k H := (blockProj_surj k H N).choose
  have hsecH : ∀ N, blockProj k H (secH N) = N := fun N ↦ (blockProj_surj k H N).choose_spec
  let Θ : BlockAlg k G ≃ₐ[k] BlockAlg k H :=
    { toFun := fun M ↦ blockProj k H (Ψ (secG M))
      invFun := fun N ↦ blockProj k G (Ψ.symm (secH N))
      left_inv := fun M ↦ by
        have h0 : blockProj k G (secG M - Ψ.symm (secH (blockProj k H (Ψ (secG M))))) = 0 :=
          (hker _).mpr (by
            rw [map_sub Ψ, map_sub (blockProj k H), Ψ.apply_symm_apply, hsecH, sub_self])
        rw [map_sub (blockProj k G), hsecG, sub_eq_zero] at h0; exact h0.symm
      right_inv := fun N ↦ by
        have h1 : blockProj k G (Ψ.symm (secH N) - secG (blockProj k G (Ψ.symm (secH N)))) = 0 := by
          rw [map_sub (blockProj k G), hsecG, sub_self]
        have h2 := (hker _).mp h1
        rw [map_sub Ψ, Ψ.apply_symm_apply] at h2
        rw [map_sub (blockProj k H), hsecH, sub_eq_zero] at h2; exact h2.symm
      map_mul' := fun M₁ M₂ ↦ sub_eq_zero.mp <| by
        have h0 := (hker (secG (M₁ * M₂) - secG M₁ * secG M₂)).mp
          (by rw [map_sub (blockProj k G), map_mul (blockProj k G), hsecG, hsecG, hsecG, sub_self])
        rwa [map_sub Ψ, map_mul Ψ, map_sub (blockProj k H), map_mul (blockProj k H)] at h0
      map_add' := fun M₁ M₂ ↦ sub_eq_zero.mp <| by
        have h0 := (hker (secG (M₁ + M₂) - (secG M₁ + secG M₂))).mp
          (by rw [map_sub (blockProj k G), map_add (blockProj k G), hsecG, hsecG, hsecG, sub_self])
        rwa [map_sub Ψ, map_add Ψ, map_sub (blockProj k H), map_add (blockProj k H)] at h0
      map_smul' := fun r M ↦ sub_eq_zero.mp <| by
        have h0 := (hker (secG (r • M) - r • secG M)).mp
          (by rw [map_sub (blockProj k G), map_smul (blockProj k G), hsecG, hsecG, sub_self])
        rwa [map_sub Ψ, map_smul Ψ, map_sub (blockProj k H), map_smul (blockProj k H)] at h0 }
  have hcomm : ∀ D : derivAlg k G, Θ (blockProj k G D) = blockProj k H (Ψ D) := fun D ↦
    sub_eq_zero.mp <| by
      have h0 := (hker (secG (blockProj k G D) - D)).mp
        (by rw [map_sub (blockProj k G), hsecG, sub_self])
      rwa [map_sub Ψ, map_sub (blockProj k H)] at h0
  choose βf hβf using fun C : TwinClass G ↦ algEquiv_single_idem Θ C
  have hβ_bij : Function.Bijective βf := by
    refine ⟨fun C₁ C₂ heq ↦ ?_, fun D ↦ ?_⟩
    · have h := Θ.injective ((hβf C₁).trans (heq ▸ (hβf C₂).symm))
      by_contra hne; obtain ⟨v₀⟩ := (inferInstance : Nonempty (TwinBlk G C₁))
      have := congrArg (fun M : BlockAlg k G ↦ M C₁ (Pi.single v₀ 1) v₀) h
      simp [hne] at this
    · obtain ⟨C, hC⟩ := algEquiv_single_idem Θ.symm D
      refine ⟨C, ?_⟩
      have h2 : Θ (Pi.single C 1) = Pi.single D 1 := by
        simpa using (congrArg Θ hC).symm
      have h3 := (hβf C).symm.trans h2
      by_contra hne; obtain ⟨w₀⟩ := (inferInstance : Nonempty (TwinBlk H D))
      have := congrArg (fun M : BlockAlg k H ↦ M D (Pi.single w₀ 1) w₀) h3
      simp [hne] at this
  let β := Equiv.ofBijective βf hβ_bij
  have hcard : ∀ C : TwinClass G, Fintype.card (TwinBlk G C) = Fintype.card (TwinBlk H (β C)) :=
    fun C ↦ by
      have hdim_end : ∀ (α : Type u) [Fintype α] [DecidableEq α],
          Module.finrank k (Module.End k (α → k)) = Fintype.card α * Fintype.card α :=
        fun α _ _ ↦ by
          let eE : Module.End k (α → k) ≃ₗ[k] (α × α → k) :=
            { toFun := fun M p ↦ M (Pi.single p.2 1) p.1
              invFun := fun g ↦
                { toFun := fun v a ↦ ∑ b : α, v b * g (a, b)
                  map_add' := fun _ _ ↦ by ext a; simp [add_mul, Finset.sum_add_distrib]
                  map_smul' := fun _ _ ↦ by ext a; simp [mul_assoc, Finset.mul_sum] }
              left_inv := fun M ↦ LinearMap.ext fun v ↦ funext fun a ↦ by
                have hv : v = ∑ b : α, v b • Pi.single b (1 : k) := by
                  ext x; simp [Pi.single_apply]
                conv_rhs => rw [hv]
                rw [map_sum, Finset.sum_apply]
                exact Finset.sum_congr rfl fun b _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
              right_inv := fun g ↦ funext fun ⟨a, b⟩ ↦ by
                simp [Pi.single_apply]
              map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          rw [eE.finrank_eq, Module.finrank_pi k, Fintype.card_prod]
      have hdim : ∀ {A : Type u} [Fintype A] [LinearOrder A] (GA : SimpleGraph A)
          [DecidableEq (TwinClass GA)] [∀ C₀, Fintype (TwinBlk GA C₀)] (C₀ : TwinClass GA),
          Module.finrank k (LinearMap.range (LinearMap.mulLeft k
            (Pi.single C₀ (1 : Module.End k (TwinBlk GA C₀ → k)) : BlockAlg k GA))) =
          Fintype.card (TwinBlk GA C₀) * Fintype.card (TwinBlk GA C₀) := fun GA _ _ C₀ ↦ by
        let eI : LinearMap.range (LinearMap.mulLeft k
            (Pi.single C₀ (1 : Module.End k (TwinBlk GA C₀ → k)) : BlockAlg k GA)) ≃ₗ[k]
            Module.End k (TwinBlk GA C₀ → k) :=
          { toFun := fun x ↦ x.val C₀
            invFun := fun M ↦ ⟨Pi.single C₀ M, ⟨Pi.single C₀ M, funext fun C' ↦ by
              by_cases h : C' = C₀
              · subst h; rw [LinearMap.mulLeft_apply, Pi.mul_apply, Pi.single_eq_same, one_mul]
              · rw [LinearMap.mulLeft_apply, Pi.mul_apply, Pi.single_eq_of_ne h, zero_mul,
                  Pi.single_eq_of_ne h]⟩⟩
            left_inv := fun ⟨_, hx⟩ ↦ Subtype.ext <| by
              rcases hx with ⟨y, hy⟩; exact funext fun C' ↦ by
                have hyC := congrFun hy.symm C'
                rw [LinearMap.mulLeft_apply, Pi.mul_apply] at hyC
                by_cases h : C' = C₀
                · subst h; simp
                · simp only [Pi.single_eq_of_ne h, zero_mul] at hyC ⊢; exact hyC.symm
            right_inv := fun _ ↦ by simp, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        rw [eI.finrank_eq, hdim_end]
      let eGH : LinearMap.range (LinearMap.mulLeft k
            (Pi.single C (1 : Module.End k (TwinBlk G C → k)) : BlockAlg k G)) ≃ₗ[k]
          LinearMap.range (LinearMap.mulLeft k
            (Pi.single (β C) (1 : Module.End k (TwinBlk H (β C) → k)) : BlockAlg k H)) :=
        { toFun := fun ⟨x, hx⟩ ↦ ⟨Θ x, by
            rcases hx with ⟨y, hy⟩
            refine ⟨Θ y, ?_⟩
            rw [← hy, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, map_mul,
              show Θ (Pi.single C 1) = Pi.single (β C) 1 from hβf C]⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨Θ.symm x, by
            rcases hx with ⟨y, hy⟩
            refine ⟨Θ.symm y, ?_⟩
            rw [← hy, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, map_mul,
              show Θ.symm (Pi.single (β C) 1) = Pi.single C 1 from
                Θ.injective (by rw [Θ.apply_symm_apply, hβf C]; rfl)]⟩
          left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (Θ.symm_apply_apply x)
          right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (Θ.apply_symm_apply x)
          map_add' := fun _ _ ↦ Subtype.ext (map_add Θ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul Θ _ _) }
      have heq := eGH.finrank_eq
      rw [hdim G C, hdim H (β C)] at heq; nlinarith
  exact ⟨Θ, β, hcomm, hβf, hcard⟩

private lemma stepD_graph_iso (k : Type u) [Field k] {V W : Type u} [Fintype V] [Fintype W]
    [LinearOrder V] [LinearOrder W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableEq (TwinClass G)] [DecidableEq (TwinClass H)]
    [∀ C : TwinClass G, Fintype (TwinBlk G C)] [∀ D : TwinClass H, Fintype (TwinBlk H D)]
    (φ : DaniMainkar k G ≃ₗ⁅k⁆ DaniMainkar k H)
    (hcardE : Fintype.card (OrderedEdge G) = Fintype.card (OrderedEdge H))
    (f : (V → k) ≃ₗ[k] (W → k)) (hbr_f : ∀ x : DaniMainkar k G, (φ x).vert = f x.vert)
    (Ψ : derivAlg k G ≃ₐ[k] derivAlg k H)
    (hΨ_apply : ∀ (D : derivAlg k G) (x : V → k), f (D.val x) = (Ψ D).val (f x))
    (Θ : BlockAlg k G ≃ₐ[k] BlockAlg k H) (β : TwinClass G ≃ TwinClass H)
    (hcomm : ∀ D : derivAlg k G, Θ (blockProj k G D) = blockProj k H (Ψ D))
    (hβ_spec : ∀ C : TwinClass G, Θ (Pi.single C 1) = Pi.single (β C) 1)
    (hcard_blk : ∀ C : TwinClass G, Fintype.card (TwinBlk G C) = Fintype.card (TwinBlk H (β C))) :
    Nonempty (G ≃g H) := by
  let clsV (v : V) : TwinClass G := Quotient.mk (twinSetoid G) v
  let clsW (w : W) : TwinClass H := Quotient.mk (twinSetoid H) w
  let eFib (C : TwinClass G) : TwinBlk G C ≃ TwinBlk H (β C) :=
    Fintype.equivOfCardEq (hcard_blk C)
  let σ : V ≃ W :=
    { toFun := fun v ↦ (eFib (clsV v) ⟨v, rfl⟩).val
      invFun := fun w ↦ ((eFib (β.symm (clsW w))).symm ⟨w, by simp [clsW]⟩).val
      left_inv := fun v ↦ by
        have h2 : β.symm (clsW (eFib (clsV v) ⟨v, rfl⟩).val) = clsV v := by
          rw [show clsW _ = β (clsV v) from (eFib (clsV v) ⟨v, rfl⟩).property,
            Equiv.symm_apply_apply]
        have hcast : ∀ {C₁ C₂ : TwinClass G} (h : C₁ = C₂) (y : TwinBlk H (β C₁)),
            ((eFib C₂).symm ⟨y.val, h ▸ y.property⟩).val = ((eFib C₁).symm y).val :=
          fun h _ ↦ by subst h; rfl
        simpa using hcast h2.symm (eFib (clsV v) ⟨v, rfl⟩)
      right_inv := fun w ↦ by
        have h1 : clsV ((eFib (β.symm (clsW w))).symm ⟨w, by simp [clsW]⟩).val = β.symm (clsW w) :=
          ((eFib (β.symm (clsW w))).symm ⟨w, by simp [clsW]⟩).property
        have hcast : ∀ {C₁ C₂ : TwinClass G} (h : C₁ = C₂) (y : TwinBlk H (β C₁)),
            (eFib C₂ ⟨((eFib C₁).symm y).val, h ▸ ((eFib C₁).symm y).property⟩).val = y.val :=
          fun h _ ↦ by subst h; simp
        exact hcast h1.symm ⟨w, by simp [clsW]⟩ }
  have hσ_cls : ∀ v : V, clsW (σ v) = β (clsV v) := fun v ↦ (eFib (clsV v) ⟨v, rfl⟩).property
  have hlift : ∀ v : V, ∃ x : V → k,
      (∀ u : V, x u ≠ 0 → clsV u ≤ clsV v) ∧
      (∀ u : V, clsV u = clsV v → x u = if u = v then 1 else 0) ∧
      (∀ w : W, f x w ≠ 0 → clsW w = β (clsV v)) := fun v ↦ by
    let C := clsV v; let D := β C
    let pD : derivAlg k H := ⟨mkTwinProj k H D, mkTwinProj_mem k H D⟩
    let qD : derivAlg k G := Ψ.symm pD
    have hq_blk : blockProj k G qD = Pi.single C 1 := Θ.injective <| by
      rw [hcomm qD, show Ψ qD = pD from Ψ.apply_symm_apply pD, hβ_spec C]
      refine funext fun D' ↦ LinearMap.ext fun u ↦ funext fun w ↦ ?_
      change blockProj k H pD D' u w = ((Pi.single D 1 : BlockAlg k H) D') u w
      by_cases hD' : D' = D
      · subst hD'; simp [blockProj, pD, mkTwinProj, w.property]
      · have hne : Quotient.mk (twinSetoid H) w.val ≠ D := fun h ↦ hD' (w.property.symm.trans h)
        simp [blockProj, pD, mkTwinProj, hne, hD']
    have hidem : ∀ y : V → k, qD.val (qD.val y) = qD.val y := fun y ↦ by
      have hp_id : pD * pD = pD := Subtype.ext (LinearMap.ext fun w ↦ funext fun a ↦ by
        dsimp only [Subalgebra.coe_mul, Module.End.mul_eq_comp, LinearMap.comp_apply,
          pD, mkTwinProj, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs <;> rfl)
      exact LinearMap.congr_fun (congrArg Subtype.val (show qD * qD = qD by
        dsimp only [qD]; rw [← map_mul, hp_id])) y
    have hsupp_q : ∀ y : V → k, ∀ u : V, qD.val y u ≠ 0 → clsV u ≤ C := fun y u hu ↦ by
      let _ : Fintype (TwinClass G) := Fintype.ofFinite _
      classical
      by_contra hnot
      let bad : Finset (TwinClass G) := Finset.univ.filter fun C' ↦
        ¬(C' ≤ C) ∧ ∃ u' : V, clsV u' = C' ∧ qD.val y u' ≠ 0
      obtain ⟨M, hMmem, hMmax⟩ := Finset.exists_maximal
        (s := bad) ⟨clsV u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot, u, rfl, hu⟩⟩
      obtain ⟨hMnot, u₁, hu₁C, hu₁nz⟩ := (Finset.mem_filter.mp hMmem).2
      have hqM : blockProj k G qD M = 0 := by
        rw [hq_blk, Pi.single_eq_of_ne (fun h ↦ hMnot (by rw [h]))]
      have hdec : qD.val y u₁ = ∑ b : V, qD.val y b * qD.val (Pi.single b 1) u₁ := by
        have hy' : qD.val y = ∑ b : V, qD.val y b • Pi.single b (1 : k) := by
          ext z; simp [Pi.single_apply]
        conv_lhs => rw [← hidem y, hy']
        rw [map_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
      refine hu₁nz (hdec.trans (Finset.sum_eq_zero fun b _ ↦ ?_))
      by_cases hb : qD.val y b = 0
      · rw [hb, zero_mul]
      · by_cases hqb : qD.val (Pi.single b 1) u₁ = 0
        · rw [hqb, mul_zero]
        · have hle : M ≤ clsV b := hu₁C ▸ isBracketDeriv_mp qD.property u₁ b hqb
          have hbbad : clsV b ∈ bad := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fun hbc ↦ hMnot (le_trans hle hbc), b, rfl, hb⟩
          have hEq : clsV b = M := le_antisymm (hMmax hbbad hle) hle
          have h0 := congrArg (fun E ↦ E (Pi.single ⟨b, hEq⟩ 1) ⟨u₁, hu₁C⟩) hqM
          have h0' : qD.val (Pi.single b 1) u₁ = 0 := by
            simp only [blockProj, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
              LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, LinearMap.zero_apply] at h0
            convert h0 using 2
            funext z; by_cases hzb : z = b
            · subst hzb
              rw [Pi.single_eq_same, dite_eq_left hEq, Pi.single_eq_same]
            · split_ifs <;> simp [hzb]
          exact absurd h0' hqb
    refine ⟨qD.val (Pi.single v 1), hsupp_q (Pi.single v 1), fun u huC ↦ ?_, fun w hfw ↦ ?_⟩
    · have h1 := congrArg (fun E ↦ E C (Pi.single ⟨v, rfl⟩ 1) ⟨u, huC⟩) hq_blk
      have h1' : qD.val (Pi.single v 1) u = if u = v then 1 else 0 := by
        simp only [blockProj, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same, one_apply_eq_self,
          Pi.single_apply, Subtype.ext_iff] at h1
        convert h1 using 2
        funext z; by_cases hzv : z = v
        · subst hzv
          rw [Pi.single_eq_same, dite_eq_left rfl, ite_eq_left rfl]
        · split_ifs <;> simp [hzv]
      exact h1'
    · have heq : f (qD.val (Pi.single v 1)) w = pD.val (f (Pi.single v 1)) w := by
        rw [hΨ_apply qD (Pi.single v 1), Ψ.apply_symm_apply]
      rw [heq] at hfw; dsimp [pD, mkTwinProj] at hfw
      split_ifs at hfw with hw
      · exact hw
      · exact absurd rfl hfw
  have hσ_adj : ∀ a b : V, G.Adj a b → H.Adj (σ a) (σ b) := fun a b hab ↦ by
    obtain ⟨xa, hxa_le, hxa_eq, hxa_f⟩ := hlift a
    obtain ⟨xb, hxb_le, hxb_eq, hxb_f⟩ := hlift b
    let e₀ : OrderedEdge G :=
      if hlt : a < b then ⟨(a, b), hlt, hab⟩
      else ⟨(b, a), lt_of_le_of_ne (not_lt.mp hlt) hab.ne.symm, hab.symm⟩
    have hbr_ne : ⁅(⟨xa, 0⟩ : DaniMainkar k G), (⟨xb, 0⟩ : DaniMainkar k G)⁆ ≠ 0 := fun h0 ↦ by
      have he := congrArg (fun z : DaniMainkar k G ↦ z.edge e₀) h0
      simp only [bracket_edge, zero_edge, Pi.zero_apply] at he
      have hprod : xa b * xb a = 0 := by
        by_cases heq : clsV a = clsV b
        · rw [hxa_eq b heq.symm, ite_eq_right hab.ne.symm, zero_mul]
        · by_cases hle : clsV b ≤ clsV a
          · rw [show xb a = 0 by by_contra h; exact heq (le_antisymm (hxb_le a h) hle), mul_zero]
          · rw [show xa b = 0 by by_contra h; exact hle (hxa_le b h), zero_mul]
      have ha1 : xa a = 1 := by simpa using hxa_eq a rfl
      have hb1 : xb b = 1 := by simpa using hxb_eq b rfl
      dsimp only [e₀] at he
      split_ifs at he
      · dsimp only at he; rw [ha1, hb1, hprod] at he; simp at he
      · dsimp only at he; rw [ha1, hb1, hprod] at he; simp at he
    have hbr_H : ⁅(⟨f xa, 0⟩ : DaniMainkar k H), (⟨f xb, 0⟩ : DaniMainkar k H)⁆ ≠ 0 := fun h0 ↦ by
      have hphi : ⁅φ ⟨xa, 0⟩, φ ⟨xb, 0⟩⁆ = 0 := by
        ext i; · simp
        · simpa [bracket_edge, hbr_f] using congrArg (fun z : DaniMainkar k H ↦ z.edge i) h0
      rw [← φ.map_lie] at hphi; exact hbr_ne (φ.injective (hphi.trans (map_zero φ).symm))
    obtain ⟨e, he⟩ : ∃ e : OrderedEdge H, f xa e.val.1 * f xb e.val.2 ≠ 0 ∨
        f xa e.val.2 * f xb e.val.1 ≠ 0 := by
      by_contra h; push Not at h
      exact hbr_H (by
        ext e
        · exact rfl
        · simp only [bracket_edge, (h e).1, (h e).2, sub_self, zero_edge, Pi.zero_apply])
    rcases he with h1 | h2
    · exact adj_of_twin H
        (Quotient.exact ((hxa_f e.val.1 (left_ne_zero_of_mul h1)).trans (hσ_cls a).symm))
        (Quotient.exact ((hxb_f e.val.2 (right_ne_zero_of_mul h1)).trans (hσ_cls b).symm))
        e.property.2 (σ.injective.ne hab.ne)
    · exact adj_of_twin H
        (Quotient.exact ((hxa_f e.val.2 (left_ne_zero_of_mul h2)).trans (hσ_cls a).symm))
        (Quotient.exact ((hxb_f e.val.1 (right_ne_zero_of_mul h2)).trans (hσ_cls b).symm))
        e.property.2.symm (σ.injective.ne hab.ne)
  let edgeMap : OrderedEdge G → OrderedEdge H := fun e ↦
    if hlt : σ e.val.1 < σ e.val.2 then ⟨(σ e.val.1, σ e.val.2), hlt, hσ_adj _ _ e.property.2⟩
    else ⟨(σ e.val.2, σ e.val.1),
      lt_of_le_of_ne (not_lt.mp hlt) (σ.injective.ne (ne_of_gt e.property.1)),
      (hσ_adj _ _ e.property.2).symm⟩
  have hedge_inj : Function.Injective edgeMap := fun e₁ e₂ heq ↦ by
    have hsym : s(σ e₁.val.1, σ e₁.val.2) = s(σ e₂.val.1, σ e₂.val.2) := by
      have hv := congrArg (fun e : OrderedEdge H ↦ s(e.val.1, e.val.2)) heq
      dsimp only [edgeMap] at hv
      split_ifs at hv
      · exact hv
      · exact hv.trans Sym2.eq_swap
      · exact Sym2.eq_swap.trans hv
      · exact Sym2.eq_swap.trans (hv.trans Sym2.eq_swap)
    rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (Prod.ext (σ.injective h1) (σ.injective h2))
    · exact absurd (lt_trans e₁.property.1
        (by rw [σ.injective h1, σ.injective h2]; exact e₂.property.1)) (lt_irrefl _)
  have hedge_surj := ((Fintype.bijective_iff_injective_and_card edgeMap).mpr ⟨hedge_inj, hcardE⟩).2
  refine ⟨{ toEquiv := σ, map_rel_iff' := fun {a b} ↦ ⟨fun hadj ↦ ?_, hσ_adj a b⟩ }⟩
  have hne : a ≠ b := fun h ↦ H.loopless.irrefl (σ a) (h ▸ hadj)
  let eH : OrderedEdge H :=
    if hlt : σ a < σ b then ⟨(σ a, σ b), hlt, hadj⟩
    else ⟨(σ b, σ a), lt_of_le_of_ne (not_lt.mp hlt) (σ.injective.ne hne.symm), hadj.symm⟩
  obtain ⟨eG, heG⟩ := hedge_surj eH
  have hsym : s(σ eG.val.1, σ eG.val.2) = s(σ a, σ b) := by
    have hv := congrArg (fun e : OrderedEdge H ↦ s(e.val.1, e.val.2)) heG
    dsimp only [edgeMap, eH] at hv
    split_ifs at hv
    · exact hv
    · exact hv.trans Sym2.eq_swap
    · exact Sym2.eq_swap.trans hv
    · exact Sym2.eq_swap.trans (hv.trans Sym2.eq_swap)
  rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← σ.injective h1, ← σ.injective h2]; exact eG.property.2
  · rw [← σ.injective h1, ← σ.injective h2]; exact eG.property.2.symm

/-- Graph-isomorphism rigidity (Mainkar 2015; Aldi–Bevins 2024): over any field `k`,
two finite simple graphs are isomorphic iff their Dani–Mainkar Lie algebras are isomorphic. -/
theorem iso_iff_lieEquiv (k : Type u) [Field k] {V W : Type u} [Finite V] [Finite W]
    [LinearOrder V] [LinearOrder W] (G : SimpleGraph V) (H : SimpleGraph W) :
    Nonempty (G ≃g H) ↔ Nonempty (DaniMainkar k G ≃ₗ⁅k⁆ DaniMainkar k H) := by
  refine ⟨fun ⟨φ⟩ ↦ ⟨isoEquiv φ⟩, fun ⟨φ⟩ ↦ ?_⟩
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  classical
  let _ : Fintype (TwinClass G) := Fintype.ofFinite _
  let _ : Fintype (TwinClass H) := Fintype.ofFinite _
  let _ : ∀ C : TwinClass G, Fintype (TwinBlk G C) := fun _ ↦ Fintype.ofFinite _
  let _ : ∀ D : TwinClass H, Fintype (TwinBlk H D) := fun _ ↦ Fintype.ofFinite _
  obtain ⟨hcardE, hmap, f, hbr_f, hbr_fsymm⟩ := stepA_vert_equiv k φ
  let Ψ := stepB_derivAlgEquiv k φ hmap f hbr_f hbr_fsymm
  obtain ⟨Θ, β, hcomm, hβ_spec, hcard_blk⟩ := stepC_block_equiv k Ψ
  exact stepD_graph_iso k φ hcardE f hbr_f Ψ (fun D x ↦ by simp [Ψ, stepB_derivAlgEquiv])
    Θ β hcomm hβ_spec hcard_blk

end Rigidity

end DaniMainkar
