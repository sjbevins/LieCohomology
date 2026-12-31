/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.Hypergraph.RigidityDeriv

/-!
# Hypergraph-isomorphism rigidity for 2-step nilpotent `L_∞`-algebras

Proves `Hypergraph.hypergraph_iso_iff_lInfEquiv` (Aldi–Bevins 2024, Thm. 7) over **every** field
`k` (no characteristic-zero assumption and no algebraic groups): two finite simple hypergraphs are
isomorphic iff their associated 2-step nilpotent `L_∞`-algebras are isomorphic.
-/

@[expose] public section

universe u

namespace Hypergraph

open DaniMainkarHypergraph

section HypergraphRigidity

/-- Step A: an `L_∞`-isomorphism preserves the edge submodules, so the graphs have equally many
edges, and it induces a linear equivalence `f` of vertex coordinates compatible with `φ`. -/
private lemma stepAVertEquiv (k : Type u) [Field k] {V W : Type u} [Finite V] [Finite W]
    [LinearOrder V] [LinearOrder W] {G : SimpleHypergraph V} {H : SimpleHypergraph W}
    (φ : LInfEquiv k G H) :
    G.edges.card = H.edges.card ∧
    (∀ x : DaniMainkarHypergraph k G,
      x ∈ edgeSubmodule k G ↔ φ.toLinearEquiv x ∈ edgeSubmodule k H) ∧
    ∃ f : (V → k) ≃ₗ[k] (W → k),
      (∀ x : DaniMainkarHypergraph k G, (φ.toLinearEquiv x).vert = f x.vert) ∧
      (∀ y : DaniMainkarHypergraph k H, (φ.toLinearEquiv.symm y).vert = f.symm y.vert) := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  have hsub : ∀ {A B : Type u} [Finite A] [Finite B] [LinearOrder A] [LinearOrder B]
      (GA : SimpleHypergraph A) (GB : SimpleHypergraph B) (ψ : LInfEquiv k GA GB)
      (z : DaniMainkarHypergraph k GA), z ∈ edgeSubmodule k GA →
      ψ.toLinearEquiv z ∈ edgeSubmodule k GB := by
    intro A B _ _ _ _ GA GB ψ z hz
    rw [← commutatorSubmodule_eq_edgeSubmodule (k := k) (G := GA)] at hz
    rw [← commutatorSubmodule_eq_edgeSubmodule (k := k) (G := GB)]
    refine (iSup_le (fun m ↦ Submodule.span_le.mpr ?_) :
      (⨆ m, Submodule.span k (Set.range (bracket k GA m))) ≤
        (⨆ m, Submodule.span k (Set.range (bracket k GB m))).comap
          ψ.toLinearEquiv.toLinearMap) hz
    rintro _ ⟨x, rfl⟩
    change ψ.toLinearEquiv (bracket k GA m x) ∈
      ⨆ m' : ℕ, Submodule.span k (Set.range (bracket k GB m'))
    rw [ψ.map_bracket]
    exact Submodule.mem_iSup_of_mem m (Submodule.subset_span ⟨ψ.toLinearEquiv ∘ x, rfl⟩)
  have hmap : ∀ x : DaniMainkarHypergraph k G,
      x ∈ edgeSubmodule k G ↔ φ.toLinearEquiv x ∈ edgeSubmodule k H := fun x ↦
    ⟨hsub G H φ x, fun h ↦ by
      have := hsub H G φ.symm (φ.toLinearEquiv x) h
      have hinv : φ.symm.toLinearEquiv (φ.toLinearEquiv x) = x :=
        φ.toLinearEquiv.symm_apply_apply x
      rwa [hinv] at this⟩
  have hcardE : G.edges.card = H.edges.card := by
    let eEdge : edgeSubmodule k G ≃ₗ[k] edgeSubmodule k H :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨φ.toLinearEquiv x, (hmap x).mp hx⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨φ.toLinearEquiv.symm y,
          (hmap (φ.toLinearEquiv.symm y)).mpr (by simpa using hy)⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (φ.toLinearEquiv.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (φ.toLinearEquiv.apply_symm_apply y)
        map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ Subtype.ext (map_add φ.toLinearEquiv _ _)
        map_smul' := fun _ ⟨_, _⟩ ↦ Subtype.ext (map_smul φ.toLinearEquiv _ _) }
    rw [← finrank_edgeSubmodule (k := k) (G := G), eEdge.finrank_eq,
      finrank_edgeSubmodule (k := k) (G := H)]
  let f : (V → k) ≃ₗ[k] (W → k) :=
    { toFun := fun x ↦ (φ.toLinearEquiv ⟨x, 0⟩).vert
      invFun := fun y ↦ (φ.toLinearEquiv.symm ⟨y, 0⟩).vert
      left_inv := fun x ↦ by
        have hmem : φ.toLinearEquiv ⟨x, 0⟩ - ⟨(φ.toLinearEquiv ⟨x, 0⟩).vert, 0⟩ ∈
            edgeSubmodule k H := by
          change (φ.toLinearEquiv ⟨x, 0⟩ - ⟨(φ.toLinearEquiv ⟨x, 0⟩).vert, 0⟩).vert = 0; simp
        have h0 : (φ.toLinearEquiv.symm
            (φ.toLinearEquiv ⟨x, 0⟩ - ⟨(φ.toLinearEquiv ⟨x, 0⟩).vert, 0⟩)).vert = 0 :=
          (hmap _).mpr (by simp)
        rw [map_sub, φ.toLinearEquiv.symm_apply_apply] at h0; exact (sub_eq_zero.mp h0).symm
      right_inv := fun y ↦ by
        have hmem : φ.toLinearEquiv.symm ⟨y, 0⟩ - ⟨(φ.toLinearEquiv.symm ⟨y, 0⟩).vert, 0⟩ ∈
            edgeSubmodule k G := by
          change (φ.toLinearEquiv.symm ⟨y, 0⟩ - ⟨(φ.toLinearEquiv.symm ⟨y, 0⟩).vert, 0⟩).vert = 0
          simp
        have h0 : (φ.toLinearEquiv
            (φ.toLinearEquiv.symm ⟨y, 0⟩ - ⟨(φ.toLinearEquiv.symm ⟨y, 0⟩).vert, 0⟩)).vert = 0 :=
          (hmap _).mp hmem
        rw [map_sub, φ.toLinearEquiv.apply_symm_apply] at h0; exact (sub_eq_zero.mp h0).symm
      map_add' := fun x₁ x₂ ↦ by
        have h : (⟨x₁ + x₂, 0⟩ : DaniMainkarHypergraph k G) = ⟨x₁, 0⟩ + ⟨x₂, 0⟩ := by ext <;> simp
        change (φ.toLinearEquiv ⟨x₁ + x₂, 0⟩).vert = _; rw [h, map_add]; rfl
      map_smul' := fun r x ↦ by
        have h : (⟨r • x, 0⟩ : DaniMainkarHypergraph k G) = r • ⟨x, 0⟩ := by ext <;> simp
        change (φ.toLinearEquiv ⟨r • x, 0⟩).vert = _; rw [h, map_smul]; rfl }
  have hbr_f : ∀ x : DaniMainkarHypergraph k G, (φ.toLinearEquiv x).vert = f x.vert := fun x ↦ by
    have hmem : x - ⟨x.vert, 0⟩ ∈ edgeSubmodule k G := by change (x - ⟨x.vert, 0⟩).vert = 0; simp
    have h0 : (φ.toLinearEquiv (x - ⟨x.vert, 0⟩)).vert = 0 := (hmap _).mp hmem
    rw [map_sub] at h0; exact sub_eq_zero.mp h0
  have hbr_fsymm : ∀ y : DaniMainkarHypergraph k H,
      (φ.toLinearEquiv.symm y).vert = f.symm y.vert := fun y ↦ by
    have h := hbr_f (φ.toLinearEquiv.symm y); rw [φ.toLinearEquiv.apply_symm_apply] at h
    exact f.injective (h.symm.trans (f.apply_symm_apply y.vert).symm)
  exact ⟨hcardE, hmap, f, hbr_f, hbr_fsymm⟩

/-- Step B: conjugation by the vertex equivalence `f` identifies the derivation algebras. -/
private def stepBDerivAlgEquiv (k : Type u) [Field k] {V W : Type u} [Fintype V] [Fintype W]
    [LinearOrder V] [LinearOrder W] {G : SimpleHypergraph V} {H : SimpleHypergraph W}
    (φ : LInfEquiv k G H)
    (hmap : ∀ x : DaniMainkarHypergraph k G,
      x ∈ edgeSubmodule k G ↔ φ.toLinearEquiv x ∈ edgeSubmodule k H)
    (f : (V → k) ≃ₗ[k] (W → k))
    (hbr_f : ∀ x : DaniMainkarHypergraph k G, (φ.toLinearEquiv x).vert = f x.vert)
    (hbr_fsymm : ∀ y : DaniMainkarHypergraph k H, (φ.toLinearEquiv.symm y).vert = f.symm y.vert) :
    hyperDerivAlg k G ≃ₐ[k] hyperDerivAlg k H := by
  have hconj : ∀ {A B : Type u} [Fintype A] [Fintype B] [LinearOrder A] [LinearOrder B]
      {GA : SimpleHypergraph A} {GB : SimpleHypergraph B}
      (ψ : LInfEquiv k GA GB)
      (hm : ∀ x, x ∈ edgeSubmodule k GA ↔ ψ.toLinearEquiv x ∈ edgeSubmodule k GB)
      (g : (A → k) ≃ₗ[k] (B → k))
      (hg_f : ∀ z : DaniMainkarHypergraph k GA, (ψ.toLinearEquiv z).vert = g z.vert)
      (hg_s : ∀ y, (ψ.toLinearEquiv.symm y).vert = g.symm y.vert)
      (D : Module.End k (A → k)),
      IsHyperDeriv k GA D →
        IsHyperDeriv k GB (g.toLinearMap.comp (D.comp g.symm.toLinearMap)) := by
    intro A B _ _ _ _ GA GB ψ hm g hg_f hg_s D hD m
    obtain ⟨Dm, hDm⟩ := hD m
    let Dm' : edgeSubmodule k GB →ₗ[k] edgeSubmodule k GB :=
      { toFun := fun z ↦
          ⟨ψ.toLinearEquiv (Dm ⟨ψ.toLinearEquiv.symm z.val, (hm _).mpr (by simp [z.property])⟩).val,
            (hm _).mp (Dm _).property⟩
        map_add' := fun a b ↦ Subtype.ext <| by
          change ψ.toLinearEquiv (Dm ⟨ψ.toLinearEquiv.symm (a.val + b.val), _⟩).val =
            ψ.toLinearEquiv (Dm ⟨ψ.toLinearEquiv.symm a.val, _⟩).val +
            ψ.toLinearEquiv (Dm ⟨ψ.toLinearEquiv.symm b.val, _⟩).val
          have h1 : (⟨ψ.toLinearEquiv.symm (a.val + b.val),
              (hm _).mpr (by simp [add_mem a.property b.property])⟩ : edgeSubmodule k GA) =
              ⟨ψ.toLinearEquiv.symm a.val, (hm _).mpr (by simp [a.property])⟩ +
              ⟨ψ.toLinearEquiv.symm b.val, (hm _).mpr (by simp [b.property])⟩ :=
            Subtype.ext (map_add ψ.toLinearEquiv.symm _ _)
          rw [h1, map_add, Submodule.coe_add, map_add]
        map_smul' := fun r a ↦ Subtype.ext <| by
          change ψ.toLinearEquiv (Dm ⟨ψ.toLinearEquiv.symm (r • a.val), _⟩).val =
            r • ψ.toLinearEquiv (Dm ⟨ψ.toLinearEquiv.symm a.val, _⟩).val
          have h1 : (⟨ψ.toLinearEquiv.symm (r • a.val),
              (hm _).mpr (by simp [Submodule.smul_mem _ r a.property])⟩ : edgeSubmodule k GA) =
              r • ⟨ψ.toLinearEquiv.symm a.val, (hm _).mpr (by simp [a.property])⟩ :=
            Subtype.ext (map_smul ψ.toLinearEquiv.symm r a.val)
          rw [h1, map_smul, SetLike.val_smul, map_smul] }
    refine ⟨Dm', fun x ↦ ?_⟩
    change ψ.toLinearEquiv (Dm ⟨ψ.toLinearEquiv.symm (bracket k GB m x), _⟩).val = _
    have h1 : (⟨ψ.toLinearEquiv.symm (bracket k GB m x),
        (hm _).mpr (by simp [bracket_mem_edgeSubmodule m x])⟩ : edgeSubmodule k GA) =
        ⟨bracket k GA m (ψ.toLinearEquiv.symm ∘ x), bracket_mem_edgeSubmodule _ _⟩ :=
      Subtype.ext (ψ.symm.map_bracket m x)
    rw [h1, hDm, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ψ.map_bracket]
    ext e
    · rfl
    · by_cases he : e.val.card = m
      · rw [bracket_edge_of_card_eq m _ e he, bracket_edge_of_card_eq m _ e he]
        congr 1; ext i q; simp only [Function.comp_apply]
        by_cases hi : i = r
        · subst hi
          simp only [Function.update_self, hg_f, hg_s]; rfl
        · simp [hi]
      · rw [bracket_edge_of_card_ne m _ e he, bracket_edge_of_card_ne m _ e he]
  exact
    { toFun := fun D ↦ ⟨f.toLinearMap.comp (D.val.comp f.symm.toLinearMap),
        hconj φ hmap f hbr_f hbr_fsymm D.val D.property⟩
      invFun := fun E ↦ ⟨f.symm.toLinearMap.comp (E.val.comp f.toLinearMap),
        hconj φ.symm (fun y ↦ by
            have := (hmap (φ.toLinearEquiv.symm y)).symm
            change y ∈ edgeSubmodule k H ↔ φ.toLinearEquiv.symm y ∈ edgeSubmodule k G
            simpa using this) f.symm
          hbr_fsymm (fun x ↦ by
            change (φ.toLinearEquiv x).vert = f x.vert
            exact hbr_f x) E.val E.property⟩
      left_inv := fun D ↦ Subtype.ext (LinearMap.ext fun _ ↦ by simp)
      right_inv := fun E ↦ Subtype.ext (LinearMap.ext fun _ ↦ by simp)
      map_mul' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ by simp)
      map_add' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ by simp)
      map_smul' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ by simp) }

/-- Step C: an isomorphism of derivation algebras descends to the block quotients, inducing a
bijection `β` of twin classes that preserves the block sizes. -/
private lemma stepCBlockEquiv (k : Type u) [Field k] {V W : Type u} [Fintype V] [Fintype W]
    [LinearOrder V] [LinearOrder W] {G : SimpleHypergraph V} {H : SimpleHypergraph W}
    [DecidableEq (HyperTwinClass G)] [DecidableEq (HyperTwinClass H)]
    [∀ C : HyperTwinClass G, Fintype (HyperTwinBlk G C)]
    [∀ D : HyperTwinClass H, Fintype (HyperTwinBlk H D)]
    (Ψ : hyperDerivAlg k G ≃ₐ[k] hyperDerivAlg k H) :
    ∃ (Θ : HyperBlockAlg k G ≃ₐ[k] HyperBlockAlg k H) (β : HyperTwinClass G ≃ HyperTwinClass H),
      (∀ D : hyperDerivAlg k G, Θ (hyperBlockProj k G D) = hyperBlockProj k H (Ψ D)) ∧
      (∀ C : HyperTwinClass G, Θ (Pi.single C 1) = Pi.single (β C) 1) ∧
      (∀ C : HyperTwinClass G,
        Fintype.card (HyperTwinBlk G C) = Fintype.card (HyperTwinBlk H (β C))) := by
  let _ : Fintype (HyperTwinClass G) := Fintype.ofFinite _
  let _ : Fintype (HyperTwinClass H) := Fintype.ofFinite _
  classical
  have : ∀ C : HyperTwinClass G, Nonempty (HyperTwinBlk G C) := Quotient.ind fun v ↦ ⟨⟨v, rfl⟩⟩
  have : ∀ D : HyperTwinClass H, Nonempty (HyperTwinBlk H D) := Quotient.ind fun w ↦ ⟨⟨w, rfl⟩⟩
  have hker : ∀ D : hyperDerivAlg k G,
      hyperBlockProj k G D = 0 ↔ hyperBlockProj k H (Ψ D) = 0 := fun D ↦ by
    rw [hyperBlockProj_ker_iff_nil k G D, hyperBlockProj_ker_iff_nil k H (Ψ D)]
    exact ⟨fun h Y ↦ let ⟨m, h1, h0⟩ := h (Ψ.symm Y); ⟨m, h1, by
        simpa [map_pow, map_mul] using congrArg Ψ h0⟩,
      fun h Y ↦ let ⟨m, h1, h0⟩ := h (Ψ Y); ⟨m, h1, by
        simpa [map_pow, map_mul] using congrArg Ψ.symm h0⟩⟩
  let secG (M : HyperBlockAlg k G) : hyperDerivAlg k G := (hyperBlockProj_surj k G M).choose
  have hsecG : ∀ M, hyperBlockProj k G (secG M) = M :=
    fun M ↦ (hyperBlockProj_surj k G M).choose_spec
  let secH (N : HyperBlockAlg k H) : hyperDerivAlg k H := (hyperBlockProj_surj k H N).choose
  have hsecH : ∀ N, hyperBlockProj k H (secH N) = N :=
    fun N ↦ (hyperBlockProj_surj k H N).choose_spec
  let Θ : HyperBlockAlg k G ≃ₐ[k] HyperBlockAlg k H :=
    { toFun := fun M ↦ hyperBlockProj k H (Ψ (secG M))
      invFun := fun N ↦ hyperBlockProj k G (Ψ.symm (secH N))
      left_inv := fun M ↦ by
        have h0 : hyperBlockProj k G
            (secG M - Ψ.symm (secH (hyperBlockProj k H (Ψ (secG M))))) = 0 :=
          (hker _).mpr (by
            rw [map_sub Ψ, map_sub (hyperBlockProj k H), Ψ.apply_symm_apply, hsecH, sub_self])
        rw [map_sub (hyperBlockProj k G), hsecG, sub_eq_zero] at h0; exact h0.symm
      right_inv := fun N ↦ by
        have h1 : hyperBlockProj k G
            (Ψ.symm (secH N) - secG (hyperBlockProj k G (Ψ.symm (secH N)))) = 0 := by
          rw [map_sub (hyperBlockProj k G), hsecG, sub_self]
        have h2 := (hker _).mp h1
        rw [map_sub Ψ, Ψ.apply_symm_apply] at h2
        rw [map_sub (hyperBlockProj k H), hsecH, sub_eq_zero] at h2; exact h2.symm
      map_mul' := fun M₁ M₂ ↦ sub_eq_zero.mp <| by
        have h0 := (hker (secG (M₁ * M₂) - secG M₁ * secG M₂)).mp
          (by rw [map_sub (hyperBlockProj k G), map_mul (hyperBlockProj k G),
            hsecG, hsecG, hsecG, sub_self])
        rwa [map_sub Ψ, map_mul Ψ, map_sub (hyperBlockProj k H), map_mul (hyperBlockProj k H)] at h0
      map_add' := fun M₁ M₂ ↦ sub_eq_zero.mp <| by
        have h0 := (hker (secG (M₁ + M₂) - (secG M₁ + secG M₂))).mp
          (by rw [map_sub (hyperBlockProj k G), map_add (hyperBlockProj k G),
            hsecG, hsecG, hsecG, sub_self])
        rwa [map_sub Ψ, map_add Ψ, map_sub (hyperBlockProj k H), map_add (hyperBlockProj k H)] at h0
      map_smul' := fun r M ↦ sub_eq_zero.mp <| by
        have h0 := (hker (secG (r • M) - r • secG M)).mp
          (by rw [map_sub (hyperBlockProj k G), map_smul (hyperBlockProj k G),
            hsecG, hsecG, sub_self])
        rwa [map_sub Ψ, map_smul Ψ, map_sub (hyperBlockProj k H),
          map_smul (hyperBlockProj k H)] at h0 }
  have hcomm : ∀ D : hyperDerivAlg k G, Θ (hyperBlockProj k G D) = hyperBlockProj k H (Ψ D) :=
    fun D ↦ sub_eq_zero.mp <| by
      have h0 := (hker (secG (hyperBlockProj k G D) - D)).mp
        (by rw [map_sub (hyperBlockProj k G), hsecG, sub_self])
      rwa [map_sub Ψ, map_sub (hyperBlockProj k H)] at h0
  choose βf hβf using fun C : HyperTwinClass G ↦
    DaniMainkar.Literature.algEquiv_single_idem Θ C
  have hβ_bij : Function.Bijective βf := by
    refine ⟨fun C₁ C₂ heq ↦ ?_, fun D ↦ ?_⟩
    · have h := Θ.injective ((hβf C₁).trans (heq ▸ (hβf C₂).symm))
      by_contra hne; obtain ⟨v₀⟩ := (inferInstance : Nonempty (HyperTwinBlk G C₁))
      have := congrArg (fun M : HyperBlockAlg k G ↦ M C₁ (Pi.single v₀ 1) v₀) h
      simp [hne] at this
    · obtain ⟨C, hC⟩ := DaniMainkar.Literature.algEquiv_single_idem Θ.symm D
      refine ⟨C, ?_⟩
      have h2 : Θ (Pi.single C 1) = Pi.single D 1 := by simpa using (congrArg Θ hC).symm
      have h3 := (hβf C).symm.trans h2
      by_contra hne; obtain ⟨w₀⟩ := (inferInstance : Nonempty (HyperTwinBlk H D))
      have := congrArg (fun M : HyperBlockAlg k H ↦ M D (Pi.single w₀ 1) w₀) h3
      simp [hne] at this
  let β := Equiv.ofBijective βf hβ_bij
  have hcard : ∀ C : HyperTwinClass G,
      Fintype.card (HyperTwinBlk G C) = Fintype.card (HyperTwinBlk H (β C)) := fun C ↦ by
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
            right_inv := fun g ↦ funext fun ⟨a, b⟩ ↦ by simp [Pi.single_apply]
            map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        rw [eE.finrank_eq, Module.finrank_pi k, Fintype.card_prod]
    have hdim : ∀ {A : Type u} [Fintype A] [LinearOrder A] (GA : SimpleHypergraph A)
        [DecidableEq (HyperTwinClass GA)] [∀ C₀, Fintype (HyperTwinBlk GA C₀)]
        (C₀ : HyperTwinClass GA),
        Module.finrank k (LinearMap.range (LinearMap.mulLeft k
          (Pi.single C₀ (1 : Module.End k (HyperTwinBlk GA C₀ → k)) : HyperBlockAlg k GA))) =
        Fintype.card (HyperTwinBlk GA C₀) * Fintype.card (HyperTwinBlk GA C₀) :=
      fun GA _ _ C₀ ↦ by
        let eI : LinearMap.range (LinearMap.mulLeft k
            (Pi.single C₀ (1 : Module.End k (HyperTwinBlk GA C₀ → k)) : HyperBlockAlg k GA)) ≃ₗ[k]
            Module.End k (HyperTwinBlk GA C₀ → k) :=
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
          (Pi.single C (1 : Module.End k (HyperTwinBlk G C → k)) : HyperBlockAlg k G)) ≃ₗ[k]
        LinearMap.range (LinearMap.mulLeft k
          (Pi.single (β C) (1 : Module.End k (HyperTwinBlk H (β C) → k)) : HyperBlockAlg k H)) :=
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

/-- Determinant of a finite matrix respecting a partial order is `1` when diagonal entries are `1`
and strictly incomparable/larger entries vanish. -/
private lemma det_eq_one_of_poset {k : Type u} [Field k] {m : ℕ} {P : Type*} [PartialOrder P]
    (cls : Fin m → P) (M : Matrix (Fin m) (Fin m) k)
    (hsupp : ∀ i j : Fin m, M i j ≠ 0 → cls j ≤ cls i)
    (hdiag : ∀ i j : Fin m, cls j = cls i → M i j = if j = i then 1 else 0) :
    M.det = 1 := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
  · simp [hdiag]
  · intro π _ hne
    by_contra hnz
    have hprod : ∀ i : Fin m, M (π i) i ≠ 0 := fun i h0 ↦
      hnz (by
        have hp : ∏ r : Fin m, M (π r) r = 0 :=
          Finset.prod_eq_zero (f := fun r ↦ M (π r) r) (Finset.mem_univ i) h0
        rw [hp, smul_zero])
    have hle : ∀ i : Fin m, cls i ≤ cls (π i) := fun i ↦ hsupp (π i) i (hprod i)
    have hpow : ∀ n : ℕ, ∀ i : Fin m, cls i ≤ cls ((π ^ n) i) := fun n ↦ by
      induction n with
      | zero => intro i; exact le_rfl
      | succ n ih => intro i; exact le_trans (ih i) (by simpa [pow_succ'] using hle ((π ^ n) i))
    have heq : ∀ i : Fin m, cls i = cls (π i) := fun i ↦ by
      have hpos : 0 < orderOf π := orderOf_pos π
      have hback : cls (π i) ≤ cls i := by
        have := hpow (orderOf π - 1) (π i)
        have hcomp : (π ^ (orderOf π - 1)) (π i) = i := by
          have h1 : π ^ (orderOf π - 1) * π = 1 := by
            rw [← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
          have := congrArg (fun p : Equiv.Perm (Fin m) ↦ p i) h1
          exact this
        rwa [hcomp] at this
      exact le_antisymm (hle i) hback
    have hfix : ∀ i : Fin m, π i = i := fun i ↦ by
      by_contra hne'
      have h0 := hdiag (π i) i (heq i)
      rw [ite_eq_right (Ne.symm hne')] at h0
      exact hprod i h0
    exact hne (Equiv.ext hfix)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Counting a filter of `s` through its increasing enumeration `s.orderEmbOfFin h`. -/
private lemma card_filter_orderEmbOfFin {α : Type*} [LinearOrder α] (s : Finset α) {m : ℕ}
    (h : s.card = m) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = (Finset.univ.filter fun j : Fin m ↦ p (s.orderEmbOfFin h j)).card := by
  symm; refine Finset.card_bij (fun j _ ↦ s.orderEmbOfFin h j)
    (fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.orderEmbOfFin_mem s h j, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h' ↦ (s.orderEmbOfFin h).injective h') (fun w hw ↦ ?_)
  obtain ⟨j, hj⟩ : w ∈ Set.range (s.orderEmbOfFin h) := by
    rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hw).1
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj ▸ (Finset.mem_filter.mp hw).2⟩, hj⟩

/-- Step D: from the data of steps A–C, build a vertex bijection matching twin classes via `β`
and show it is a hypergraph isomorphism. -/
private lemma stepDHypergraphIso (k : Type u) [Field k] {V W : Type u} [Fintype V] [Fintype W]
    [LinearOrder V] [LinearOrder W] {G : SimpleHypergraph V} {H : SimpleHypergraph W}
    [DecidableEq (HyperTwinClass G)] [DecidableEq (HyperTwinClass H)]
    [∀ C : HyperTwinClass G, Fintype (HyperTwinBlk G C)]
    [∀ D : HyperTwinClass H, Fintype (HyperTwinBlk H D)]
    (φ : LInfEquiv k G H) (hcardE : G.edges.card = H.edges.card)
    (f : (V → k) ≃ₗ[k] (W → k))
    (hbr_f : ∀ x : DaniMainkarHypergraph k G, (φ.toLinearEquiv x).vert = f x.vert)
    (Ψ : hyperDerivAlg k G ≃ₐ[k] hyperDerivAlg k H)
    (hΨ_apply : ∀ (D : hyperDerivAlg k G) (x : V → k), f (D.val x) = (Ψ D).val (f x))
    (Θ : HyperBlockAlg k G ≃ₐ[k] HyperBlockAlg k H) (β : HyperTwinClass G ≃ HyperTwinClass H)
    (hcomm : ∀ D : hyperDerivAlg k G, Θ (hyperBlockProj k G D) = hyperBlockProj k H (Ψ D))
    (hβ_spec : ∀ C : HyperTwinClass G, Θ (Pi.single C 1) = Pi.single (β C) 1)
    (hcard_blk : ∀ C : HyperTwinClass G,
      Fintype.card (HyperTwinBlk G C) = Fintype.card (HyperTwinBlk H (β C))) :
    Nonempty (G ≃h H) := by
  classical
  let clsV (v : V) : HyperTwinClass G := Quotient.mk (hyperTwinSetoid G) v
  let clsW (w : W) : HyperTwinClass H := Quotient.mk (hyperTwinSetoid H) w
  let eFib (C : HyperTwinClass G) : HyperTwinBlk G C ≃ HyperTwinBlk H (β C) :=
    Fintype.equivOfCardEq (hcard_blk C)
  let σ : V ≃ W :=
    { toFun := fun v ↦ (eFib (clsV v) ⟨v, rfl⟩).val
      invFun := fun w ↦ ((eFib (β.symm (clsW w))).symm ⟨w, by simp [clsW]⟩).val
      left_inv := fun v ↦ by
        have h2 : β.symm (clsW (eFib (clsV v) ⟨v, rfl⟩).val) = clsV v := by
          rw [show clsW _ = β (clsV v) from (eFib (clsV v) ⟨v, rfl⟩).property,
            Equiv.symm_apply_apply]
        have hcast : ∀ {C₁ C₂ : HyperTwinClass G} (h : C₁ = C₂) (y : HyperTwinBlk H (β C₁)),
            ((eFib C₂).symm ⟨y.val, h ▸ y.property⟩).val = ((eFib C₁).symm y).val :=
          fun h _ ↦ by subst h; rfl
        simpa using hcast h2.symm (eFib (clsV v) ⟨v, rfl⟩)
      right_inv := fun w ↦ by
        have h1 : clsV ((eFib (β.symm (clsW w))).symm ⟨w, by simp [clsW]⟩).val = β.symm (clsW w) :=
          ((eFib (β.symm (clsW w))).symm ⟨w, by simp [clsW]⟩).property
        have hcast : ∀ {C₁ C₂ : HyperTwinClass G} (h : C₁ = C₂) (y : HyperTwinBlk H (β C₁)),
            (eFib C₂ ⟨((eFib C₁).symm y).val, h ▸ ((eFib C₁).symm y).property⟩).val = y.val :=
          fun h _ ↦ by subst h; simp
        exact hcast h1.symm ⟨w, by simp [clsW]⟩ }
  have hσ_cls : ∀ v : V, clsW (σ v) = β (clsV v) := fun v ↦ (eFib (clsV v) ⟨v, rfl⟩).property
  have hlift : ∀ v : V, ∃ x : V → k,
      (∀ u : V, x u ≠ 0 → clsV u ≤ clsV v) ∧
      (∀ u : V, clsV u = clsV v → x u = if u = v then 1 else 0) ∧
      (∀ w : W, f x w ≠ 0 → clsW w = β (clsV v)) := fun v ↦ by
    let C := clsV v; let D := β C
    let pD : hyperDerivAlg k H := ⟨mkHyperTwinProj k H D, mkHyperTwinProj_mem k H D⟩
    let qD : hyperDerivAlg k G := Ψ.symm pD
    have hq_blk : hyperBlockProj k G qD = Pi.single C 1 := Θ.injective <| by
      rw [hcomm qD, show Ψ qD = pD from Ψ.apply_symm_apply pD, hβ_spec C]
      refine funext fun D' ↦ LinearMap.ext fun u ↦ funext fun w ↦ ?_
      change hyperBlockProj k H pD D' u w = ((Pi.single D 1 : HyperBlockAlg k H) D') u w
      by_cases hD' : D' = D
      · subst hD'; simp [hyperBlockProj, pD, mkHyperTwinProj, w.property]
      · have hne : Quotient.mk (hyperTwinSetoid H) w.val ≠ D :=
          fun h ↦ hD' (w.property.symm.trans h)
        simp [hyperBlockProj, pD, mkHyperTwinProj, hne, hD']
    have hidem : ∀ y : V → k, qD.val (qD.val y) = qD.val y := fun y ↦ by
      have hp_id : pD * pD = pD := Subtype.ext (LinearMap.ext fun w ↦ funext fun a ↦ by
        dsimp only [Subalgebra.coe_mul, Module.End.mul_eq_comp, LinearMap.comp_apply,
          pD, mkHyperTwinProj, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs <;> rfl)
      exact LinearMap.congr_fun (congrArg Subtype.val (show qD * qD = qD by
        dsimp only [qD]; rw [← map_mul, hp_id])) y
    have hsupp_q : ∀ y : V → k, ∀ u : V, qD.val y u ≠ 0 → clsV u ≤ C := fun y u hu ↦ by
      let _ : Fintype (HyperTwinClass G) := Fintype.ofFinite _
      by_contra hnot
      let bad : Finset (HyperTwinClass G) := Finset.univ.filter fun C' ↦
        ¬(C' ≤ C) ∧ ∃ u' : V, clsV u' = C' ∧ qD.val y u' ≠ 0
      obtain ⟨M, hMmem, hMmax⟩ := Finset.exists_maximal
        (s := bad) ⟨clsV u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot, u, rfl, hu⟩⟩
      obtain ⟨hMnot, u₁, hu₁C, hu₁nz⟩ := (Finset.mem_filter.mp hMmem).2
      have hqM : hyperBlockProj k G qD M = 0 := by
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
        · have hle : M ≤ clsV b := hu₁C ▸ isHyperDeriv_mp qD.property u₁ b hqb
          have hbbad : clsV b ∈ bad := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fun hbc ↦ hMnot (le_trans hle hbc), b, rfl, hb⟩
          have hEq : clsV b = M := le_antisymm (hMmax hbbad hle) hle
          have h0 := congrArg (fun E ↦ E (Pi.single ⟨b, hEq⟩ 1) ⟨u₁, hu₁C⟩) hqM
          have h0' : qD.val (Pi.single b 1) u₁ = 0 := by
            simp only [hyperBlockProj, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
              OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
              LinearMap.zero_apply] at h0
            convert h0 using 2
            funext z; by_cases hzb : z = b
            · subst hzb; rw [Pi.single_eq_same, dite_eq_left hEq, Pi.single_eq_same]
            · split_ifs <;> simp [hzb]
          exact absurd h0' hqb
    refine ⟨qD.val (Pi.single v 1), hsupp_q (Pi.single v 1), fun u huC ↦ ?_, fun w hfw ↦ ?_⟩
    · have h1 := congrArg (fun E ↦ E C (Pi.single ⟨v, rfl⟩ 1) ⟨u, huC⟩) hq_blk
      have h1' : qD.val (Pi.single v 1) u = if u = v then 1 else 0 := by
        simp only [hyperBlockProj, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same,
          one_apply_eq_self, Pi.single_apply, Subtype.ext_iff] at h1
        convert h1 using 2
        funext z; by_cases hzv : z = v
        · subst hzv; rw [Pi.single_eq_same, dite_eq_left rfl, ite_eq_left rfl]
        · split_ifs <;> simp [hzv]
      exact h1'
    · have heq : f (qD.val (Pi.single v 1)) w = pD.val (f (Pi.single v 1)) w := by
        rw [hΨ_apply qD (Pi.single v 1), Ψ.apply_symm_apply]
      rw [heq] at hfw; dsimp [pD, mkHyperTwinProj] at hfw
      split_ifs at hfw with hw
      · exact hw
      · exact absurd rfl hfw
  choose lv hlv_le hlv_eq hlv_f using hlift
  have hσ_mem : ∀ e : Finset V, e ∈ G.edges → e.map σ.toEmbedding ∈ H.edges := fun e he ↦ by
    let m : ℕ := e.card
    let vs : Fin m → V := e.orderEmbOfFin rfl
    let xs : Fin m → DaniMainkarHypergraph k G := fun i ↦ ⟨lv (vs i), 0⟩
    have hdet1 : (bracket k G m xs).edge ⟨e, he⟩ = 1 := by
      rw [bracket_edge_of_card_eq m xs ⟨e, he⟩ rfl]
      exact det_eq_one_of_poset (fun i ↦ clsV (vs i)) _
        (fun i j hnz ↦ hlv_le (vs i) (vs j) hnz)
        (fun i j heq ↦ by
          change lv (vs i) (vs j) = if j = i then 1 else 0
          simp only [hlv_eq (vs i) (vs j) heq]
          exact if_congr (e.orderEmbOfFin rfl).injective.eq_iff rfl rfl)
    have hbr_ne : bracket k G m xs ≠ 0 := fun h0 ↦ by
      have := congrArg (fun z : DaniMainkarHypergraph k G ↦ z.edge ⟨e, he⟩) h0
      rw [hdet1] at this; exact one_ne_zero this
    have hbr_H : bracket k H m (φ.toLinearEquiv ∘ xs) ≠ 0 := fun h0 ↦
      hbr_ne (φ.toLinearEquiv.injective (by rw [φ.map_bracket, h0, map_zero]))
    obtain ⟨e', he'⟩ : ∃ e' : H.Edge, (bracket k H m (φ.toLinearEquiv ∘ xs)).edge e' ≠ 0 := by
      by_contra h; push Not at h; exact hbr_H (DaniMainkarHypergraph.ext rfl (funext h))
    have hcard_e' : e'.val.card = m := by
      by_contra hne; exact he' (bracket_edge_of_card_ne m _ e' hne)
    rw [bracket_edge_of_card_eq m _ e' hcard_e'] at he'
    change (Matrix.of fun i q : Fin m ↦
      (φ.toLinearEquiv (xs i)).vert (e'.val.orderEmbOfFin hcard_e' q)).det ≠ 0 at he'
    rw [Matrix.det_apply] at he'
    obtain ⟨π, _, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero he'
    have hfac : ∀ j : Fin m,
        f (lv (vs (π j))) (e'.val.orderEmbOfFin hcard_e' j) ≠ 0 := fun j h0 ↦
      hπ (by
        have h0' : (Matrix.of fun i q : Fin m ↦
            (φ.toLinearEquiv (xs i)).vert (e'.val.orderEmbOfFin hcard_e' q)) (π j) j = 0 := by
          simp only [Matrix.of_apply, hbr_f]; exact h0
        have hprod : ∏ i : Fin m, (Matrix.of fun i q : Fin m ↦
            (φ.toLinearEquiv (xs i)).vert (e'.val.orderEmbOfFin hcard_e' q)) (π i) i = 0 :=
          Finset.prod_eq_zero (f := fun i ↦ (Matrix.of fun i q : Fin m ↦
            (φ.toLinearEquiv (xs i)).vert (e'.val.orderEmbOfFin hcard_e' q)) (π i) i)
            (Finset.mem_univ j) h0'
        rw [hprod, smul_zero])
    have hcls_eq : ∀ j : Fin m,
        clsW (e'.val.orderEmbOfFin hcard_e' j) = clsW (σ (vs (π j))) := fun j ↦
      (hlv_f (vs (π j)) _ (hfac j)).trans (hσ_cls (vs (π j))).symm
    refine mem_edges_of_twin_card_eq H e'.property fun D ↦ ?_
    have hL := card_filter_orderEmbOfFin e'.val hcard_e' (fun w ↦ clsW w = D)
    have hR : ((e.map σ.toEmbedding).filter fun w ↦ clsW w = D).card =
        (Finset.univ.filter fun i : Fin m ↦ clsW (σ (vs i)) = D).card := by
      rw [Finset.filter_map, Finset.card_map]; exact card_filter_orderEmbOfFin e rfl _
    have hLR : (e'.val.filter fun w ↦ clsW w = D).card =
        ((e.map σ.toEmbedding).filter fun w ↦ clsW w = D).card := by
      rw [hL, hR]
      exact Finset.card_bij (fun j _ ↦ π j)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hcls_eq j).symm.trans (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h ↦ π.injective h)
        (fun i hi ↦ ⟨π.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [hcls_eq, π.apply_symm_apply]; exact (Finset.mem_filter.mp hi).2⟩,
          π.apply_symm_apply i⟩)
    convert hLR
  let edgeMap : G.Edge → H.Edge := fun e ↦ ⟨e.val.map σ.toEmbedding, hσ_mem e.val e.property⟩
  have hinj : Function.Injective edgeMap := fun e₁ e₂ h ↦ Subtype.ext <| by
    ext v; have := Finset.ext_iff.mp (congrArg Subtype.val h) (σ v)
    simpa [edgeMap] using this
  have hsurj : Function.Surjective edgeMap :=
    ((Fintype.bijective_iff_injective_and_card edgeMap).mpr
      ⟨hinj, by rw [Fintype.card_coe, Fintype.card_coe, hcardE]⟩).2
  refine ⟨{ toEquiv := σ, mapMemEdgesIff' := fun e ↦ ⟨fun he' ↦ ?_, hσ_mem e⟩ }⟩
  obtain ⟨e₀, he₀⟩ := hsurj ⟨e.map σ.toEmbedding, he'⟩
  have hEq : e₀.val = e := by
    ext v; have := Finset.ext_iff.mp (congrArg Subtype.val he₀) (σ v)
    simpa [edgeMap] using this
  exact hEq ▸ e₀.property

/-- Hypergraph-isomorphism rigidity (Aldi–Bevins 2024, Thm. 7): over every field `k`,
two finite simple hypergraphs are isomorphic iff their 2-step nilpotent `L_∞`-algebras are
isomorphic. -/
theorem hypergraph_iso_iff_lInfEquiv (k : Type u) [Field k] {V W : Type u}
    [Finite V] [Finite W] [LinearOrder V] [LinearOrder W]
    (G : SimpleHypergraph V) (H : SimpleHypergraph W) :
    Nonempty (G ≃h H) ↔ Nonempty (LInfEquiv k G H) := by
  refine ⟨fun ⟨φ⟩ ↦ ⟨LInfEquiv.ofHypergraphIso k φ⟩, fun ⟨φ⟩ ↦ ?_⟩
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  classical
  let _ : Fintype (HyperTwinClass G) := Fintype.ofFinite _
  let _ : Fintype (HyperTwinClass H) := Fintype.ofFinite _
  let _ : ∀ C : HyperTwinClass G, Fintype (HyperTwinBlk G C) := fun _ ↦ Fintype.ofFinite _
  let _ : ∀ D : HyperTwinClass H, Fintype (HyperTwinBlk H D) := fun _ ↦ Fintype.ofFinite _
  obtain ⟨hcardE, hmap, f, hbr_f, hbr_fsymm⟩ := stepAVertEquiv k φ
  let Ψ := stepBDerivAlgEquiv k φ hmap f hbr_f hbr_fsymm
  obtain ⟨Θ, β, hcomm, hβ_spec, hcard_blk⟩ := stepCBlockEquiv k Ψ
  exact stepDHypergraphIso k φ hcardE f hbr_f Ψ (fun D x ↦ by simp [Ψ, stepBDerivAlgEquiv])
    Θ β hcomm hβ_spec hcard_blk

end HypergraphRigidity

end Hypergraph
