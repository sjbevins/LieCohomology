/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.ExactSeqs
public import LieCohomology.DaniMainkar.Examples
public import LieCohomology.DaniMainkar.Literature.AGGHK
public import LieCohomology.DaniMainkar.Literature.DegreeThree
public import LieCohomology.DaniMainkar.Literature.SymplecticHall
public import LieCohomology.DaniMainkar.PathGraphs.TotalPoly
public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.GysinCup

/-!
# Classical graph families: cycles `C_n` and complete graphs `K_n`

Formalizes structural, exact low-degree, symplectic, independence-polynomial, and peeling-bound
results for cycle graphs `C_n` and complete graphs `K_n` (the free 2-step nilpotent Lie algebras
on `n` generators).

## Main results — Cycles `C_n`

* `DaniMainkar.cycleGraphDeleteLastVertexIsoPathGraph`: deleting vertex `n` from `C_{n+1}` yields
  `P_n` (for `n ≥ 2`).
* `DaniMainkar.cycleGraph_deleteWrapEdge_eq_pathGraph`: deleting `{0, n + 2}` from `C_{n+3}` equals
  `P_{n+3}`.
* `DaniMainkar.bettiNumber_cycleGraph_ge_pathGraph`: `b_p(P_{n+2}) ≤ b_p(C_{n+3})`.
* `DaniMainkar.bettiNumber_cycleGraph_le_gysin_pathGraph`: Gysin edge-peeling upper bound
  `b_{p+1}(C_{n+3}) ≤ b_{p+1}(P_{n+3}) + b_p(P_{n+3})`.
* `DaniMainkar.totalBetti_cycleGraph_bounds`:
  `2^{n+1} F_{n+4} ≤ b(C_{n+3}, 1) ≤ 2^{n+3} F_{n+5}`.
* `DaniMainkar.bettiNumber_cycleGraph_zero`, `DaniMainkar.bettiNumber_cycleGraph_one`,
  `DaniMainkar.bettiNumber_cycleGraph_two` (`2 b_2(C_n) = n (n + 3)` for `n ≥ 4`).
* `DaniMainkar.hasSymplecticForm_cycleGraph`: `L(C_n)` is symplectic for all `n ≥ 3`.
* `DaniMainkar.poincarePoly_cycleGraph_ess_decomp`: ABGGLP decomposition of `b(C_n, x)`.

## Main results — Complete graphs `K_n`

* `DaniMainkar.completeGraph_card_edges`, `DaniMainkar.completeGraph_finrank`.
* `DaniMainkar.bettiNumber_completeGraph_zero`, `DaniMainkar.bettiNumber_completeGraph_one`,
  `DaniMainkar.bettiNumber_completeGraph_two` (`3 b_2(K_n) = n (n - 1) (n + 1)`),
  `DaniMainkar.bettiNumber_completeGraph_three` (wrapper of `bettiNumber_three_top`).
* `DaniMainkar.hasSymplecticForm_completeGraph_iff`: `L(K_n)` is symplectic iff `n = 0 ∨ n = 3`.
* `DaniMainkar.lieIndepPoly_completeGraph`: `lieIndepPoly k (completeGraphAlg k n) = 1 + n X`.
-/

@[expose] public section

universe u

namespace DaniMainkar

open LieModule.Cohomology LieCohomology.Compute Literature

section CycleGraphs

/-- Deleting the last vertex from `C_{n+3}` yields an induced subgraph isomorphic to `P_{n+2}`. -/
def cycleGraphDeleteLastVertexIsoPathGraph (n : ℕ) :
    ((SimpleGraph.cycleGraph (n + 3)).induce
      ((({Fin.last (n + 2)} : Finset (Fin (n + 3)))ᶜ : Finset (Fin (n + 3))) :
        Set (Fin (n + 3)))) ≃g
      SimpleGraph.pathGraph (n + 2) where
  toFun v := ⟨v.val.val, by
    have hne : v.val ≠ Fin.last (n + 2) := by
      have := v.property; simpa using this
    have hlt := v.val.isLt
    have hne_v : v.val.val ≠ n + 2 := fun h ↦ hne (Fin.ext h)
    omega⟩
  invFun i := ⟨i.castSucc, by
    simp only [Finset.mem_coe, Finset.mem_compl, Finset.mem_singleton]
    exact Fin.castSucc_ne_last i⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl
  map_rel_iff' := fun {u v} ↦ by
    change (SimpleGraph.pathGraph (n + 2)).Adj _ _ ↔
      (SimpleGraph.cycleGraph (n + 3)).Adj u.val v.val
    rw [SimpleGraph.pathGraph_adj, SimpleGraph.cycleGraph_adj']
    have hu : u.val.val < n + 2 := by
      have hne : u.val ≠ Fin.last (n + 2) := by simpa using u.property
      have hne_v : u.val.val ≠ n + 2 := fun h ↦ hne (Fin.ext h)
      have := u.val.isLt; omega
    have hv : v.val.val < n + 2 := by
      have hne : v.val ≠ Fin.last (n + 2) := by simpa using v.property
      have hne_v : v.val.val ≠ n + 2 := fun h ↦ hne (Fin.ext h)
      have := v.val.isLt; omega
    have hsub : ∀ a b : Fin (n + 3), a.val < n + 2 → b.val < n + 2 →
        ((a - b).val = 1 ↔ b.val + 1 = a.val) := fun a b ha hb ↦ by
      by_cases hle : b ≤ a
      · rw [Fin.coe_sub_iff_le.mpr hle]; omega
      · have hlt : a < b := lt_of_not_ge hle
        rw [Fin.coe_sub_iff_lt.mpr hlt]; omega
    rw [hsub u.val v.val hu hv, hsub v.val u.val hv hu, or_comm]
    rfl

/-- Deleting the wrap-around edge `s(0, Fin.last (n + 2))` from `C_{n+3}` yields `P_{n+3}`. -/
theorem cycleGraph_deleteWrapEdge_eq_pathGraph (n : ℕ) :
    (SimpleGraph.cycleGraph (n + 3)).deleteEdges {s(0, Fin.last (n + 2))} =
      SimpleGraph.pathGraph (n + 3) := by
  ext u v
  rw [SimpleGraph.deleteEdges_adj, SimpleGraph.cycleGraph_adj', SimpleGraph.pathGraph_adj,
    Set.mem_singleton_iff]
  have hsub : ∀ a b : Fin (n + 3),
      (a - b).val = 1 ↔ b.val + 1 = a.val ∨ (a.val = 0 ∧ b.val = n + 2) := fun a b ↦ by
    by_cases hle : b ≤ a
    · rw [Fin.coe_sub_iff_le.mpr hle]
      have ha := a.isLt; have hb := b.isLt; omega
    · have hlt : a < b := lt_of_not_ge hle
      rw [Fin.coe_sub_iff_lt.mpr hlt]
      have ha := a.isLt; have hb := b.isLt; omega
  rw [hsub u v, hsub v u]
  have hsym : s(u, v) = s(0, Fin.last (n + 2)) ↔
      (u.val = 0 ∧ v.val = n + 2) ∨ (u.val = n + 2 ∧ v.val = 0) := by
    rw [Sym2.eq_iff]
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last]
  rw [hsym]
  have hu := u.isLt; have hv := v.isLt; omega

/-- Lie algebra equivalences preserve Chevalley–Eilenberg Betti numbers with trivial `k`
coefficients. -/
private lemma ceCohomology_finrank_eq_of_lieEquiv {k : Type} [Field k]
    {L₁ L₂ : Type} [LieRing L₁] [LieAlgebra k L₁] [LieRing L₂] [LieAlgebra k L₂]
    [LieRingModule L₁ k] [LieModule k L₁ k] [LieModule.IsTrivial L₁ k]
    [LieRingModule L₂ k] [LieModule k L₂ k] [LieModule.IsTrivial L₂ k]
    (φ : L₁ ≃ₗ⁅k⁆ L₂) (p : ℕ) :
    Module.finrank k (ceCohomology k L₁ k p) = Module.finrank k (ceCohomology k L₂ k p) := by
  let pull (q : ℕ) : cochain k L₂ k q ≃ₗ[k] cochain k L₁ k q :=
    { toFun := fun α ↦ α.compLinearMap φ.toLinearMap
      invFun := fun β ↦ β.compLinearMap φ.symm.toLinearMap
      left_inv := fun α ↦ by
        ext v; change α (φ ∘ φ.symm ∘ v) = α v
        congr 1; funext i; exact φ.apply_symm_apply (v i)
      right_inv := fun β ↦ by
        ext v; change β (φ.symm ∘ φ ∘ v) = β v
        congr 1; funext i; exact φ.symm_apply_apply (v i)
      map_add' := fun _ _ ↦ by ext v; rfl
      map_smul' := fun _ _ ↦ by ext v; rfl }
  have hcomm : ∀ q (α : cochain k L₂ k q),
      ceDifferential k L₁ k q (pull q α) = pull (q + 1) (ceDifferential k L₂ k q α) := by
    intro q α; ext v; cases q with
    | zero =>
      rw [ceDifferential_zero_apply, trivial_lie_zero]
      change (0 : k) = ceDifferential k L₂ k 0 α (φ.toLinearMap ∘ v)
      rw [ceDifferential_zero_apply, trivial_lie_zero]
    | succ m =>
      change ceDifferential k L₁ k (m + 1) (α.compLinearMap φ.toLinearMap) v =
        ceDifferential k L₂ k (m + 1) α (φ.toLinearMap ∘ v)
      rw [ceDifferential_succ_apply_of_isTrivial, ceDifferential_succ_apply_of_isTrivial]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change (-1 : ℤ) ^ _ • α (φ.toLinearMap ∘ Matrix.vecCons ⁅v r.val.1, v r.val.2⁆
          (removeTwo r.val.1 r.val.2 r.property v)) = _
      congr 2; funext t; cases t using Fin.cases with
      | zero => exact φ.map_lie (v r.val.1) (v r.val.2)
      | succ _ => rfl
  let eC : ceCocycles k L₂ k p ≃ₗ[k] ceCocycles k L₁ k p :=
    { toFun := fun ⟨α, hα⟩ ↦ ⟨pull p α, by
        change ceDifferential k L₁ k p (pull p α) = 0
        rw [hcomm, hα, map_zero]⟩
      invFun := fun ⟨β, hβ⟩ ↦ ⟨(pull p).symm β, by
        apply (pull (p + 1)).injective
        rw [← hcomm, (pull p).apply_symm_apply, hβ, map_zero]⟩
      left_inv := fun ⟨α, _⟩ ↦ Subtype.ext ((pull p).symm_apply_apply α)
      right_inv := fun ⟨β, _⟩ ↦ Subtype.ext ((pull p).apply_symm_apply β)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun r _ ↦ Subtype.ext (map_smul _ r _) }
  rw [(ceCohomologyEquivQuotient k L₁ k p).finrank_eq,
    (ceCohomologyEquivQuotient k L₂ k p).finrank_eq]
  refine (Submodule.Quotient.equiv _ _ eC ?_).symm.finrank_eq
  ext ⟨β, hβ⟩; constructor
  · rintro ⟨⟨α, hα⟩, hmem, heq⟩
    have hαβ : pull p α = β := congrArg Subtype.val heq
    have hsub : β ∈ ceCoboundaries k L₁ k p := by
      rw [← hαβ]
      cases p with
      | zero => change α = 0 at hmem; rw [hmem, map_zero]; rfl
      | succ q => obtain ⟨γ, rfl⟩ := hmem; exact ⟨pull q γ, hcomm q γ⟩
    exact hsub
  · intro hmem
    refine ⟨eC.symm ⟨β, hβ⟩, ?_, eC.apply_symm_apply _⟩
    cases p with
    | zero =>
      change (pull 0).symm β = 0
      change β = 0 at hmem; rw [hmem, map_zero]
    | succ q =>
      obtain ⟨γ, hγ⟩ := hmem
      refine ⟨(pull q).symm γ, (pull (q + 1)).injective ?_⟩
      rw [← hcomm, (pull q).apply_symm_apply]
      change ceDifferential k L₁ k q γ = pull (q + 1) ((pull (q + 1)).symm β)
      rw [(pull (q + 1)).apply_symm_apply]; exact hγ

open CategoryTheory in
/-- Dimension inequality from the Gysin exact sequence for a central line splitting. -/
private lemma gysin_finrank_le {k : Type} [Field k] {L : Type} [LieRing L] [LieAlgebra k L]
    [Module.Finite k L] [LieRingModule L k] [LieModule k L k] [LieModule.IsTrivial L k]
    {I : LieIdeal k L}
    [LieRingModule (L ⧸ I) k] [LieModule k (L ⧸ I) k] [LieModule.IsTrivial (L ⧸ I) k]
    (s : CentralLineSplitting I) (p : ℕ) :
    Module.finrank k (ceCohomology k L k (p + 1)) ≤
      Module.finrank k (ceCohomology k (L ⧸ I) k (p + 1)) +
        Module.finrank k (ceCohomology k (L ⧸ I) k p) := by
  let hS := gysinShortExact k s
  let S := gysinShortComplex k s
  have : ∀ q, Module.Finite k (cochain k L k q) := fun q ↦ finite_cochain _
  have : Module.Finite k (L ⧸ I) := Module.Finite.quotient _ _
  have : ∀ q, Module.Finite k (cochain k (L ⧸ I) k q) := fun q ↦ finite_cochain _
  have : ∀ q, Module.Finite k (ceCohomology k L k q) := fun q ↦
    Module.Finite.equiv (ceCohomologyEquivQuotient k L k q).symm
  have : ∀ q, Module.Finite k (ceCohomology k (L ⧸ I) k q) := fun q ↦
    Module.Finite.equiv (ceCohomologyEquivQuotient k (L ⧸ I) k q).symm
  have : Module.Finite k (S.X₁.homology (p + 1)) :=
    show Module.Finite k (ceCohomology k (L ⧸ I) k (p + 1)) from inferInstance
  have : Module.Finite k (S.X₂.homology (p + 1)) :=
    show Module.Finite k (ceCohomology k L k (p + 1)) from inferInstance
  have hsh := (gysinShiftedHomologyIso k I p).toLinearEquiv
  have : Module.Finite k (S.X₃.homology (p + 1)) := Module.Finite.equiv hsh.symm
  let fMap := (HomologicalComplex.homologyMap S.f (p + 1)).hom
  let gMap := (HomologicalComplex.homologyMap S.g (p + 1)).hom
  have hex : LinearMap.range fMap = LinearMap.ker gMap :=
    (hS.homology_exact₂ (p + 1)).moduleCat_range_eq_ker
  have hrn_g := LinearMap.finrank_range_add_finrank_ker gMap
  have hle_f : Module.finrank k (LinearMap.range fMap) ≤
      Module.finrank k (S.X₁.homology (p + 1)) := by
    have := LinearMap.finrank_range_add_finrank_ker fMap; omega
  have hle_g : Module.finrank k (LinearMap.range gMap) ≤
      Module.finrank k (S.X₃.homology (p + 1)) := Submodule.finrank_le _
  have h2 : Module.finrank k (S.X₃.homology (p + 1)) =
      Module.finrank k (ceCohomology k (L ⧸ I) k p) := hsh.finrank_eq
  rw [← hex] at hrn_g
  change Module.finrank k (S.X₂.homology (p + 1)) ≤
    Module.finrank k (S.X₁.homology (p + 1)) + Module.finrank k (ceCohomology k (L ⧸ I) k p)
  omega

/-- Trivial `LieModule` structure changes leave `ceCohomology` finrank unchanged. -/
private lemma ceCohomology_finrank_eq_bettiNumber {k : Type} [Field k]
    {V : Type} [Finite V] [LinearOrder V] (G : SimpleGraph V)
    [LieRingModule (DaniMainkar k G) k] [LieModule k (DaniMainkar k G) k]
    [LieModule.IsTrivial (DaniMainkar k G) k] (p : ℕ) :
    Module.finrank k (ceCohomology k (DaniMainkar k G) k p) = bettiNumber k G p := by
  classical
  let _ := Fintype.ofFinite V
  let L := DaniMainkar k G
  have hdiff : ∀ q (α : L [⋀^Fin q]→ₗ[k] k),
      ceDifferential k L k q α =
        (ceDifferential k L (TrivialLieModule k L k) q
          (α : cochain k L (TrivialLieModule k L k) q) : L [⋀^Fin (q + 1)]→ₗ[k] k) := by
    intro q α; let αT : cochain k L (TrivialLieModule k L k) q := α
    cases q with
    | zero =>
      ext v; rw [ceDifferential_zero_apply, trivial_lie_zero]
      change (0 : TrivialLieModule k L k) = (ceDifferential k L (TrivialLieModule k L k) 0 αT) v
      rw [ceDifferential_zero_apply, trivial_lie_zero]
    | succ m =>
      ext v; rw [ceDifferential_succ_apply_of_isTrivial]
      change _ = (ceDifferential k L (TrivialLieModule k L k) (m + 1) αT) v
      rw [ceDifferential_succ_apply_of_isTrivial]; rfl
  let hCyc := fun α : L [⋀^Fin p]→ₗ[k] k ↦ Iff.of_eq (congrArg (· = 0) (hdiff p α))
  let hCob : ∀ α : L [⋀^Fin p]→ₗ[k] k,
      α ∈ ceCoboundaries k L k p ↔ α ∈ ceCoboundaries k L (TrivialLieModule k L k) p := fun α ↦ by
    cases p with
    | zero => exact Iff.rfl
    | succ q =>
      simp only [ceCoboundaries, LinearMap.mem_range]
      exact exists_congr fun β ↦ Iff.of_eq (congrArg (· = α) (hdiff q β))
  let eC : ceCocycles k L k p ≃ₗ[k] ceCocycles k L (TrivialLieModule k L k) p :=
    { toFun := fun ⟨α, hα⟩ ↦ ⟨α, (hCyc α).mp hα⟩
      invFun := fun ⟨α, hα⟩ ↦ ⟨α, (hCyc α).mpr hα⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [(ceCohomologyEquivQuotient k L k p).finrank_eq]
  unfold bettiNumber
  rw [(ceCohomologyEquivQuotient k L (TrivialLieModule k L k) p).finrank_eq]
  exact (Submodule.Quotient.equiv _ _ eC (by
    ext ⟨α, hα⟩
    exact ⟨fun ⟨⟨β, _⟩, hmem, heq⟩ ↦ (hCob α).mp (by
        have hba : β = α := congrArg Subtype.val heq
        change β ∈ ceCoboundaries k L k p at hmem
        rw [hba] at hmem; exact hmem),
      fun h ↦ ⟨⟨α, (hCyc α).mpr hα⟩, (hCob α).mpr h, rfl⟩⟩)).finrank_eq

/-- Canonical trivial `LieRingModule` structure on a field `k` over any Lie algebra `L`. -/
@[instance_reducible]
private def trivLieRingMod (k L : Type) [Field k] [LieRing L] : LieRingModule L k where
  bracket _ _ := 0
  add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm
  leibniz_lie _ _ _ := (add_zero 0).symm

/-- Canonical trivial `LieModule` structure on `k` over any Lie algebra `L`. -/
private lemma trivLieMod (k L : Type) [Field k] [LieRing L] [LieAlgebra k L] :
    @LieModule k L k _ _ _ _ _ (trivLieRingMod k L) :=
  let _ := trivLieRingMod k L
  { smul_lie := fun _ _ _ ↦ (smul_zero _).symm
    lie_smul := fun _ _ _ ↦ (smul_zero _).symm }

/-- Monotonicity lower bound: `b_p(P_{n+2}) ≤ b_p(C_{n+3})` over any field `k`. -/
theorem bettiNumber_cycleGraph_ge_pathGraph (k : Type) [Field k] (n p : ℕ) :
    bettiNumber k (SimpleGraph.pathGraph (n + 2)) p ≤
      bettiNumber k (SimpleGraph.cycleGraph (n + 3)) p := by
  have hmono := bettiNumber_mono_of_induce k (SimpleGraph.cycleGraph (n + 3))
    (({Fin.last (n + 2)} : Finset (Fin (n + 3)))ᶜ) p
  have heq : bettiNumber k (SimpleGraph.pathGraph (n + 2)) p =
      bettiNumber k ((SimpleGraph.cycleGraph (n + 3)).induce
        ((({Fin.last (n + 2)} : Finset (Fin (n + 3)))ᶜ : Finset (Fin (n + 3))) :
          Set (Fin (n + 3)))) p :=
    bettiNumber_congr k _ _ (cycleGraphDeleteLastVertexIsoPathGraph n).symm p
  exact heq.trans_le hmono

/-- Gysin edge-peeling upper bound: `b_{p+1}(C_{n+3}) ≤ b_{p+1}(P_{n+3}) + b_p(P_{n+3})`. -/
theorem bettiNumber_cycleGraph_le_gysin_pathGraph (k : Type) [Field k] (n p : ℕ) :
    bettiNumber k (SimpleGraph.cycleGraph (n + 3)) (p + 1) ≤
      bettiNumber k (SimpleGraph.pathGraph (n + 3)) (p + 1) +
        bettiNumber k (SimpleGraph.pathGraph (n + 3)) p := by
  let G := SimpleGraph.cycleGraph (n + 3)
  let Q := DaniMainkar k (SimpleGraph.pathGraph (n + 3))
  let e : OrderedEdge G := ⟨(0, Fin.last (n + 2)),
    by simp [Fin.lt_def, Fin.val_last],
    by rw [SimpleGraph.cycleGraph_adj']; left
       rw [Fin.coe_sub_iff_lt.mpr (by simp [Fin.lt_def, Fin.val_last])]
       simp [Fin.val_last]⟩
  let s := edgeCentralSplitting (R := k) (G := G) e
  have hQ_eq : G.deleteEdges {s(e.val.1, e.val.2)} = SimpleGraph.pathGraph (n + 3) :=
    cycleGraph_deleteWrapEdge_eq_pathGraph n
  let φQ : G.deleteEdges {s(e.val.1, e.val.2)} ≃g SimpleGraph.pathGraph (n + 3) :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_rel_iff' := fun {u v} ↦ by
        change (SimpleGraph.pathGraph (n + 3)).Adj u v ↔ _; rw [← hQ_eq] }
  let eQ : (DaniMainkar k G ⧸ edgeCentralIdeal k G e) ≃ₗ⁅k⁆ Q :=
    (quotEdgeEquiv (R := k) (G := G) e).trans (isoEquiv φQ)
  let _ : LieRingModule (DaniMainkar k G) k := trivLieRingMod k (DaniMainkar k G)
  let _ : LieModule k (DaniMainkar k G) k := trivLieMod k (DaniMainkar k G)
  have _ : LieModule.IsTrivial (DaniMainkar k G) k := ⟨fun _ _ ↦ rfl⟩
  let _ : LieRingModule (DaniMainkar k G ⧸ edgeCentralIdeal k G e) k :=
    trivLieRingMod k (DaniMainkar k G ⧸ edgeCentralIdeal k G e)
  let _ : LieModule k (DaniMainkar k G ⧸ edgeCentralIdeal k G e) k :=
    trivLieMod k (DaniMainkar k G ⧸ edgeCentralIdeal k G e)
  have _ : LieModule.IsTrivial (DaniMainkar k G ⧸ edgeCentralIdeal k G e) k := ⟨fun _ _ ↦ rfl⟩
  let _ : LieRingModule Q k := trivLieRingMod k Q
  let _ : LieModule k Q k := trivLieMod k Q
  have _ : LieModule.IsTrivial Q k := ⟨fun _ _ ↦ rfl⟩
  have : Module.Finite k (DaniMainkar k G) := Module.Finite.of_basis (basis k G)
  have hG := gysin_finrank_le s p
  rw [ceCohomology_finrank_eq_bettiNumber G (p + 1),
    ceCohomology_finrank_eq_of_lieEquiv eQ (p + 1),
    ceCohomology_finrank_eq_of_lieEquiv eQ p,
    ceCohomology_finrank_eq_bettiNumber (SimpleGraph.pathGraph (n + 3)) (p + 1),
    ceCohomology_finrank_eq_bettiNumber (SimpleGraph.pathGraph (n + 3)) p] at hG
  exact hG

/-- Two-sided Fibonacci squeeze for the total Betti number of every cycle graph `C_{n+3}`:
`2^{n+1} F_{n+4} ≤ b(C_{n+3}, 1) ≤ 2^{n+3} F_{n+5}`. -/
theorem totalBetti_cycleGraph_bounds (k : Type) [Field k] (n : ℕ) :
    2 ^ (n + 1) * Nat.fib (n + 4) ≤
        (poincarePoly k (SimpleGraph.cycleGraph (n + 3))).eval 1 ∧
      (poincarePoly k (SimpleGraph.cycleGraph (n + 3))).eval 1 ≤
        2 ^ (n + 3) * Nat.fib (n + 5) := by
  have heval : ∀ {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (N : ℕ),
      Fintype.card V + Fintype.card (OrderedEdge G) ≤ N →
      (poincarePoly k G).eval 1 = ∑ p ∈ Finset.range (N + 1), bettiNumber k G p :=
    fun {V} _ _ G _ N hN ↦ by
      unfold poincarePoly
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, one_pow, mul_one]
      refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hN 1)) fun p _ hp ↦ ?_
      rw [Finset.mem_range] at hp
      have hd : Module.finrank k (DaniMainkar k G) =
          Fintype.card V + Fintype.card (OrderedEdge G) := by
        rw [Module.finrank_eq_card_basis (basis k G), Fintype.card_sum]
      exact bettiNumber_eq_zero_of_lt k G (by omega)
  let dC := Fintype.card (Fin (n + 3)) + Fintype.card (OrderedEdge (SimpleGraph.cycleGraph (n + 3)))
  let dP2 := Fintype.card (Fin (n + 2)) + Fintype.card (OrderedEdge (SimpleGraph.pathGraph (n + 2)))
  let dP3 := Fintype.card (Fin (n + 3)) + Fintype.card (OrderedEdge (SimpleGraph.pathGraph (n + 3)))
  have hle_P2_C : dP2 ≤ dC := by
    have hE : Fintype.card (OrderedEdge (SimpleGraph.pathGraph (n + 2))) ≤
        Fintype.card (OrderedEdge (SimpleGraph.cycleGraph (n + 3))) := by
      refine Fintype.card_le_of_injective
        (fun e : OrderedEdge (SimpleGraph.pathGraph (n + 2)) ↦
          ⟨(e.val.1.castSucc, e.val.2.castSucc),
            by exact Fin.castSucc_lt_castSucc_iff.mpr e.property.1,
            by
              have hadj := (SimpleGraph.pathGraph_adj).mp e.property.2
              rw [SimpleGraph.cycleGraph_adj']
              have hlt : e.val.1.castSucc < e.val.2.castSucc :=
                Fin.castSucc_lt_castSucc_iff.mpr e.property.1
              right; rw [Fin.coe_sub_iff_le.mpr hlt.le]
              simp only [Fin.val_castSucc]; omega⟩)
        fun _ _ h ↦ Subtype.ext (Prod.ext
          (Fin.castSucc_inj.mp (congrArg (fun x ↦ x.val.1) h))
          (Fin.castSucc_inj.mp (congrArg (fun x ↦ x.val.2) h)))
    simp only [dP2, dC, Fintype.card_fin]; omega
  have hle_P3_C : dP3 ≤ dC := by
    have hdel := cycleGraph_deleteWrapEdge_eq_pathGraph n
    refine Nat.add_le_add_left (Fintype.card_le_of_injective
      (fun e : OrderedEdge (SimpleGraph.pathGraph (n + 3)) ↦
        ⟨e.val, e.property.1, by
          have hsub := congrArg (fun H : SimpleGraph (Fin (n + 3)) ↦ H.Adj e.val.1 e.val.2) hdel
          exact (SimpleGraph.deleteEdges_adj.mp (hsub.mpr e.property.2)).1⟩)
      fun _ _ h ↦ Subtype.ext (congrArg (fun x : OrderedEdge (SimpleGraph.cycleGraph (n + 3)) ↦
        x.val) h)) _
  constructor
  · have hfib : (poincarePoly k (SimpleGraph.pathGraph (n + 2))).eval 1 =
        2 ^ (n + 1) * Nat.fib (n + 4) := pathTotalBetti_eq_fib k (n + 2) (by omega)
    rw [← hfib, heval (SimpleGraph.pathGraph (n + 2)) dC hle_P2_C,
      heval (SimpleGraph.cycleGraph (n + 3)) dC le_rfl]
    exact Finset.sum_le_sum fun p _ ↦ bettiNumber_cycleGraph_ge_pathGraph k n p
  · have hfib : (poincarePoly k (SimpleGraph.pathGraph (n + 3))).eval 1 =
        2 ^ (n + 2) * Nat.fib (n + 5) := pathTotalBetti_eq_fib k (n + 3) (by omega)
    have hP3_sum := heval (SimpleGraph.pathGraph (n + 3)) dP3 le_rfl
    have hC_sum := heval (SimpleGraph.cycleGraph (n + 3)) dC le_rfl
    rw [hC_sum]
    rw [Finset.sum_range_succ']
    have h0 : bettiNumber k (SimpleGraph.cycleGraph (n + 3)) 0 = 1 := bettiNumber_zero k _
    have h0P : bettiNumber k (SimpleGraph.pathGraph (n + 3)) 0 = 1 := bettiNumber_zero k _
    have hmid : ∑ p ∈ Finset.range dC, bettiNumber k (SimpleGraph.cycleGraph (n + 3)) (p + 1) ≤
        ∑ p ∈ Finset.range dC,
          (bettiNumber k (SimpleGraph.pathGraph (n + 3)) (p + 1) +
           bettiNumber k (SimpleGraph.pathGraph (n + 3)) p) :=
      Finset.sum_le_sum fun p _ ↦ bettiNumber_cycleGraph_le_gysin_pathGraph k n p
    rw [Finset.sum_add_distrib] at hmid
    have hs1 : ∑ p ∈ Finset.range dC, bettiNumber k (SimpleGraph.pathGraph (n + 3)) (p + 1) + 1 =
        ∑ p ∈ Finset.range (dC + 1), bettiNumber k (SimpleGraph.pathGraph (n + 3)) p := by
      rw [Finset.sum_range_succ', h0P]
    have hs2 : ∑ p ∈ Finset.range dC, bettiNumber k (SimpleGraph.pathGraph (n + 3)) p ≤
        ∑ p ∈ Finset.range (dC + 1), bettiNumber k (SimpleGraph.pathGraph (n + 3)) p := by
      rw [Finset.sum_range_succ]; omega
    have hP3_eq : ∑ p ∈ Finset.range (dC + 1), bettiNumber k (SimpleGraph.pathGraph (n + 3)) p =
        (poincarePoly k (SimpleGraph.pathGraph (n + 3))).eval 1 :=
      (heval (SimpleGraph.pathGraph (n + 3)) dC hle_P3_C).symm
    have h2eq : 2 ^ (n + 3) * Nat.fib (n + 5) = 2 * (2 ^ (n + 2) * Nat.fib (n + 5)) := by ring
    rw [h2eq, ← hfib, ← hP3_eq]; omega

/-- Zeroth Betti number of a cycle graph: `b_0(C_n) = 1`. -/
theorem bettiNumber_cycleGraph_zero (k : Type) [Field k] (n : ℕ) :
    bettiNumber k (SimpleGraph.cycleGraph n) 0 = 1 :=
  bettiNumber_zero k _

/-- First Betti number of a cycle graph: `b_1(C_n) = n`. -/
theorem bettiNumber_cycleGraph_one (k : Type) [Field k] (n : ℕ) :
    bettiNumber k (SimpleGraph.cycleGraph n) 1 = n := by
  simpa using bettiNumber_one k (SimpleGraph.cycleGraph n)

/-- Second Betti number of a cycle graph `C_n` (`n ≥ 4`): `2 b_2(C_n) = n (n + 3)`. -/
theorem bettiNumber_cycleGraph_two (k : Type) [Field k] (n : ℕ) (hn : 4 ≤ n) :
    2 * bettiNumber k (SimpleGraph.cycleGraph n) 2 = n * (n + 3) := by
  have hb := bettiNumber_two k (SimpleGraph.cycleGraph n)
  have htri : ((SimpleGraph.cycleGraph n).cliqueFinset 3).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro s hs
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at hs
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := hs
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have h1 : (a - b).val = 1 ∨ (b - a).val = 1 := (SimpleGraph.cycleGraph_adj').mp hab
    have h2 : (b - c).val = 1 ∨ (c - b).val = 1 := (SimpleGraph.cycleGraph_adj').mp hbc
    have h3 : (a - c).val = 1 ∨ (c - a).val = 1 := (SimpleGraph.cycleGraph_adj').mp hac
    have hsub : ∀ x y : Fin (m + 4), (x - y).val = 1 →
        x.val = y.val + 1 ∨ (x.val = 0 ∧ y.val = m + 3) := fun x y h ↦ by
      by_cases hle : y ≤ x
      · rw [Fin.coe_sub_iff_le.mpr hle] at h; omega
      · rw [Fin.coe_sub_iff_lt.mpr (lt_of_not_ge hle)] at h
        have := x.isLt; have := y.isLt; omega
    have ha := a.isLt; have hb' := b.isLt; have hc := c.isLt
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    · rcases hsub _ _ h1 with _ | _ <;> rcases hsub _ _ h2 with _ | _ <;>
        rcases hsub _ _ h3 with _ | _ <;> omega
    · rcases hsub _ _ h1 with _ | _ <;> rcases hsub _ _ h2 with _ | _ <;>
        rcases hsub _ _ h3 with _ | _ <;> omega
    · rcases hsub _ _ h1 with _ | _ <;> rcases hsub _ _ h2 with _ | _ <;>
        rcases hsub _ _ h3 with _ | _ <;> omega
    · rcases hsub _ _ h1 with _ | _ <;> rcases hsub _ _ h2 with _ | _ <;>
        rcases hsub _ _ h3 with _ | _ <;> omega
    · rcases hsub _ _ h1 with _ | _ <;> rcases hsub _ _ h2 with _ | _ <;>
        rcases hsub _ _ h3 with _ | _ <;> omega
    · rcases hsub _ _ h1 with _ | _ <;> rcases hsub _ _ h2 with _ | _ <;>
        rcases hsub _ _ h3 with _ | _ <;> omega
    · rcases hsub _ _ h1 with _ | _ <;> rcases hsub _ _ h2 with _ | _ <;>
        rcases hsub _ _ h3 with _ | _ <;> omega
    · rcases hsub _ _ h1 with _ | _ <;> rcases hsub _ _ h2 with _ | _ <;>
        rcases hsub _ _ h3 with _ | _ <;> omega
  have hdeg : ∀ v : Fin n, (SimpleGraph.cycleGraph n).degree v = 2 := fun v ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    rw [SimpleGraph.degree, SimpleGraph.cycleGraph_neighborFinset]
    refine Finset.card_pair fun h ↦ ?_
    have h2 : (v + 1) - (v - 1) = (2 : Fin (m + 4)) := by
      have : (1 : Fin (m + 4)) + 1 = 2 := by ext; simp [Fin.val_add]
      rw [← this]; abel
    rw [h, sub_self] at h2
    have := congrArg Fin.val h2
    simp only [Fin.val_zero] at this
    change 0 = 2 % (m + 4) at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega
  rw [htri, mul_zero, add_zero, Fintype.card_fin] at hb
  simp_rw [hdeg] at hb
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hb
  rw [hb]; zify [show 1 ≤ n by omega]; ring

/-- Every cycle graph `C_n` (`n ≥ 3`) yields a symplectic Dani–Mainkar Lie algebra over every
field `k`. -/
theorem hasSymplecticForm_cycleGraph (k : Type) [Field k] (n : ℕ) (hn : 3 ≤ n) :
    HasSymplecticForm k (SimpleGraph.cycleGraph n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [hasSymplecticForm_iff]
  have hcardE : Fintype.card (OrderedEdge (SimpleGraph.cycleGraph (m + 3))) = m + 3 := by
    rw [card_orderedEdge_eq_card_edgeFinset]
    have hhs := SimpleGraph.sum_degrees_eq_twice_card_edges (SimpleGraph.cycleGraph (m + 3))
    have hdeg : ∀ v : Fin (m + 3), (SimpleGraph.cycleGraph (m + 3)).degree v = 2 := fun v ↦ by
      rw [SimpleGraph.degree, SimpleGraph.cycleGraph_neighborFinset]
      refine Finset.card_pair fun h ↦ ?_
      have h2 : (v + 1) - (v - 1) = (2 : Fin (m + 3)) := by
        have : (1 : Fin (m + 3)) + 1 = 2 := by ext; simp [Fin.val_add]
        rw [← this]; abel
      rw [h, sub_self] at h2
      have := congrArg Fin.val h2
      change 0 = 2 % (m + 3) at this
      rw [Nat.mod_eq_of_lt (by omega)] at this
      omega
    simp_rw [hdeg] at hhs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hhs
    omega
  refine ⟨by rw [Fintype.card_fin, hcardE]; exact ⟨m + 3, by ring⟩, ?_⟩
  let sdr : OrderedEdge (SimpleGraph.cycleGraph (m + 3)) → Fin (m + 3) := fun e ↦
    if e.val.1.val = 0 ∧ e.val.2.val = m + 2 then e.val.2 else e.val.1
  refine ⟨sdr, ?_, fun e ↦ by dsimp only [sdr]; split_ifs <;> simp⟩
  have hstep : ∀ e : OrderedEdge (SimpleGraph.cycleGraph (m + 3)),
      (e.val.1.val = 0 ∧ e.val.2.val = m + 2) ∨ e.val.1.val + 1 = e.val.2.val := fun e ↦ by
    have hadj := (SimpleGraph.cycleGraph_adj').mp e.property.2
    have hlt : e.val.1.val < e.val.2.val := Fin.lt_def.mp e.property.1
    have h2 := e.val.2.isLt
    rcases hadj with h | h
    · rw [Fin.coe_sub_iff_lt.mpr e.property.1] at h; left; omega
    · rw [Fin.coe_sub_iff_le.mpr e.property.1.le] at h; right; omega
  intro e₁ e₂ heq
  apply Subtype.ext; dsimp only [sdr] at heq
  rcases hstep e₁ with h1 | h1 <;> rcases hstep e₂ with h2 | h2
  · rw [ite_eq_left h1, ite_eq_left h2] at heq
    exact Prod.ext (Fin.ext (h1.1.trans h2.1.symm)) heq
  · rw [ite_eq_left h1, ite_eq_right (by omega)] at heq
    have := congrArg Fin.val heq; have := e₂.val.2.isLt; omega
  · rw [ite_eq_right (by omega), ite_eq_left h2] at heq
    have := congrArg Fin.val heq; have := e₁.val.2.isLt; omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at heq
    have hv1 : e₁.val.1.val = e₂.val.1.val := congrArg Fin.val heq
    exact Prod.ext heq (Fin.ext (by omega))

/-- ABGGLP essential decomposition separating `β(C_n, x)` from the proper induced subgraphs
(every proper induced subgraph of `C_n` is a disjoint union of paths). -/
theorem poincarePoly_cycleGraph_ess_decomp (k : Type) [Field k] (n : ℕ) :
    poincarePoly k (SimpleGraph.cycleGraph n) =
      essentialPoincarePoly k (SimpleGraph.cycleGraph n) +
        ∑ S ∈ Finset.univ.erase (Finset.univ : Finset (Fin n)),
          essentialPoincarePoly k ((SimpleGraph.cycleGraph n).induce (S : Set (Fin n))) := by
  rw [poincarePoly_eq_sum_essential, ← Finset.add_sum_erase _ _ (Finset.mem_univ Finset.univ)]
  congr 1
  have hiso : ((SimpleGraph.cycleGraph n).induce ((Finset.univ : Finset (Fin n)) : Set (Fin n))) ≃g
      SimpleGraph.cycleGraph n :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, by simp⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  ext p
  rw [coeff_essentialPoincarePoly, coeff_essentialPoincarePoly]
  exact essentialBetti_congr _ _ hiso p

end CycleGraphs

section CompleteGraphs

/-- The complete graph `K_n` has `choose n 2` ordered edges. -/
theorem completeGraph_card_edges (n : ℕ) :
    Fintype.card (OrderedEdge (⊤ : SimpleGraph (Fin n))) = n.choose 2 := by
  rw [card_orderedEdge_eq_card_edgeFinset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]

/-- Dimension of the free 2-step nilpotent Lie algebra `L(K_n)`: `n + choose n 2`. -/
theorem completeGraph_finrank (k : Type) [Field k] (n : ℕ) :
    Module.finrank k (completeGraphAlg k n) = n + n.choose 2 := by
  rw [Module.finrank_eq_card_basis (basis k (⊤ : SimpleGraph (Fin n))), Fintype.card_sum,
    Fintype.card_fin, completeGraph_card_edges]

/-- Zeroth Betti number of `K_n`: `b_0(K_n) = 1`. -/
theorem bettiNumber_completeGraph_zero (k : Type) [Field k] (n : ℕ) :
    bettiNumber k (⊤ : SimpleGraph (Fin n)) 0 = 1 :=
  bettiNumber_zero k _

/-- First Betti number of `K_n`: `b_1(K_n) = n`. -/
theorem bettiNumber_completeGraph_one (k : Type) [Field k] (n : ℕ) :
    bettiNumber k (⊤ : SimpleGraph (Fin n)) 1 = n := by
  simpa using bettiNumber_one k (⊤ : SimpleGraph (Fin n))

/-- Second Betti number of the free 2-step nilpotent Lie algebra `L(K_n)` over any field `k`:
`3 b_2(K_n) = n (n - 1) (n + 1)`. -/
theorem bettiNumber_completeGraph_two (k : Type) [Field k] (n : ℕ) :
    3 * bettiNumber k (⊤ : SimpleGraph (Fin n)) 2 = n * (n - 1) * (n + 1) := by
  have hb := bettiNumber_two k (⊤ : SimpleGraph (Fin n))
  have hdeg : ∀ v : Fin n, (⊤ : SimpleGraph (Fin n)).degree v = n - 1 := fun v ↦ by
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_top, Finset.card_compl,
      Finset.card_singleton, Fintype.card_fin]
  have htri : ((⊤ : SimpleGraph (Fin n)).cliqueFinset 3).card = n.choose 3 := by
    have : (⊤ : SimpleGraph (Fin n)).cliqueFinset 3 = Finset.univ.powersetCard 3 := by
      ext s; simp only [SimpleGraph.mem_cliqueFinset_iff, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      exact ⟨fun h ↦ h.card_eq, fun hc ↦ ⟨fun _ _ _ _ hne ↦ hne, hc⟩⟩
    rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [htri, Fintype.card_fin] at hb
  simp_rw [hdeg] at hb
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hb
  have h6 : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    have hmul : 6 * (n.descFactorial 3 / Nat.factorial 3) = n.descFactorial 3 :=
      Nat.mul_div_cancel' (Nat.factorial_dvd_descFactorial n 3)
    rw [hmul, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
    ring
  cases n with
  | zero =>
    simp only [zero_tsub, mul_zero, zero_add, mul_one, mul_eq_zero, OfNat.ofNat_ne_zero,
      false_or, Nat.choose_zero_succ] at hb ⊢
    omega
  | succ m =>
    cases m with
    | zero =>
      simp only [Nat.reduceAdd, Nat.choose_eq_zero_of_lt (by omega : 1 < 3), mul_zero,
        add_zero, Nat.sub_self] at hb ⊢
      omega
    | succ r =>
      have hsub2 : r + 1 + 1 - 1 = r + 1 := rfl
      have hsub3 : r + 1 + 1 - 2 = r := rfl
      have hadd : r + 1 + 1 = r + 2 := rfl
      rw [hsub2, hadd] at hb h6
      rw [hsub3] at h6
      have hmul : 6 * bettiNumber k (⊤ : SimpleGraph (Fin (r + 2))) 2 +
          6 * (r + 2).choose 3 = 3 * ((r + 2) * (r + 1) + (r + 2) * (r + 1) ^ 2) := by omega
      rw [h6] at hmul
      zify at hmul ⊢
      nlinarith

/-- Third Betti number of `K_n` over any characteristic-zero field (wrapper of
`bettiNumber_three_top`, fixing ABGGLP's line-911 typo `β_3(K_4): 26 → 14`). -/
theorem bettiNumber_completeGraph_three (k : Type) [Field k] [CharZero k] (n : ℕ) :
    bettiNumber k (⊤ : SimpleGraph (Fin n)) 3 =
      n.choose 2 + 9 * n.choose 3 + 14 * n.choose 4 + 6 * n.choose 5 :=
  bettiNumber_three_top k n

/-- `L(K_n)` is symplectic iff `n = 0` or `n = 3`. -/
theorem hasSymplecticForm_completeGraph_iff (k : Type) [Field k] (n : ℕ) :
    HasSymplecticForm k (⊤ : SimpleGraph (Fin n)) ↔ n = 0 ∨ n = 3 := by
  rw [hasSymplecticForm_iff_components]
  constructor
  · rintro ⟨heven, hcomp⟩
    have hE : Fintype.card (OrderedEdge (⊤ : SimpleGraph (Fin n))) = n.choose 2 :=
      completeGraph_card_edges n
    rw [Fintype.card_fin, hE] at heven
    have hle : n ≤ 3 := by
      by_contra hgt; push Not at hgt
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      have hconn : (⊤ : SimpleGraph (Fin n)).Connected := SimpleGraph.connected_top
      let c : (⊤ : SimpleGraph (Fin n)).ConnectedComponent :=
        (⊤ : SimpleGraph (Fin n)).connectedComponentMk ⟨0, by omega⟩
      have hc := hcomp c
      let _ := Fintype.ofFinite c.supp
      have hV : Fintype.card c.supp = n :=
        (Fintype.card_congr
          { toFun := Subtype.val
            invFun := fun v ↦ ⟨v, by
              change (⊤ : SimpleGraph (Fin n)).connectedComponentMk v = c
              exact SimpleGraph.ConnectedComponent.eq.mpr (hconn.preconnected v ⟨0, by omega⟩)⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin n)
      let _ := Fintype.ofFinite (OrderedEdge ((⊤ : SimpleGraph (Fin n)).induce c.supp))
      have hEc : Fintype.card (OrderedEdge ((⊤ : SimpleGraph (Fin n)).induce c.supp)) =
          n.choose 2 := by
        rw [← completeGraph_card_edges n]
        refine Fintype.card_congr
          { toFun := fun e : OrderedEdge ((⊤ : SimpleGraph (Fin n)).induce c.supp) ↦
              (⟨(e.val.1.val, e.val.2.val), e.property.1, e.property.2⟩ :
                OrderedEdge (⊤ : SimpleGraph (Fin n)))
            invFun := fun e : OrderedEdge (⊤ : SimpleGraph (Fin n)) ↦
              (⟨(⟨e.val.1, SimpleGraph.ConnectedComponent.eq.mpr
                    (hconn.preconnected _ ⟨0, by omega⟩)⟩,
                 ⟨e.val.2, SimpleGraph.ConnectedComponent.eq.mpr
                    (hconn.preconnected _ ⟨0, by omega⟩)⟩), e.property.1, e.property.2⟩ :
                OrderedEdge ((⊤ : SimpleGraph (Fin n)).induce c.supp))
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hV, hEc] at hc
      have : 2 * n.choose 2 = n * (n - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
      have hle : n * (n - 1) ≤ 2 * n := by omega
      have hge : n * 3 ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
      omega
    interval_cases n
    · exact Or.inl rfl
    · exfalso; obtain ⟨t, ht⟩ := heven; simp at ht; omega
    · exfalso; obtain ⟨t, ht⟩ := heven; simp at ht; omega
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨by simp, fun c ↦ c.nonempty_supp.elim fun v _ ↦ v.elim0⟩
    · refine ⟨by rw [completeGraph_card_edges 3, Fintype.card_fin]; decide, fun c ↦ ?_⟩
      have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := SimpleGraph.connected_top
      let _ := Fintype.ofFinite c.supp
      have hV : Fintype.card c.supp = 3 :=
        (Fintype.card_congr
          { toFun := Subtype.val
            invFun := fun v ↦ ⟨v, by
              obtain ⟨w, hw⟩ := c.nonempty_supp
              change (⊤ : SimpleGraph (Fin 3)).connectedComponentMk v = c
              rw [← (hw : (⊤ : SimpleGraph (Fin 3)).connectedComponentMk w = c)]
              exact SimpleGraph.ConnectedComponent.eq.mpr (hconn.preconnected v w)⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin 3)
      let _ := Fintype.ofFinite (OrderedEdge ((⊤ : SimpleGraph (Fin 3)).induce c.supp))
      have hEc : Fintype.card (OrderedEdge ((⊤ : SimpleGraph (Fin 3)).induce c.supp)) ≤ 3 :=
        (Fintype.card_le_of_injective
          (fun e : OrderedEdge ((⊤ : SimpleGraph (Fin 3)).induce c.supp) ↦
            (⟨(e.val.1.val, e.val.2.val), e.property.1, e.property.2⟩ :
              OrderedEdge (⊤ : SimpleGraph (Fin 3))))
          fun _ _ h ↦ Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun x ↦ x.val.1) h))
            (Subtype.ext (congrArg (fun x ↦ x.val.2) h)))).trans_eq
          (by rw [completeGraph_card_edges 3]; decide)
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; omega

/-- Independence polynomial of the free 2-step nilpotent Lie algebra `L(K_n)`:
`1 + n X` (only `∅` and singletons are independent sets in `K_n`). -/
theorem lieIndepPoly_completeGraph (k : Type) [Field k] (n : ℕ)
    [LieRingModule (completeGraphAlg k n) k] [LieModule k (completeGraphAlg k n) k]
    [LieModule.IsTrivial (completeGraphAlg k n) k] :
    lieIndepPoly k (completeGraphAlg k n) = 1 + Polynomial.C n * Polynomial.X := by
  unfold completeGraphAlg
  rw [lieIndepPoly_daniMainkar_eq]
  unfold graphIndepPoly
  rw [Fintype.card_fin]
  have hterm : ∀ p : ℕ,
      (Finset.univ.filter fun S : Finset (Fin n) ↦
        S.card = p ∧ ∀ u ∈ S, ∀ v ∈ S, ¬(⊤ : SimpleGraph (Fin n)).Adj u v).card =
      if p = 0 then 1 else if p = 1 then n else 0 := fun p ↦ by
    cases p with
    | zero =>
      simp only [↓reduceIte]
      have : (Finset.univ.filter fun S : Finset (Fin n) ↦
          S.card = 0 ∧ ∀ u ∈ S, ∀ v ∈ S, ¬(⊤ : SimpleGraph (Fin n)).Adj u v) = {∅} := by
        ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Finset.card_eq_zero]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩
      rw [this, Finset.card_singleton]
    | succ q =>
      cases q with
      | zero =>
        simp only [Nat.reduceEqDiff, ↓reduceIte]
        have : (Finset.univ.filter fun S : Finset (Fin n) ↦
            S.card = 1 ∧ ∀ u ∈ S, ∀ v ∈ S, ¬(⊤ : SimpleGraph (Fin n)).Adj u v) =
            Finset.univ.image (fun v : Fin n ↦ {v}) := by
          ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨hc, _⟩
            obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc; exact ⟨v, rfl⟩
          · rintro ⟨v, rfl⟩; simp
        rw [this, Finset.card_image_of_injective _ (fun _ _ h ↦ Finset.singleton_injective h),
          Finset.card_univ, Fintype.card_fin]
      | succ r =>
        simp only [Nat.reduceEqDiff, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro S hS
        obtain ⟨_, hc, hni⟩ := Finset.mem_filter.mp hS
        have h1 : 1 < S.card := by omega
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1
        exact hni u hu v hv huv
  refine (Finset.sum_congr rfl fun p _ ↦ congrArg (Polynomial.monomial p) (by
    convert hterm p)).trans ?_
  cases n with
  | zero => simp [Polynomial.monomial_zero_left]
  | succ m =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.reduceEqDiff, ↓reduceIte, Polynomial.monomial_zero_left,
      Polynomial.monomial_zero_right, Finset.sum_const_zero, zero_add]
    rw [Polynomial.C_mul_X_eq_monomial, add_comm]
    ext d; rcases d with _ | _ | d <;> simp [Polynomial.coeff_monomial, Polynomial.coeff_one]

end CompleteGraphs

end DaniMainkar
