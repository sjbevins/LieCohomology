/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.PathGraphs.TopSplit

/-!
# Essential cohomology operators for path graphs

Defines the path-graph cohomology operators from `arXiv:2611.17014v2`, §2.3:
* `opI` (inclusion, with injectivity `opI_injective`, Lemma 3.4(I));
* `opA` (wedge with `x_n^*`) and `mulTopVert` (`x_n^* ·`);
* `KEss` (`𝒦_n^p`) and `KEssTilde` (`𝒦̃_n^p`);
* `opB1`, `opB2`, `opBPair` (wedge with `x_n^* x_{n-1,n}^*`, with injectivity `opBPair_injective`);
* `opD` (wedge with `x_{n-1,n}^* x_{n-1}^*`, realizing `D_n ∘ I_{n-1}`);
* `opC1`, `opC2`, `opCPair` (triple Massey operators via chosen linear sections of
  `MasseyPair1` and `MasseyPair2`).
-/

@[expose] public section

namespace DaniMainkar.PathGraphs

variable (k : Type) [Field k]

/-- Generic chain-map lift on `HSub` cohomology spaces. -/
noncomputable def liftHSub {n₁ n₂ p₁ p₂ : ℕ} {U₁ U₂ : Finset ℕ}
    (f : PathSub k n₁ U₁ p₁ →ₗ[k] PathSub k n₂ U₂ p₂)
    (hQ : ∀ α : PathSub k n₁ U₁ p₁, Q α.val = 0 → Q (f α).val = 0)
    (hB : ∀ α : PathSub k n₁ U₁ p₁, Q α.val = 0 →
      α ∈ prevImg k (C := fun q ↦ ↥(PathSub k n₁ U₁ q)) (QSub k n₁ U₁) p₁ →
      f α ∈ prevImg k (C := fun q ↦ ↥(PathSub k n₂ U₂ q)) (QSub k n₂ U₂) p₂) :
    HSub k n₁ U₁ p₁ →ₗ[k] HSub k n₂ U₂ p₂ :=
  let B₁ := (prevImg k (C := fun q ↦ ↥(PathSub k n₁ U₁ q)) (QSub k n₁ U₁) p₁).comap
    (LinearMap.ker (QSub k n₁ U₁ p₁)).subtype
  let B₂ := (prevImg k (C := fun q ↦ ↥(PathSub k n₂ U₂ q)) (QSub k n₂ U₂) p₂).comap
    (LinearMap.ker (QSub k n₂ U₂ p₂)).subtype
  let fKer : LinearMap.ker (QSub k n₁ U₁ p₁) →ₗ[k] LinearMap.ker (QSub k n₂ U₂ p₂) :=
    { toFun := fun ⟨α, hα⟩ ↦
        ⟨f α, Subtype.ext (hQ α (congrArg Subtype.val hα))⟩
      map_add' := fun ⟨α, _⟩ ⟨β, _⟩ ↦ Subtype.ext (map_add f α β)
      map_smul' := fun r ⟨α, _⟩ ↦ Subtype.ext (map_smul f r α) }
  Submodule.liftQ B₁ (B₂.mkQ.comp fKer) fun ⟨α, hα⟩ hmem ↦ by
    change B₂.mkQ (fKer ⟨α, hα⟩) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    exact hB α (congrArg Subtype.val hα) hmem

lemma liftHSub_mkHSub {n₁ n₂ p₁ p₂ : ℕ} {U₁ U₂ : Finset ℕ}
    (f : PathSub k n₁ U₁ p₁ →ₗ[k] PathSub k n₂ U₂ p₂)
    (hQ : ∀ α : PathSub k n₁ U₁ p₁, Q α.val = 0 → Q (f α).val = 0)
    (hB : ∀ α : PathSub k n₁ U₁ p₁, Q α.val = 0 →
      α ∈ prevImg k (C := fun q ↦ ↥(PathSub k n₁ U₁ q)) (QSub k n₁ U₁) p₁ →
      f α ∈ prevImg k (C := fun q ↦ ↥(PathSub k n₂ U₂ q)) (QSub k n₂ U₂) p₂)
    (α : PathSub k n₁ U₁ p₁) (hα : Q α.val = 0) :
    liftHSub k f hQ hB (mkHSub k α hα) = mkHSub k (f α) (hQ α hα) := rfl

/-- Helper: `mkHSub` is compatible with equality of underlying `ExtAlg` values. -/
lemma mkHSub_congr {n p : ℕ} {U : Finset ℕ} {α β : PathSub k n U p}
    {hα : Q α.val = 0} {hβ : Q β.val = 0} (h : α.val = β.val) :
    mkHSub k α hα = mkHSub k β hβ := by
  have heq : α = β := Subtype.ext h
  subst heq; rfl

/-- Helper: `mkHSub` respects addition of underlying cocycles. -/
lemma mkHSub_add {n p : ℕ} {U : Finset ℕ} (α β : PathSub k n U p)
    (hα : Q α.val = 0) (hβ : Q β.val = 0) :
    mkHSub k (α + β) (by change Q (α.val + β.val) = 0; rw [map_add, hα, hβ, add_zero]) =
      mkHSub k α hα + mkHSub k β hβ := rfl

/-- Helper: `mkHSub` respects subtraction of underlying cocycles. -/
lemma mkHSub_sub {n p : ℕ} {U : Finset ℕ} (α β : PathSub k n U p)
    (hα : Q α.val = 0) (hβ : Q β.val = 0) :
    mkHSub k (α - β) (by change Q (α.val - β.val) = 0; rw [map_sub, hα, hβ, sub_zero]) =
      mkHSub k α hα - mkHSub k β hβ := rfl

/-- Helper: `mkHSub` respects scalar multiplication. -/
lemma mkHSub_smul {n p : ℕ} {U : Finset ℕ} (r : k) (α : PathSub k n U p)
    (hα : Q α.val = 0) :
    mkHSub k (r • α) (by change Q (r • α.val) = 0; rw [map_smul, hα, smul_zero]) =
      r • mkHSub k α hα := rfl

/-- Helper: `mkHSub` of zero is zero. -/
@[simp] lemma mkHSub_zero {n p : ℕ} {U : Finset ℕ} :
    mkHSub k (0 : PathSub k n U p) (map_zero _) = 0 := rfl

/-- Essential inclusion `opI : HSub k (n - 1) U p →ₗ[k] HSub k n U p`. -/
noncomputable def opI (n : ℕ) (U : Finset ℕ) (p : ℕ) :
    HSub k (n - 1) U p →ₗ[k] HSub k n U p :=
  liftHSub k
    { toFun := fun α ↦ ⟨α.val, fun S hS ↦
        ⟨monoInPath_mono (by omega) (α.property S hS).1,
          (α.property S hS).2.1, (α.property S hS).2.2⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (fun _ hα ↦ hα)
    (fun α _ hmem ↦ by
      cases p with
      | zero => exact Subtype.ext (show α.val = 0 from congrArg Subtype.val hmem)
      | succ q =>
        obtain ⟨β, hβ⟩ := hmem
        exact ⟨⟨β.val, fun S hS ↦ ⟨monoInPath_mono (by omega) (β.property S hS).1,
          (β.property S hS).2.1, (β.property S hS).2.2⟩⟩,
          Subtype.ext (show Q β.val = α.val from congrArg Subtype.val hβ)⟩)

@[simp]
lemma opI_mkHSub (n : ℕ) (U : Finset ℕ) (p : ℕ) (α : PathSub k (n - 1) U p)
    (hα : Q α.val = 0) :
    opI k n U p (mkHSub k α hα) =
      mkHSub k (n := n) ⟨α.val, fun S hS ↦ ⟨monoInPath_mono (by omega) (α.property S hS).1,
        (α.property S hS).2.1, (α.property S hS).2.2⟩⟩ hα := rfl

/-- Lemma 3.4(I): `opI` is injective for all `n, U, p`. -/
theorem opI_injective (n : ℕ) (U : Finset ℕ) (p : ℕ) : Function.Injective (opI k n U p) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  obtain ⟨⟨α, hα⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [LinearMap.mem_ker] at hq
  have hQα : Q α.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hα)
  change opI k n U p (mkHSub k α hQα) = 0 at hq
  rw [opI_mkHSub, mkHSub_eq_zero_iff] at hq
  change mkHSub k α hQα = 0
  rw [mkHSub_eq_zero_iff]
  cases p with
  | zero => exact hq
  | succ r =>
    obtain ⟨β, hβ⟩ := hq
    refine ⟨⟨projLevel (n - 1) β.val, fun T hT ↦ ?_⟩, ?_⟩
    · rw [projLevel, projPred_apply] at hT
      split_ifs at hT with hlev
      · exact ⟨hlev, (β.property T hT).2.1, (β.property T hT).2.2⟩
      · exact (hT rfl).elim
    · rw [Q_projLevel, hβ]
      exact (projPred_eq_self_iff _ _).mpr fun S hS ↦ (α.property S hS).1

/-- Wedge with `vert (n - 1)` from `PathE (n - 1) q` into `PathE n (q + 1)`. -/
lemma mulVert_mem_PathE {n q : ℕ} (hn : 1 ≤ n) {α : ExtAlg k} (hα : α ∈ PathE k (n - 1) q) :
    mulGen (.vert (n - 1)) α ∈ PathE k n (q + 1) := by
  have h := mulGen_mem_PathSub (n := n) (m := n - 1) (by omega)
    (show (PathGen.vert (n - 1)).inPath n by dsimp [PathGen.inPath]; omega) hα
  rwa [show Finset.range (n - 1) ∪ (PathGen.vert (n - 1)).verts = Finset.range n by
    ext x; simp [PathGen.verts, Finset.mem_range]; omega] at h

/-- Wedge with `vert (n - 1)` preserving `PathE n` (shifts degree by 1). -/
lemma mulTopVert_mem_PathE {n q : ℕ} (hn : 1 ≤ n) {α : ExtAlg k} (hα : α ∈ PathE k n q) :
    mulGen (.vert (n - 1)) α ∈ PathE k n (q + 1) := by
  have h := mulGen_mem_PathSub (n := n) (m := n) le_rfl
    (show (PathGen.vert (n - 1)).inPath n by dsimp [PathGen.inPath]; omega) hα
  rwa [show Finset.range n ∪ (PathGen.vert (n - 1)).verts = Finset.range n by
    ext x; simp [PathGen.verts, Finset.mem_range]; omega] at h

/-- Wedge with `vert (n - 1) ∧ edge (n - 2)` from `PathE (n - 1) q` into `PathE n (q + 2)`. -/
lemma mulB1_mem_PathE {n q : ℕ} (hn : 2 ≤ n) {α : ExtAlg k} (hα : α ∈ PathE k (n - 1) q) :
    mulGen (.vert (n - 1)) (mulGen (.edge (n - 2)) α) ∈ PathE k n (q + 2) := by
  have h1 := mulGen_mem_PathSub (n := n) (m := n - 1) (by omega)
    (show (PathGen.edge (n - 2)).inPath n by dsimp [PathGen.inPath]; omega) hα
  have h2 := mulGen_mem_PathSub (n := n) (m := n) le_rfl
    (show (PathGen.vert (n - 1)).inPath n by dsimp [PathGen.inPath]; omega) h1
  rwa [show Finset.range (n - 1) ∪ (PathGen.edge (n - 2)).verts ∪
      (PathGen.vert (n - 1)).verts = Finset.range n by
    ext x; simp [PathGen.verts, Finset.mem_range]; omega] at h2

/-- Wedge with `vert (n - 1) ∧ edge (n - 2)` from `PathE (n - 2) q` into `PathE n (q + 2)`. -/
lemma mulB2_mem_PathE {n q : ℕ} (hn : 2 ≤ n) {α : ExtAlg k} (hα : α ∈ PathE k (n - 2) q) :
    mulGen (.vert (n - 1)) (mulGen (.edge (n - 2)) α) ∈ PathE k n (q + 2) := by
  have h1 := mulGen_mem_PathSub (n := n) (m := n - 2) (by omega)
    (show (PathGen.edge (n - 2)).inPath n by dsimp [PathGen.inPath]; omega) hα
  have h2 := mulGen_mem_PathSub (n := n) (m := n) le_rfl
    (show (PathGen.vert (n - 1)).inPath n by dsimp [PathGen.inPath]; omega) h1
  rwa [show Finset.range (n - 2) ∪ (PathGen.edge (n - 2)).verts ∪
      (PathGen.vert (n - 1)).verts = Finset.range n by
    ext x; simp [PathGen.verts, Finset.mem_range]; omega] at h2

/-- Wedge with `edge (n - 2) ∧ vert (n - 2)` from `PathE (n - 2) q` into `PathE n (q + 2)`. -/
lemma mulD_mem_PathE {n q : ℕ} (hn : 2 ≤ n) {α : ExtAlg k} (hα : α ∈ PathE k (n - 2) q) :
    mulGen (.edge (n - 2)) (mulGen (.vert (n - 2)) α) ∈ PathE k n (q + 2) := by
  have h1 := mulGen_mem_PathSub (n := n) (m := n - 2) (by omega)
    (show (PathGen.vert (n - 2)).inPath n by dsimp [PathGen.inPath]; omega) hα
  have h2 := mulGen_mem_PathSub (n := n) (m := n) le_rfl
    (show (PathGen.edge (n - 2)).inPath n by dsimp [PathGen.inPath]; omega) h1
  rwa [show Finset.range (n - 2) ∪ (PathGen.vert (n - 2)).verts ∪
      (PathGen.edge (n - 2)).verts = Finset.range n by
    ext x; simp [PathGen.verts, Finset.mem_range]; omega] at h2

/-- Wedge with `edge (n - 2)` from `PathE (n - 1) q` into `PathE n (q + 1)`. -/
lemma mulEdge1_mem_PathE {n q : ℕ} (hn : 2 ≤ n) {α : ExtAlg k} (hα : α ∈ PathE k (n - 1) q) :
    mulGen (.edge (n - 2)) α ∈ PathE k n (q + 1) := by
  have h := mulGen_mem_PathSub (n := n) (m := n - 1) (by omega)
    (show (PathGen.edge (n - 2)).inPath n by dsimp [PathGen.inPath]; omega) hα
  rwa [show Finset.range (n - 1) ∪ (PathGen.edge (n - 2)).verts = Finset.range n by
    ext x; simp [PathGen.verts, Finset.mem_range]; omega] at h

/-- Wedge with `edge (n - 2)` from `PathE (n - 2) q` into `PathE n (q + 1)`. -/
lemma mulEdge2_mem_PathE {n q : ℕ} (hn : 2 ≤ n) {α : ExtAlg k} (hα : α ∈ PathE k (n - 2) q) :
    mulGen (.edge (n - 2)) α ∈ PathE k n (q + 1) := by
  have h := mulGen_mem_PathSub (n := n) (m := n - 2) (by omega)
    (show (PathGen.edge (n - 2)).inPath n by dsimp [PathGen.inPath]; omega) hα
  rwa [show Finset.range (n - 2) ∪ (PathGen.edge (n - 2)).verts = Finset.range n by
    ext x; simp [PathGen.verts, Finset.mem_range]; omega] at h

/-- Essential operator `A_n : HEss k (n - 1) p →ₗ[k] HEss k n (p + 1)` (`n ≥ 1`). -/
noncomputable def opA (n : ℕ) (hn : 1 ≤ n) (p : ℕ) :
    HEss k (n - 1) p →ₗ[k] HEss k n (p + 1) :=
  liftHSub k
    { toFun := fun α ↦ ⟨mulGen (.vert (n - 1)) α.val, mulVert_mem_PathE k hn α.property⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
    (fun α hα ↦ by change Q (mulGen _ α.val) = 0; rw [Q_mulGen_vert, hα, map_zero, neg_zero])
    (fun α _ hmem' ↦ by
      cases p with
      | zero => exact ⟨0, Subtype.ext (by simp [show α.val = 0 from congrArg Subtype.val hmem'])⟩
      | succ r =>
        obtain ⟨β, hβ⟩ := hmem'
        refine ⟨⟨-mulGen (.vert (n - 1)) β.val,
            Submodule.neg_mem _ (mulVert_mem_PathE k hn β.property)⟩, Subtype.ext ?_⟩
        change Q (-mulGen (.vert (n - 1)) β.val) = mulGen (.vert (n - 1)) α.val
        rw [map_neg, Q_mulGen_vert, neg_neg, show Q β.val = α.val from congrArg Subtype.val hβ])

@[simp]
lemma opA_mkHSub (n : ℕ) (hn : 1 ≤ n) (p : ℕ) (α : PathE k (n - 1) p) (hα : Q α.val = 0) :
    opA k n hn p (mkHSub k α hα) =
      mkHSub k ⟨mulGen (.vert (n - 1)) α.val, mulVert_mem_PathE k hn α.property⟩
        (by rw [Q_mulGen_vert, hα, map_zero, neg_zero]) := rfl

/-- Top-vertex multiplication `x_n^* · : HEss k n p →ₗ[k] HEss k n (p + 1)` (`n ≥ 1`). -/
noncomputable def mulTopVert (n : ℕ) (hn : 1 ≤ n) (p : ℕ) :
    HEss k n p →ₗ[k] HEss k n (p + 1) :=
  liftHSub k
    { toFun := fun α ↦ ⟨mulGen (.vert (n - 1)) α.val, mulTopVert_mem_PathE k hn α.property⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
    (fun α hα ↦ by change Q (mulGen _ α.val) = 0; rw [Q_mulGen_vert, hα, map_zero, neg_zero])
    (fun α _ hmem' ↦ by
      cases p with
      | zero => exact ⟨0, Subtype.ext (by simp [show α.val = 0 from congrArg Subtype.val hmem'])⟩
      | succ r =>
        obtain ⟨β, hβ⟩ := hmem'
        refine ⟨⟨-mulGen (.vert (n - 1)) β.val,
            Submodule.neg_mem _ (mulTopVert_mem_PathE k hn β.property)⟩, Subtype.ext ?_⟩
        change Q (-mulGen (.vert (n - 1)) β.val) = mulGen (.vert (n - 1)) α.val
        rw [map_neg, Q_mulGen_vert, neg_neg, show Q β.val = α.val from congrArg Subtype.val hβ])

@[simp]
lemma mulTopVert_mkHSub (n : ℕ) (hn : 1 ≤ n) (p : ℕ) (α : PathE k n p) (hα : Q α.val = 0) :
    mulTopVert k n hn p (mkHSub k α hα) =
      mkHSub k ⟨mulGen (.vert (n - 1)) α.val, mulTopVert_mem_PathE k hn α.property⟩
        (by rw [Q_mulGen_vert, hα, map_zero, neg_zero]) := rfl

/-- Essential kernel `𝒦_n^p = ker(x_n^* · : ℋ_n^p → ℋ_n^{p+1})`. -/
noncomputable def KEss (n : ℕ) (hn : 1 ≤ n) (p : ℕ) : Submodule k (HEss k n p) :=
  LinearMap.ker (mulTopVert k n hn p)

/-- Essential kernel `𝒦̃_n^p = ker(A_{n+1} : ℋ_n^p → ℋ_{n+1}^{p+1})`. -/
noncomputable def KEssTilde (n p : ℕ) : Submodule k (HEss k n p) :=
  LinearMap.ker (opA k (n + 1) (Nat.succ_pos n) p)

/-- Operator `B_n` component 1: `HEss k (n - 1) p →ₗ[k] HEss k n (p + 2)` (`n ≥ 2`). -/
noncomputable def opB1 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) :
    HEss k (n - 1) p →ₗ[k] HEss k n (p + 2) :=
  liftHSub k
    { toFun := fun α ↦ ⟨mulGen (.vert (n - 1)) (mulGen (.edge (n - 2)) α.val),
        mulB1_mem_PathE k hn α.property⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [map_smul]) }
    (fun α hα ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h := Q_mulGen_B (n - 2) α.val; rw [show n - 2 + 1 = n - 1 by omega] at h
      rw [h, hα, map_zero, map_zero])
    (fun α _ hmem' ↦ by
      cases p with
      | zero => exact ⟨0, Subtype.ext (by simp [show α.val = 0 from congrArg Subtype.val hmem'])⟩
      | succ r =>
        obtain ⟨β, hβ⟩ := hmem'
        refine ⟨⟨mulGen (.vert (n - 1)) (mulGen (.edge (n - 2)) β.val),
            mulB1_mem_PathE k hn β.property⟩, Subtype.ext ?_⟩
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        have h := Q_mulGen_B (n - 2) β.val; rw [show n - 2 + 1 = n - 1 by omega] at h
        change Q _ = _; rw [h, show Q β.val = α.val from congrArg Subtype.val hβ])

@[simp]
lemma opB1_mkHSub (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (α : PathE k (n - 1) p) (hα : Q α.val = 0) :
    opB1 k n hn p (mkHSub k α hα) =
      mkHSub k ⟨mulGen (.vert (n - 1)) (mulGen (.edge (n - 2)) α.val),
        mulB1_mem_PathE k hn α.property⟩
        (by
          have h := Q_mulGen_B (n - 2) α.val; rw [show n - 2 + 1 = n - 1 by omega] at h
          rw [h, hα, map_zero, map_zero]) := rfl

/-- Operator `B_n` component 2: `HEss k (n - 2) p →ₗ[k] HEss k n (p + 2)` (`n ≥ 2`). -/
noncomputable def opB2 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) :
    HEss k (n - 2) p →ₗ[k] HEss k n (p + 2) :=
  liftHSub k
    { toFun := fun α ↦ ⟨mulGen (.vert (n - 1)) (mulGen (.edge (n - 2)) α.val),
        mulB2_mem_PathE k hn α.property⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [map_smul]) }
    (fun α hα ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h := Q_mulGen_B (n - 2) α.val; rw [show n - 2 + 1 = n - 1 by omega] at h
      rw [h, hα, map_zero, map_zero])
    (fun α _ hmem' ↦ by
      cases p with
      | zero => exact ⟨0, Subtype.ext (by simp [show α.val = 0 from congrArg Subtype.val hmem'])⟩
      | succ r =>
        obtain ⟨β, hβ⟩ := hmem'
        refine ⟨⟨mulGen (.vert (n - 1)) (mulGen (.edge (n - 2)) β.val),
            mulB2_mem_PathE k hn β.property⟩, Subtype.ext ?_⟩
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        have h := Q_mulGen_B (n - 2) β.val; rw [show n - 2 + 1 = n - 1 by omega] at h
        change Q _ = _; rw [h, show Q β.val = α.val from congrArg Subtype.val hβ])

@[simp]
lemma opB2_mkHSub (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (α : PathE k (n - 2) p) (hα : Q α.val = 0) :
    opB2 k n hn p (mkHSub k α hα) =
      mkHSub k ⟨mulGen (.vert (n - 1)) (mulGen (.edge (n - 2)) α.val),
        mulB2_mem_PathE k hn α.property⟩
        (by
          have h := Q_mulGen_B (n - 2) α.val; rw [show n - 2 + 1 = n - 1 by omega] at h
          rw [h, hα, map_zero, map_zero]) := rfl

/-- Auxiliary operator `D_n ∘ I_{n-1} : HEss k (n - 2) p →ₗ[k] HEss k n (p + 2)` (`n ≥ 2`),
sending `[ω] ↦ [x_{n-1,n}^* x_{n-1}^* ω]`. -/
noncomputable def opD (n : ℕ) (hn : 2 ≤ n) (p : ℕ) :
    HEss k (n - 2) p →ₗ[k] HEss k n (p + 2) :=
  liftHSub k
    { toFun := fun α ↦ ⟨mulGen (.edge (n - 2)) (mulGen (.vert (n - 2)) α.val),
        mulD_mem_PathE k hn α.property⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [map_smul]) }
    (fun α hα ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Q_mulGen_D (n - 2) α.val, hα, map_zero, map_zero])
    (fun α _ hmem' ↦ by
      cases p with
      | zero => exact ⟨0, Subtype.ext (by simp [show α.val = 0 from congrArg Subtype.val hmem'])⟩
      | succ r =>
        obtain ⟨β, hβ⟩ := hmem'
        refine ⟨⟨mulGen (.edge (n - 2)) (mulGen (.vert (n - 2)) β.val),
            mulD_mem_PathE k hn β.property⟩, Subtype.ext ?_⟩
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        change Q _ = _
        rw [Q_mulGen_D (n - 2) β.val, show Q β.val = α.val from congrArg Subtype.val hβ])

@[simp]
lemma opD_mkHSub (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (α : PathE k (n - 2) p) (hα : Q α.val = 0) :
    opD k n hn p (mkHSub k α hα) =
      mkHSub k ⟨mulGen (.edge (n - 2)) (mulGen (.vert (n - 2)) α.val),
        mulD_mem_PathE k hn α.property⟩
        (by rw [Q_mulGen_D (n - 2) α.val, hα, map_zero, map_zero]) := rfl

/-- Combined operator `B_n : HEss (n - 1) p × HEss (n - 2) p →ₗ[k] HEss n (p + 2)`. -/
noncomputable def opBPair (n : ℕ) (hn : 2 ≤ n) (p : ℕ) :
    (HEss k (n - 1) p × HEss k (n - 2) p) →ₗ[k] HEss k n (p + 2) :=
  (opB1 k n hn p).coprod (opB2 k n hn p)

/-- Lemma 3.4(II) for `opBPair`: `opBPair` is injective (`n ≥ 2`). -/
theorem opBPair_injective (n : ℕ) (hn : 2 ≤ n) (p : ℕ) :
    Function.Injective (opBPair k n hn p) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨u₁, u₂⟩ h
  obtain ⟨⟨α₁, hα₁⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ u₁
  obtain ⟨⟨α₂, hα₂⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ u₂
  have hQ₁ : Q α₁.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hα₁)
  have hQ₂ : Q α₂.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hα₂)
  rw [LinearMap.mem_ker] at h
  change opB1 k n hn p (mkHSub k α₁ hQ₁) + opB2 k n hn p (mkHSub k α₂ hQ₂) = 0 at h
  rw [opB1_mkHSub, opB2_mkHSub, ← mkHSub_add] at h
  have hsum_eq : mkHSub k
      ⟨mulGen (.vert (n - 1)) (mulGen (.edge (n - 2)) (α₁.val + α₂.val)),
        by
          simpa [map_add] using Submodule.add_mem _
            (mulB1_mem_PathE k hn α₁.property) (mulB2_mem_PathE k hn α₂.property)⟩
      (by
        have hb := Q_mulGen_B (n - 2) (α₁.val + α₂.val)
        rw [show n - 2 + 1 = n - 1 by omega] at hb
        rw [hb, map_add, hQ₁, hQ₂, add_zero, map_zero, map_zero]) = 0 := by
    rw [← h]; exact mkHSub_congr k (by dsimp only [Submodule.coe_add]; simp only [map_add])
  rw [mkHSub_eq_zero_iff] at hsum_eq
  obtain ⟨ψ, hψ⟩ := hsum_eq
  have hlev : ∀ S, ψ.val S ≠ 0 → monoInPath n S := fun S hS ↦ (ψ.property S hS).1
  have hQψB : Q (derivGen (.edge (n - 2)) (derivGen (.vert (n - 1)) ψ.val)) = α₁.val + α₂.val := by
    let v := PathGen.vert (n - 1); let e := PathGen.edge (n - 2)
    have hne : v ≠ e := by simp [v, e]
    have hl := noGen_derivGen_inPath_pred hn hlev
    have hQ := Q_top_four_eq n hn (noGen v (noGen e ψ.val)) (derivGen v (noGen e ψ.val))
      (noGen v (derivGen e ψ.val)) (derivGen e (derivGen v ψ.val))
    have hsp := split_top_gen n hn ψ.val
    dsimp only at hQ hsp
    rw [← hsp, hψ] at hQ
    have hv_no : ∀ {γ : ExtAlg k}, (∀ S, γ S ≠ 0 → monoInPath (n - 1) S) → noGen v γ = γ :=
      fun h ↦ noGen_eq_self_of_not_inPath (by simp [v, PathGen.inPath]) h
    have he_no : ∀ {γ : ExtAlg k}, (∀ S, γ S ≠ 0 → monoInPath (n - 1) S) → noGen e γ = γ :=
      fun h ↦ noGen_eq_self_of_not_inPath (by simp [e, PathGen.inPath]; omega) h
    have hα_in : ∀ S, (α₁.val + α₂.val) S ≠ 0 → monoInPath (n - 1) S := fun S hS ↦ by
      by_cases h1 : α₁.val S = 0
      · exact monoInPath_mono (by omega) (α₂.property S (by simpa [h1] using hS)).1
      · exact (α₁.property S h1).1
    have hA_in : ∀ S, (-Q (derivGen v (noGen e ψ.val)) -
        mulGen (.vert (n - 2)) (noGen v (derivGen e ψ.val))) S ≠ 0 → monoInPath (n - 1) S := by
      intro S hS; by_cases h1 : (-Q (derivGen v (noGen e ψ.val))) S = 0
      · exact mulGen_preserves_inPath
          (show (PathGen.vert (n - 2)).inPath (n - 1) by dsimp [PathGen.inPath]; omega)
          hl.2.2.1 S (by simpa [h1] using hS)
      · exact Q_preserves_inPath hl.2.1 S (by simpa using h1)
    have hB_in : ∀ S, (Q (derivGen e (derivGen v ψ.val)) - (α₁.val + α₂.val)) S ≠ 0 →
        monoInPath (n - 1) S := fun S hS ↦ by
      by_cases h1 : Q (derivGen e (derivGen v ψ.val)) S = 0
      · exact hα_in S (fun hz ↦ hS (by rw [sub_apply, h1, hz, sub_zero]))
      · exact Q_preserves_inPath hl.2.2.2 S h1
    have hz : Q (noGen v (noGen e ψ.val)) +
        mulGen v (-Q (derivGen v (noGen e ψ.val)) -
          mulGen (.vert (n - 2)) (noGen v (derivGen e ψ.val))) +
        mulGen e (-Q (noGen v (derivGen e ψ.val))) +
        mulGen v (mulGen e (Q (derivGen e (derivGen v ψ.val)) - (α₁.val + α₂.val))) = 0 := by
      rw [map_sub, map_sub, map_sub, ← sub_eq_zero.mpr hQ.symm]
      dsimp only [v, e]; simp only [map_sub]; abel
    exact sub_eq_zero.mp ((top_four_eq_zero_iff hne
      (hv_no (Q_preserves_inPath hl.1)) (he_no (Q_preserves_inPath hl.1))
      (hv_no hA_in) (he_no hA_in)
      (hv_no fun S hS ↦ Q_preserves_inPath hl.2.2.1 S (by simpa using hS))
      (he_no fun S hS ↦ Q_preserves_inPath hl.2.2.1 S (by simpa using hS))
      (hv_no hB_in) (he_no hB_in)).mp hz).2.2.2
  have h1eq : Q (projSupp (Finset.range (n - 1))
      (derivGen (.edge (n - 2)) (derivGen (.vert (n - 1)) ψ.val))) = α₁.val := by
    rw [Q_projSupp, hQψB, map_add,
      show projSupp (Finset.range (n - 1)) α₁.val = α₁.val from
        (projPred_eq_self_iff _ _).mpr fun S hS ↦ (α₁.property S hS).2.1]
    have h0 : projSupp (Finset.range (n - 1)) α₂.val = 0 := by
      ext S; rw [projSupp, projPred_apply, zero_apply]
      split_ifs with hs
      · by_contra hne
        have := congrArg Finset.card ((α₂.property S hne).2.1.symm.trans hs)
        simp only [Finset.card_range] at this; omega
      · rfl
    rw [h0, add_zero]
  have h2eq : Q (projSupp (Finset.range (n - 2))
      (derivGen (.edge (n - 2)) (derivGen (.vert (n - 1)) ψ.val))) = α₂.val := by
    rw [Q_projSupp, hQψB, map_add,
      show projSupp (Finset.range (n - 2)) α₂.val = α₂.val from
        (projPred_eq_self_iff _ _).mpr fun S hS ↦ (α₂.property S hS).2.1]
    have h0 : projSupp (Finset.range (n - 2)) α₁.val = 0 := by
      ext S; rw [projSupp, projPred_apply, zero_apply]
      split_ifs with hs
      · by_contra hne
        have := congrArg Finset.card ((α₁.property S hne).2.1.symm.trans hs)
        simp only [Finset.card_range] at this; omega
      · rfl
    rw [h0, zero_add]
  have hlB := (noGen_derivGen_inPath_pred hn hlev).2.2.2
  apply Prod.ext
  · change mkHSub k α₁ hQ₁ = 0; rw [mkHSub_eq_zero_iff]
    cases p with
    | zero =>
      ext T; by_cases hT : T.card = 0
      · rw [← h1eq]; exact Q_apply_card_zero _ hT
      · by_contra hne; exact hT (α₁.property T hne).2.2
    | succ r =>
      refine ⟨⟨projDeg r (projSupp (Finset.range (n - 1))
          (derivGen (.edge (n - 2)) (derivGen (.vert (n - 1)) ψ.val))), fun T hT ↦ ?_⟩, ?_⟩
      · rw [projDeg, projPred_apply] at hT
        split_ifs at hT with hd
        · rw [projSupp, projPred_apply] at hT
          split_ifs at hT with hs
          · exact ⟨hlB T hT, hs, hd⟩
          · exact (hT rfl).elim
        · exact (hT rfl).elim
      · rw [Q_projDeg, h1eq]
        exact (projPred_eq_self_iff _ _).mpr fun S hS ↦ (α₁.property S hS).2.2
  · change mkHSub k α₂ hQ₂ = 0; rw [mkHSub_eq_zero_iff]
    cases p with
    | zero =>
      ext T; by_cases hT : T.card = 0
      · rw [← h2eq]; exact Q_apply_card_zero _ hT
      · by_contra hne; exact hT (α₂.property T hne).2.2
    | succ r =>
      refine ⟨⟨projDeg r (projSupp (Finset.range (n - 2))
          (derivGen (.edge (n - 2)) (derivGen (.vert (n - 1)) ψ.val))), fun T hT ↦ ?_⟩, ?_⟩
      · rw [projDeg, projPred_apply] at hT
        split_ifs at hT with hd
        · rw [projSupp, projPred_apply] at hT
          split_ifs at hT with hs
          · exact ⟨inPath_pred_two_of_supp hn (hlB T hT) hs, hs, hd⟩
          · exact (hT rfl).elim
        · exact (hT rfl).elim
      · rw [Q_projDeg, h2eq]
        exact (projPred_eq_self_iff _ _).mpr fun S hS ↦ (α₂.property S hS).2.2

/-- Massey pairs for `C_n` acting on `KEss (n - 1) p` (`n ≥ 2`). -/
noncomputable def MasseyPair1 (n : ℕ) (_hn : 2 ≤ n) (p : ℕ) :
    Submodule k (PathE k (n - 1) p × PathE k (n - 1) p) where
  carrier := { pair | Q pair.1.val = 0 ∧
    mulGen (.vert (n - 2)) pair.1.val = -Q pair.2.val }
  zero_mem' := ⟨map_zero _, by simp⟩
  add_mem' := fun ⟨h1, h2⟩ ⟨g1, g2⟩ ↦
    ⟨by change Q (_ + _) = 0; rw [map_add, h1, g1, add_zero],
     by change mulGen _ (_ + _) = -Q (_ + _); rw [map_add, h2, g2, map_add, neg_add]⟩
  smul_mem' := fun r _ ⟨h1, h2⟩ ↦
    ⟨by change Q (r • _) = 0; rw [map_smul, h1, smul_zero],
     by change mulGen _ (r • _) = -Q (r • _); rw [map_smul, h2, map_smul, smul_neg]⟩

/-- Massey pairs for `C_n` acting on `KEssTilde (n - 2) p` (`n ≥ 2`). -/
noncomputable def MasseyPair2 (n : ℕ) (_hn : 2 ≤ n) (p : ℕ) :
    Submodule k (PathE k (n - 2) p × PathE k (n - 1) p) where
  carrier := { pair | Q pair.1.val = 0 ∧
    mulGen (.vert (n - 2)) pair.1.val = -Q pair.2.val }
  zero_mem' := ⟨map_zero _, by simp⟩
  add_mem' := fun ⟨h1, h2⟩ ⟨g1, g2⟩ ↦
    ⟨by change Q (_ + _) = 0; rw [map_add, h1, g1, add_zero],
     by change mulGen _ (_ + _) = -Q (_ + _); rw [map_add, h2, g2, map_add, neg_add]⟩
  smul_mem' := fun r _ ⟨h1, h2⟩ ↦
    ⟨by change Q (r • _) = 0; rw [map_smul, h1, smul_zero],
     by change mulGen _ (r • _) = -Q (r • _); rw [map_smul, h2, map_smul, smul_neg]⟩

/-- Projection `MasseyPair1 →ₗ[k] KEss (n - 1) p`. -/
noncomputable def masseyProj1 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) :
    MasseyPair1 k n hn p →ₗ[k] KEss k (n - 1) (by omega) p where
  toFun pair := ⟨mkHSub k pair.val.1 pair.property.1, by
    rw [KEss, LinearMap.mem_ker, mulTopVert_mkHSub, mkHSub_eq_zero_iff]
    refine ⟨-pair.val.2, ?_⟩
    dsimp only
    rw [show n - 1 - 1 = n - 2 by omega, show Q (-pair.val.2).val = -Q pair.val.2.val from
      map_neg _ _, pair.property.2]⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

lemma masseyProj1_surjective (n : ℕ) (hn : 2 ≤ n) (p : ℕ) :
    Function.Surjective (masseyProj1 k n hn p) := by
  rintro ⟨u, hu⟩
  obtain ⟨⟨ω, hω⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  have hQω : Q ω.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hω)
  rw [KEss, LinearMap.mem_ker] at hu
  change mulTopVert k (n - 1) (by omega) p (mkHSub k ω hQω) = 0 at hu
  rw [mulTopVert_mkHSub, mkHSub_eq_zero_iff] at hu
  obtain ⟨η, hη⟩ := hu
  refine ⟨⟨(ω, -η), hQω, by
    change mulGen _ ω.val = -Q (-η.val); rw [map_neg, neg_neg]; exact hη.symm⟩, ?_⟩
  apply Subtype.ext; simp [masseyProj1]; rfl

/-- Projection `MasseyPair2 →ₗ[k] KEssTilde (n - 2) p`. -/
noncomputable def masseyProj2 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) :
    MasseyPair2 k n hn p →ₗ[k] KEssTilde k (n - 2) p where
  toFun pair := ⟨mkHSub k pair.val.1 pair.property.1, by
    have he : n - 2 + 1 = n - 1 := by omega
    rw [KEssTilde, LinearMap.mem_ker, opA_mkHSub, mkHSub_eq_zero_iff]
    refine ⟨⟨-pair.val.2.val, show -pair.val.2.val ∈ PathE k (n - 2 + 1) p by
        rw [he]; exact Submodule.neg_mem _ pair.val.2.property⟩, ?_⟩
    dsimp only
    rw [map_neg]
    have h2 : mulGen (.vert (n - 2)) pair.val.1.val = -Q pair.val.2.val := pair.property.2
    rw [← h2]; simp only [Nat.add_sub_cancel]⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

lemma masseyProj2_surjective (n : ℕ) (hn : 2 ≤ n) (p : ℕ) :
    Function.Surjective (masseyProj2 k n hn p) := by
  rintro ⟨u, hu⟩
  obtain ⟨⟨ω, hω⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  have hQω : Q ω.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hω)
  have he : n - 2 + 1 = n - 1 := by omega
  rw [KEssTilde, LinearMap.mem_ker] at hu
  change opA k (n - 2 + 1) (Nat.succ_pos (n - 2)) p (mkHSub k ω hQω) = 0 at hu
  rw [opA_mkHSub, mkHSub_eq_zero_iff] at hu
  obtain ⟨η, hη⟩ := hu
  refine ⟨⟨(ω, ⟨-η.val, show -η.val ∈ PathE k (n - 1) p by
      rw [← he]; exact Submodule.neg_mem _ η.property⟩), hQω, ?_⟩, ?_⟩
  · dsimp only; rw [map_neg, neg_neg]
    simpa [Nat.add_sub_cancel] using hη.symm
  · apply Subtype.ext; simp [masseyProj2]; rfl

/-- Cocycle condition for the triple Massey operator `(ω, η) ↦ [x_n^* η + x_{n-1,n}^* ω]`. -/
lemma massey_cocycle {n : ℕ} (hn : 2 ≤ n) {ω η : ExtAlg k}
    (hQω : Q ω = 0) (hη : mulGen (.vert (n - 2)) ω = -Q η) :
    Q (mulGen (.vert (n - 1)) η + mulGen (.edge (n - 2)) ω) = 0 := by
  have h := Q_mulGen_edge_eq (n - 2) ω
  rw [show n - 2 + 1 = n - 1 by omega, hQω, map_zero, sub_zero] at h
  rw [map_add, Q_mulGen_vert, h, hη, map_neg, neg_neg, neg_add_cancel]

/-- Triple Massey operator `C_n : KEss (n - 1) p →ₗ[k] HEss k n (p + 1)` (`n ≥ 2`). -/
noncomputable def opC1 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) :
    KEss k (n - 1) (by omega) p →ₗ[k] HEss k n (p + 1) :=
  let sec := Classical.choose
    (LinearMap.exists_rightInverse_of_surjective (masseyProj1 k n hn p)
      (LinearMap.range_eq_top.mpr (masseyProj1_surjective k n hn p)))
  { toFun := fun u ↦
      let pair := sec u
      mkHSub k ⟨mulGen (.vert (n - 1)) pair.val.2.val + mulGen (.edge (n - 2)) pair.val.1.val,
        Submodule.add_mem _ (mulVert_mem_PathE k (by omega) pair.val.2.property)
          (mulEdge1_mem_PathE k hn pair.val.1.property)⟩
        (massey_cocycle k hn pair.property.1 pair.property.2)
    map_add' := fun u₁ u₂ ↦ by
      rw [← mkHSub_add]
      exact mkHSub_congr k (by
        rw [map_add]
        dsimp only [Submodule.coe_add]
        simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, map_add]; abel)
    map_smul' := fun r u ↦ by
      dsimp only [RingHom.id_apply]
      rw [← mkHSub_smul]
      exact mkHSub_congr k (by
        rw [map_smul]
        dsimp only [SetLike.val_smul]
        simp only [SetLike.val_smul, Prod.smul_fst, Prod.smul_snd, map_smul, smul_add]) }

lemma opC1_spec {n p : ℕ} (hn : 2 ≤ n) (u : KEss k (n - 1) (by omega) p) :
    ∃ (ω η : PathE k (n - 1) p) (hQω : Q ω.val = 0)
      (hη : mulGen (.vert (n - 2)) ω.val = -Q η.val),
      u.val = mkHSub k ω hQω ∧
      opC1 k n hn p u =
        mkHSub k ⟨mulGen (.vert (n - 1)) η.val + mulGen (.edge (n - 2)) ω.val,
          Submodule.add_mem _ (mulVert_mem_PathE k (by omega) η.property)
            (mulEdge1_mem_PathE k hn ω.property)⟩ (massey_cocycle k hn hQω hη) := by
  let sec := Classical.choose
    (LinearMap.exists_rightInverse_of_surjective (masseyProj1 k n hn p)
      (LinearMap.range_eq_top.mpr (masseyProj1_surjective k n hn p)))
  have hsec := Classical.choose_spec
    (LinearMap.exists_rightInverse_of_surjective (masseyProj1 k n hn p)
      (LinearMap.range_eq_top.mpr (masseyProj1_surjective k n hn p)))
  refine ⟨(sec u).val.1, (sec u).val.2, (sec u).property.1, (sec u).property.2, ?_, rfl⟩
  have h := congrArg Subtype.val (LinearMap.congr_fun hsec u)
  simpa [masseyProj1, sec] using h.symm

/-- Triple Massey operator `C_n : KEssTilde (n - 2) p →ₗ[k] HEss k n (p + 1)` (`n ≥ 2`). -/
noncomputable def opC2 (n : ℕ) (hn : 2 ≤ n) (p : ℕ) :
    KEssTilde k (n - 2) p →ₗ[k] HEss k n (p + 1) :=
  let sec := Classical.choose
    (LinearMap.exists_rightInverse_of_surjective (masseyProj2 k n hn p)
      (LinearMap.range_eq_top.mpr (masseyProj2_surjective k n hn p)))
  { toFun := fun u ↦
      let pair := sec u
      mkHSub k ⟨mulGen (.vert (n - 1)) pair.val.2.val + mulGen (.edge (n - 2)) pair.val.1.val,
        Submodule.add_mem _ (mulVert_mem_PathE k (by omega) pair.val.2.property)
          (mulEdge2_mem_PathE k hn pair.val.1.property)⟩
        (massey_cocycle k hn pair.property.1 pair.property.2)
    map_add' := fun u₁ u₂ ↦ by
      rw [← mkHSub_add]
      exact mkHSub_congr k (by
        rw [map_add]
        dsimp only [Submodule.coe_add]
        simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, map_add]; abel)
    map_smul' := fun r u ↦ by
      dsimp only [RingHom.id_apply]
      rw [← mkHSub_smul]
      exact mkHSub_congr k (by
        rw [map_smul]
        dsimp only [SetLike.val_smul]
        simp only [SetLike.val_smul, Prod.smul_fst, Prod.smul_snd, map_smul, smul_add]) }

lemma opC2_spec {n p : ℕ} (hn : 2 ≤ n) (u : KEssTilde k (n - 2) p) :
    ∃ (ω : PathE k (n - 2) p) (η : PathE k (n - 1) p) (hQω : Q ω.val = 0)
      (hη : mulGen (.vert (n - 2)) ω.val = -Q η.val),
      u.val = mkHSub k ω hQω ∧
      opC2 k n hn p u =
        mkHSub k ⟨mulGen (.vert (n - 1)) η.val + mulGen (.edge (n - 2)) ω.val,
          Submodule.add_mem _ (mulVert_mem_PathE k (by omega) η.property)
            (mulEdge2_mem_PathE k hn ω.property)⟩ (massey_cocycle k hn hQω hη) := by
  let sec := Classical.choose
    (LinearMap.exists_rightInverse_of_surjective (masseyProj2 k n hn p)
      (LinearMap.range_eq_top.mpr (masseyProj2_surjective k n hn p)))
  have hsec := Classical.choose_spec
    (LinearMap.exists_rightInverse_of_surjective (masseyProj2 k n hn p)
      (LinearMap.range_eq_top.mpr (masseyProj2_surjective k n hn p)))
  refine ⟨(sec u).val.1, (sec u).val.2, (sec u).property.1, (sec u).property.2, ?_, rfl⟩
  have h := congrArg Subtype.val (LinearMap.congr_fun hsec u)
  simpa [masseyProj2, sec] using h.symm

/-- Combined Massey operator `C_n : KEss (n - 1) p × KEssTilde (n - 2) p →ₗ[k] HEss k n (p + 1)`. -/
noncomputable def opCPair (n : ℕ) (hn : 2 ≤ n) (p : ℕ) :
    (KEss k (n - 1) (by omega) p × KEssTilde k (n - 2) p) →ₗ[k] HEss k n (p + 1) :=
  (opC1 k n hn p).coprod (opC2 k n hn p)

end DaniMainkar.PathGraphs
