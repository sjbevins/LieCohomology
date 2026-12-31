/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Abstract deleted-vertex exact sequence (Aldi–Bevins 2024, Lemma 13)

Formalizes the abstract algebraic machinery of Aldi–Bevins (2024), Lemma 13:
given a `ℕ`-graded `k`-vector space `C` with anti-commuting differentials `d, Δ`,
a square-zero contracting homotopy `θ` with `θ ∘ Δ + Δ ∘ θ = id`, we define the deleted
subcomplex `(D, D_diff)` where `D n = range (θ n ∘ Δ n)` and prove:

1. **Lemma 13(1)** (over every field `k`): the long exact sequence in cohomology
   `H^{n-1}(D) →[δ] H^{n-1}(D) →[Δ] H^n(C) →[P] H^n(D) →[δ] H^n(D)`
   with connecting homomorphism `δ = θ ∘ d`, plus `H^0(C) ≃ₗ[k] ker δ₀` and
   `moduleFinite_totalCohom_of_deleted`.
2. **Lemma 13(2)** (over `[CharZero k]`): if `Δ = d ∘ φ - φ ∘ d` for a degree-0 endomorphism `φ`
   commuting with `θ` and `Δ`, then `ker (δ^N) ≤ range δ` for every `N : ℕ`.
   When `H^n(D)` is locally annihilated by powers of `δ`, `δ` is surjective and
   `H^n(C) ≃ₗ[k] ker δ_n`.
3. **Polynomial-derivative kernel isomorphism** (`kerPolyDerivAddEquiv`): for any nilpotent
   `T : U →ₗ[k] U` over `[CharZero k]`, the kernel of `p ↦ T(p_m) + (m+1) p_{m+1}` on `ℕ →₀ U`
   is canonically isomorphic to `U` via evaluation at `0`.
-/

@[expose] public section

universe u v

namespace Hypergraph

/-- Abstract data for Aldi–Bevins (2024), Lemma 13(1): a `ℕ`-graded `k`-module `C` with
anti-commuting differentials `d, Δ` and a square-zero contraction `θ` for `Δ`. -/
structure GradedDeletedData (k : Type u) [Field k] where
  /-- Degree-`n` cochain space. -/
  C : ℕ → Type v
  /-- Additive commutative group structure on `C n`. -/
  [instAdd : ∀ n, AddCommGroup (C n)]
  /-- `k`-module structure on `C n`. -/
  [instMod : ∀ n, Module k (C n)]
  /-- Primary differential `d : C n →ₗ[k] C (n + 1)`. -/
  d : ∀ n, C n →ₗ[k] C (n + 1)
  /-- Secondary differential `Δ : C n →ₗ[k] C (n + 1)`. -/
  Δ : ∀ n, C n →ₗ[k] C (n + 1)
  /-- Contracting homotopy `θ : C (n + 1) →ₗ[k] C n`. -/
  θ : ∀ n, C (n + 1) →ₗ[k] C n
  /-- `d² = 0`. -/
  dCompD : ∀ n, (d (n + 1)).comp (d n) = 0
  /-- `Δ² = 0`. -/
  ΔCompΔ : ∀ n, (Δ (n + 1)).comp (Δ n) = 0
  /-- `d ∘ Δ + Δ ∘ d = 0`. -/
  dCompΔ : ∀ n, (d (n + 1)).comp (Δ n) + (Δ (n + 1)).comp (d n) = 0
  /-- `θ₀ ∘ Δ₀ = id`. -/
  θΔZero : (θ 0).comp (Δ 0) = LinearMap.id
  /-- `θ_{n+1} ∘ Δ_{n+1} + Δ_n ∘ θ_n = id`. -/
  θΔSucc : ∀ n, (θ (n + 1)).comp (Δ (n + 1)) + (Δ n).comp (θ n) = LinearMap.id
  /-- `θ_n ∘ θ_{n+1} = 0`. -/
  θCompθ : ∀ n, (θ n).comp (θ (n + 1)) = 0

attribute [instance] GradedDeletedData.instAdd GradedDeletedData.instMod

namespace GradedDeletedData

variable {k : Type u} [Field k] (S : GradedDeletedData.{u, v} k)

/-- The projection `P n = θ n ∘ Δ n : C n →ₗ[k] C n` onto the deleted subcomplex. -/
def proj (n : ℕ) : S.C n →ₗ[k] S.C n := (S.θ n).comp (S.Δ n)

/-- Degree-`n` deleted subcomplex `D n = range (proj n) ≤ C n`. -/
def deletedSub (n : ℕ) : Submodule k (S.C n) := LinearMap.range (S.proj n)

/-- `d ∘ d = 0`, pointwise. -/
lemma d_d {n : ℕ} (x : S.C n) : S.d (n + 1) (S.d n x) = 0 :=
  LinearMap.congr_fun (S.dCompD n) x

/-- `Δ ∘ Δ = 0`, pointwise. -/
lemma Δ_Δ {n : ℕ} (x : S.C n) : S.Δ (n + 1) (S.Δ n x) = 0 :=
  LinearMap.congr_fun (S.ΔCompΔ n) x

/-- `d` and `Δ` anticommute: `d (Δ x) = -Δ (d x)`. -/
lemma d_Δ {n : ℕ} (x : S.C n) : S.d (n + 1) (S.Δ n x) = -(S.Δ (n + 1) (S.d n x)) :=
  eq_neg_of_add_eq_zero_left (LinearMap.congr_fun (S.dCompΔ n) x)

/-- In degree `0`, `θ` is a left inverse of `Δ`. -/
lemma θ_Δ_zero {x : S.C 0} : S.θ 0 (S.Δ 0 x) = x :=
  LinearMap.congr_fun S.θΔZero x

/-- Homotopy identity `θ (Δ x) + Δ (θ x) = x` in positive degree. -/
lemma θ_Δ_add_Δ_θ {n : ℕ} (x : S.C (n + 1)) :
    S.θ (n + 1) (S.Δ (n + 1) x) + S.Δ n (S.θ n x) = x :=
  LinearMap.congr_fun (S.θΔSucc n) x

/-- `θ ∘ θ = 0`, pointwise. -/
lemma θ_θ {n : ℕ} (x : S.C (n + 2)) : S.θ n (S.θ (n + 1) x) = 0 :=
  LinearMap.congr_fun (S.θCompθ n) x

/-- In degree `0` the projection `P = θ ∘ Δ` is the identity. -/
lemma proj_zero_eq_id (x : S.C 0) : S.proj 0 x = x := S.θ_Δ_zero

/-- Decomposition `x = P x + Δ (θ x)` in positive degree. -/
lemma proj_add_Δ_θ {n : ℕ} (x : S.C (n + 1)) : S.proj (n + 1) x + S.Δ n (S.θ n x) = x :=
  S.θ_Δ_add_Δ_θ x

/-- `Δ ∘ P = Δ`. -/
lemma Δ_proj {n : ℕ} (x : S.C n) : S.Δ n (S.proj n x) = S.Δ n x := by
  have h := S.θ_Δ_add_Δ_θ (S.Δ n x)
  rw [S.Δ_Δ x, map_zero, zero_add] at h
  exact h

/-- `P ∘ Δ = 0`. -/
lemma proj_Δ {n : ℕ} (x : S.C n) : S.proj (n + 1) (S.Δ n x) = 0 := by
  unfold proj; simp [S.Δ_Δ x]

/-- `P` is idempotent. -/
lemma proj_proj {n : ℕ} (x : S.C n) : S.proj n (S.proj n x) = S.proj n x := by
  change S.θ n (S.Δ n (S.proj n x)) = S.θ n (S.Δ n x)
  rw [S.Δ_proj]

/-- `x` lies in the deleted subcomplex iff it is fixed by `P`. -/
lemma mem_deletedSub_iff_proj_eq {n : ℕ} {x : S.C n} :
    x ∈ S.deletedSub n ↔ S.proj n x = x := by
  constructor
  · rintro ⟨y, rfl⟩; exact S.proj_proj y
  · intro h; exact ⟨x, h⟩

/-- `θ ∘ P = 0` in positive degree. -/
lemma θ_proj_eq_zero {n : ℕ} (x : S.C (n + 1)) : S.θ n (S.proj (n + 1) x) = 0 :=
  S.θ_θ (S.Δ (n + 1) x)

/-- In positive degree, the deleted subcomplex is the kernel of `θ`. -/
lemma mem_deletedSub_succ_iff_θ_eq_zero {n : ℕ} {x : S.C (n + 1)} :
    x ∈ S.deletedSub (n + 1) ↔ S.θ n x = 0 := by
  rw [S.mem_deletedSub_iff_proj_eq]
  constructor
  · intro h; rw [← h]; exact S.θ_proj_eq_zero x
  · intro h; have := S.proj_add_Δ_θ x; rwa [h, map_zero, add_zero] at this

/-- The image of `θ` lies in the deleted subcomplex. -/
lemma θ_mem_deletedSub {n : ℕ} (x : S.C (n + 1)) : S.θ n x ∈ S.deletedSub n := by
  cases n with
  | zero => exact ⟨S.θ 0 x, S.proj_zero_eq_id _⟩
  | succ m => exact S.mem_deletedSub_succ_iff_θ_eq_zero.mpr (S.θ_θ x)

/-- `P ∘ d ∘ Δ = 0`. -/
lemma proj_d_Δ {n : ℕ} (x : S.C n) : S.proj (n + 2) (S.d (n + 1) (S.Δ n x)) = 0 := by
  rw [S.d_Δ x, map_neg, S.proj_Δ, neg_zero]

/-- `P ∘ d ∘ P = P ∘ d`. -/
lemma proj_d_proj {n : ℕ} (x : S.C n) :
    S.proj (n + 1) (S.d n (S.proj n x)) = S.proj (n + 1) (S.d n x) := by
  cases n with
  | zero => rw [S.proj_zero_eq_id]
  | succ m =>
    have hx := S.proj_add_Δ_θ x
    have h := congrArg (fun z ↦ S.proj (m + 2) (S.d (m + 1) z)) hx
    simpa [map_add, S.proj_d_Δ] using h

/-- Differential `D = P ∘ d : deletedSub n →ₗ[k] deletedSub (n + 1)`. -/
def deletedDiff (n : ℕ) : S.deletedSub n →ₗ[k] S.deletedSub (n + 1) where
  toFun x := ⟨S.proj (n + 1) (S.d n x.val), ⟨S.d n x.val, rfl⟩⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' c x := Subtype.ext (by simp)

/-- `D² = 0` on the deleted subcomplex. -/
lemma deletedDiff_sq (n : ℕ) (x : S.deletedSub n) :
    S.deletedDiff (n + 1) (S.deletedDiff n x) = 0 := by
  apply Subtype.ext
  change S.proj (n + 2) (S.d (n + 1) (S.proj (n + 1) (S.d n x.val))) = 0
  rw [S.proj_d_proj, S.d_d, map_zero]

/-- The connecting map `δ = θ ∘ d : deletedSub n →ₗ[k] deletedSub n`. -/
def connectingMap (n : ℕ) : S.deletedSub n →ₗ[k] S.deletedSub n where
  toFun x := ⟨S.θ n (S.d n x.val), S.θ_mem_deletedSub (S.d n x.val)⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' c x := Subtype.ext (by simp)

/-- `d x = (D x).val + Δ (δ x).val` for every `x ∈ deletedSub n`. -/
lemma d_eq_deletedDiff_add_Δ_connecting {n : ℕ} (x : S.deletedSub n) :
    S.d n x.val = (S.deletedDiff n x).val + S.Δ n (S.connectingMap n x).val :=
  (S.proj_add_Δ_θ (S.d n x.val)).symm

/-- `D ∘ δ = δ ∘ D` on the deleted subcomplex. -/
lemma deletedDiff_comp_connectingMap (n : ℕ) (x : S.deletedSub n) :
    S.deletedDiff n (S.connectingMap n x) = S.connectingMap (n + 1) (S.deletedDiff n x) := by
  apply Subtype.ext
  have h := congrArg (S.d (n + 1)) (S.d_eq_deletedDiff_add_Δ_connecting x)
  rw [S.d_d, map_add, S.d_Δ] at h
  have h2 : S.d (n + 1) (S.deletedDiff n x).val =
      S.Δ (n + 1) (S.d n (S.connectingMap n x).val) :=
    eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h.symm)
  exact congrArg (S.θ (n + 1)) h2.symm

/-- Cocycles `Z^n(C, d) = ker (d n)`. -/
def totalCocycles (n : ℕ) : Submodule k (S.C n) := LinearMap.ker (S.d n)

/-- Coboundaries `B^n(C, d) ≤ Z^n(C, d)`. -/
def totalCoboundaries : ∀ n, Submodule k (S.C n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (S.d n)

/-- Coboundaries are cocycles: `B^n(C) ≤ Z^n(C)`. -/
lemma totalCoboundaries_le_totalCocycles :
    ∀ n, S.totalCoboundaries n ≤ S.totalCocycles n
  | 0 => bot_le
  | n + 1 => by rintro _ ⟨x, rfl⟩; exact S.d_d x

/-- Total cohomology `H^n(C, d) = Z^n(C) / B^n(C)`. -/
abbrev TotalCohom (n : ℕ) : Type v :=
  S.totalCocycles n ⧸ (S.totalCoboundaries n).comap (S.totalCocycles n).subtype

/-- Deleted cocycles `Z^n(D, D_diff) = ker (deletedDiff n)`. -/
def deletedCocycles (n : ℕ) : Submodule k (S.deletedSub n) := LinearMap.ker (S.deletedDiff n)

/-- Deleted coboundaries `B^n(D, D_diff) ≤ Z^n(D, D_diff)`. -/
def deletedCoboundaries : ∀ n, Submodule k (S.deletedSub n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (S.deletedDiff n)

/-- Coboundaries are cocycles: `B^n(D) ≤ Z^n(D)`. -/
lemma deletedCoboundaries_le_deletedCocycles :
    ∀ n, S.deletedCoboundaries n ≤ S.deletedCocycles n
  | 0 => bot_le
  | n + 1 => by rintro _ ⟨x, rfl⟩; exact S.deletedDiff_sq n x

/-- Deleted cohomology `H^n(D, D_diff) = Z^n(D) / B^n(D)`. -/
abbrev DeletedCohom (n : ℕ) : Type v :=
  S.deletedCocycles n ⧸ (S.deletedCoboundaries n).comap (S.deletedCocycles n).subtype

/-- Induced projection `P_* : H^n(C) →ₗ[k] H^n(D)`. -/
def projCohom (n : ℕ) : S.TotalCohom n →ₗ[k] S.DeletedCohom n :=
  Submodule.mapQ _ _
    { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨S.proj n x, ⟨x, rfl⟩⟩, Subtype.ext <| by
        change S.proj (n + 1) (S.d n (S.proj n x)) = 0
        rw [S.proj_d_proj, show S.d n x = 0 from hx, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (by simp))
      map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext (by simp)) }
    (by
      intro ⟨x, hx⟩ hxB
      cases n with
      | zero =>
        refine Subtype.ext ?_
        change S.proj 0 x = 0
        rw [show x = 0 from hxB, map_zero]
      | succ m =>
        obtain ⟨u, rfl⟩ := hxB
        refine ⟨⟨S.proj m u, ⟨u, rfl⟩⟩, Subtype.ext ?_⟩
        change S.proj (m + 1) (S.d m (S.proj m u)) = S.proj (m + 1) (S.d m u)
        exact S.proj_d_proj u)

/-- Induced map `Δ_* : H^n(D) →ₗ[k] H^{n+1}(C)`. -/
def mulCohom (n : ℕ) : S.DeletedCohom n →ₗ[k] S.TotalCohom (n + 1) :=
  Submodule.mapQ _ _
    { toFun := fun ⟨x, hx⟩ ↦ ⟨S.Δ n x.val, by
        change S.d (n + 1) (S.Δ n x.val) = 0
        rw [S.d_Δ, S.d_eq_deletedDiff_add_Δ_connecting x, show S.deletedDiff n x = 0 from hx]
        simp [S.Δ_Δ]⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
    (by
      intro ⟨x, hx⟩ hxB
      cases n with
      | zero =>
        change S.Δ 0 x.val ∈ LinearMap.range (S.d 0)
        rw [show x = 0 from hxB]; exact ⟨0, by simp⟩
      | succ m =>
        obtain ⟨u, rfl⟩ := hxB
        refine ⟨-(S.Δ m u.val), ?_⟩
        change S.d (m + 1) (-(S.Δ m u.val)) = S.Δ (m + 1) (S.deletedDiff m u).val
        rw [map_neg, S.d_Δ, neg_neg, S.d_eq_deletedDiff_add_Δ_connecting u, map_add, S.Δ_Δ,
          add_zero])

/-- Induced connecting homomorphism `δ_* : H^n(D) →ₗ[k] H^n(D)`. -/
def connectingCohom (n : ℕ) : S.DeletedCohom n →ₗ[k] S.DeletedCohom n :=
  Submodule.mapQ _ _
    { toFun := fun ⟨x, hx⟩ ↦ ⟨S.connectingMap n x, by
        change S.deletedDiff n (S.connectingMap n x) = 0
        rw [S.deletedDiff_comp_connectingMap, show S.deletedDiff n x = 0 from hx, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
    (by
      intro ⟨x, hx⟩ hxB
      cases n with
      | zero =>
        change S.connectingMap 0 x = 0
        rw [show x = 0 from hxB, map_zero]
      | succ m =>
        obtain ⟨u, rfl⟩ := hxB
        exact ⟨S.connectingMap m u, S.deletedDiff_comp_connectingMap m u⟩)

/-- Exactness at `H^0(C)`: `P_* : H^0(C) →ₗ[k] H^0(D)` is injective. -/
lemma exact_at_C_zero : LinearMap.ker (S.projCohom 0) = ⊥ := by
  ext z; refine Submodule.Quotient.induction_on _ z fun ⟨x, hx⟩ ↦ ?_
  simp only [LinearMap.mem_ker, Submodule.mem_bot]
  constructor
  · intro h
    have h0 : S.proj 0 x = 0 := by
      have := (Submodule.Quotient.mk_eq_zero _).mp h
      exact congrArg Subtype.val this
    rw [S.proj_zero_eq_id] at h0
    exact (Submodule.Quotient.mk_eq_zero _).mpr h0
  · intro h; rw [h, map_zero]

/-- Exactness at `H^{n+1}(C)`: `ker P_* = range Δ_*`. -/
lemma exact_at_C_succ (n : ℕ) :
    LinearMap.ker (S.projCohom (n + 1)) = LinearMap.range (S.mulCohom n) := by
  ext z; refine Submodule.Quotient.induction_on _ z fun ⟨x, hx⟩ ↦ ?_
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
    have hpu : S.proj (n + 1) (S.d n u.val) = S.proj (n + 1) x := by
      simpa [deletedDiff, S.proj_d_proj] using congrArg Subtype.val hu
    let y := x - S.d n u.val
    have hpy : S.proj (n + 1) y = 0 := by simp [y, hpu]
    have hy_eq : y = S.Δ n (S.θ n y) := by
      have := S.proj_add_Δ_θ y; rw [hpy, zero_add] at this; exact this.symm
    have hdy : S.d (n + 1) y = 0 := by
      simp [y, show S.d (n + 1) x = 0 from hx, S.d_d]
    have hw_cocyc : S.deletedDiff n ⟨S.θ n y, S.θ_mem_deletedSub y⟩ = 0 := by
      apply Subtype.ext
      change S.proj (n + 1) (S.d n (S.θ n y)) = 0
      have h1 : S.Δ (n + 1) (S.d n (S.θ n y)) = 0 := by
        have hdd : S.d (n + 1) (S.Δ n (S.θ n y)) = 0 := hy_eq ▸ hdy
        rw [S.d_Δ] at hdd
        exact neg_eq_zero.mp hdd
      have := congrArg (S.θ (n + 1)) h1
      simpa [proj] using this
    refine ⟨Submodule.Quotient.mk ⟨⟨S.θ n y, S.θ_mem_deletedSub y⟩, hw_cocyc⟩, ?_⟩
    rw [mulCohom, Submodule.mapQ_apply, eq_comm, Submodule.Quotient.eq]
    refine ⟨u, ?_⟩
    have hy_sub : S.d n u.val = x - S.Δ n (S.θ n y) := by
      rw [← hy_eq]; dsimp only [y]; abel
    exact hy_sub
  · rintro ⟨w, hEq⟩
    rw [← hEq]
    refine Submodule.Quotient.induction_on _ w fun ⟨u, hu⟩ ↦ ?_
    rw [mulCohom, projCohom, Submodule.mapQ_apply, Submodule.mapQ_apply]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨0, Subtype.ext (by simp [S.proj_Δ])⟩

/-- Exactness at `H^n(D)` after `P_*`: `ker δ_* = range P_*`. -/
lemma exact_at_D_after_P (n : ℕ) :
    LinearMap.ker (S.connectingCohom n) = LinearMap.range (S.projCohom n) := by
  ext w; refine Submodule.Quotient.induction_on _ w fun ⟨x, hx⟩ ↦ ?_
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h
    cases n with
    | zero =>
      have hδ : S.connectingMap 0 x = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mp h
      have hdx : S.d 0 x.val = 0 := by
        rw [S.d_eq_deletedDiff_add_Δ_connecting x, show S.deletedDiff 0 x = 0 from hx, hδ]
        simp
      refine ⟨Submodule.Quotient.mk ⟨x.val, hdx⟩, ?_⟩
      rw [projCohom, Submodule.mapQ_apply, Submodule.Quotient.eq]
      exact (show S.proj 0 x.val = x.val from S.proj_zero_eq_id x.val) |> fun hp ↦ by
        simp [hp]
    | succ m =>
      obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
      let z := x.val + S.Δ m u.val
      have hdz : S.d (m + 1) z = 0 := by
        rw [map_add, S.d_eq_deletedDiff_add_Δ_connecting x,
          show S.deletedDiff (m + 1) x = 0 from hx, S.d_Δ,
          S.d_eq_deletedDiff_add_Δ_connecting u, map_add, S.Δ_Δ, add_zero]
        have hu' : (S.deletedDiff m u).val = (S.connectingMap (m + 1) x).val :=
          congrArg Subtype.val hu
        rw [hu']; simp
      refine ⟨Submodule.Quotient.mk ⟨z, hdz⟩, ?_⟩
      rw [projCohom, Submodule.mapQ_apply, Submodule.Quotient.eq]
      have hpx : S.proj (m + 1) x.val = x.val := S.mem_deletedSub_iff_proj_eq.mp x.prop
      have hpz : S.proj (m + 1) z = x.val := by simp [z, hpx, S.proj_Δ]
      exact ⟨0, by simp [hpz]⟩
  · rintro ⟨z, hEq⟩
    rw [← hEq]
    refine Submodule.Quotient.induction_on _ z fun ⟨y, hy⟩ ↦ ?_
    rw [projCohom, connectingCohom, Submodule.mapQ_apply, Submodule.mapQ_apply]
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    cases n with
    | zero =>
      apply Subtype.ext
      change S.θ 0 (S.d 0 (S.proj 0 y)) = 0
      rw [S.proj_zero_eq_id, show S.d 0 y = 0 from hy, map_zero]
    | succ m =>
      have hpy := S.proj_add_Δ_θ y
      have h := congrArg (fun t ↦ S.θ (m + 1) (S.d (m + 1) t)) hpy
      rw [map_add, map_add, S.d_Δ, map_neg, show S.d (m + 1) y = 0 from hy, map_zero] at h
      have h1 : S.θ (m + 1) (S.d (m + 1) (S.proj (m + 1) y)) =
          S.proj (m + 1) (S.d m (S.θ m y)) :=
        eq_of_sub_eq_zero (by simpa [proj, sub_eq_add_neg] using h)
      exact ⟨⟨S.θ m y, S.θ_mem_deletedSub y⟩, Subtype.ext h1.symm⟩

/-- Exactness at `H^n(D)` after `δ_*`: `ker Δ_* = range δ_*`. -/
lemma exact_at_D_after_δ (n : ℕ) :
    LinearMap.ker (S.mulCohom n) = LinearMap.range (S.connectingCohom n) := by
  ext w; refine Submodule.Quotient.induction_on _ w fun ⟨x, hx⟩ ↦ ?_
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
    have hdu : S.d n u = S.Δ n x.val := hu
    have hpu_cocyc : S.deletedDiff n ⟨S.proj n u, ⟨u, rfl⟩⟩ = 0 := by
      apply Subtype.ext
      change S.proj (n + 1) (S.d n (S.proj n u)) = 0
      rw [S.proj_d_proj, hdu, S.proj_Δ]
    refine ⟨Submodule.Quotient.mk ⟨⟨S.proj n u, ⟨u, rfl⟩⟩, hpu_cocyc⟩, ?_⟩
    rw [connectingCohom, Submodule.mapQ_apply, Submodule.Quotient.eq]
    cases n with
    | zero =>
      apply Subtype.ext
      change S.θ 0 (S.d 0 (S.proj 0 u)) - x.val = 0
      rw [S.proj_zero_eq_id, hdu, S.θ_Δ_zero, sub_self]
    | succ m =>
      have hu_dec := S.proj_add_Δ_θ u
      have h := congrArg (fun t ↦ S.θ (m + 1) (S.d (m + 1) t)) hu_dec
      rw [map_add, map_add, S.d_Δ, map_neg, hdu] at h
      have hpx : S.θ (m + 1) (S.Δ (m + 1) x.val) = x.val :=
        S.mem_deletedSub_iff_proj_eq.mp x.prop
      rw [hpx] at h
      have hdiff : S.θ (m + 1) (S.d (m + 1) (S.proj (m + 1) u)) - x.val =
          S.proj (m + 1) (S.d m (S.θ m u)) := by
        have h' : S.θ (m + 1) (S.d (m + 1) (S.proj (m + 1) u)) -
            S.θ (m + 1) (S.Δ (m + 1) (S.d m (S.θ m u))) = x.val := by
          simpa [sub_eq_add_neg] using h
        rw [← h']; dsimp only [proj, LinearMap.comp_apply]; abel
      exact ⟨⟨S.θ m u, S.θ_mem_deletedSub u⟩, Subtype.ext hdiff.symm⟩
  · rintro ⟨v, hEq⟩
    rw [← hEq]
    refine Submodule.Quotient.induction_on _ v fun ⟨u, hu⟩ ↦ ?_
    rw [connectingCohom, mulCohom, Submodule.mapQ_apply, Submodule.mapQ_apply]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨u.val, by
      have := S.d_eq_deletedDiff_add_Δ_connecting u
      rwa [show S.deletedDiff n u = 0 from hu, Submodule.coe_zero, zero_add] at this⟩

/-- Degree-0 isomorphism `H^0(C) ≃ₗ[k] ker (δ_* : H^0(D) → H^0(D))`. -/
noncomputable def totalCohomZeroEquivKerConnecting :
    S.TotalCohom 0 ≃ₗ[k] LinearMap.ker (S.connectingCohom 0) :=
  LinearEquiv.ofBijective
    ({ toFun := fun z ↦ ⟨S.projCohom 0 z, by
        rw [S.exact_at_D_after_P 0]; exact ⟨z, rfl⟩⟩
       map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
       map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) } :
      S.TotalCohom 0 →ₗ[k] LinearMap.ker (S.connectingCohom 0))
    ⟨fun x y h ↦ sub_eq_zero.mp <| by
        have hval : S.projCohom 0 x = S.projCohom 0 y := congrArg Subtype.val h
        have hker : x - y ∈ LinearMap.ker (S.projCohom 0) := by
          simp [LinearMap.mem_ker, map_sub, hval]
        rwa [S.exact_at_C_zero, Submodule.mem_bot] at hker,
     fun ⟨w, hw⟩ ↦ by
        rw [S.exact_at_D_after_P 0] at hw
        obtain ⟨z, rfl⟩ := hw
        exact ⟨z, rfl⟩⟩

/-- Finite-dimensionality of `H^n(C)` from finite-dimensionality of `H^n(D)` and `H^{n-1}(D)`. -/
lemma moduleFinite_totalCohom_of_deleted (n : ℕ) [Module.Finite k (S.DeletedCohom n)]
    [Module.Finite k (S.DeletedCohom (n - 1))] :
    Module.Finite k (S.TotalCohom n) := by
  cases n with
  | zero =>
    have _ : Module.Finite k (LinearMap.ker (S.connectingCohom 0)) :=
      Module.Finite.of_injective (LinearMap.ker (S.connectingCohom 0)).subtype Subtype.val_injective
    exact Module.Finite.equiv S.totalCohomZeroEquivKerConnecting.symm
  | succ m =>
    have _ : Module.Finite k (LinearMap.range (S.projCohom (m + 1))) :=
      Module.Finite.of_injective (LinearMap.range (S.projCohom (m + 1))).subtype
        Subtype.val_injective
    have _ : Module.Finite k (S.DeletedCohom m) := by
      simpa using (inferInstance : Module.Finite k (S.DeletedCohom (m + 1 - 1)))
    have _ : Module.Finite k (LinearMap.ker (S.projCohom (m + 1))) := by
      rw [S.exact_at_C_succ m]
      exact Module.Finite.range (S.mulCohom m)
    have _ : Module.Finite k (S.TotalCohom (m + 1) ⧸ LinearMap.ker (S.projCohom (m + 1))) :=
      Module.Finite.equiv (S.projCohom (m + 1)).quotKerEquivRange.symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker (S.projCohom (m + 1)))

end GradedDeletedData

/-- Extended data for Aldi–Bevins (2024), Lemma 13(2): adds a degree-0 endomorphism `φ` with
`Δ = d ∘ φ - φ ∘ d` and `[φ, θ] = [φ, Δ] = 0`. -/
structure GradedSingletonData (k : Type u) [Field k] extends GradedDeletedData.{u, v} k where
  /-- Degree-0 multiplication operator `φ : C n →ₗ[k] C n` (e.g. by `x_{v}*`). -/
  φ : ∀ n, C n →ₗ[k] C n
  /-- `Δ n = d n ∘ φ n - φ (n + 1) ∘ d n`. -/
  ΔEqComm : ∀ n, (d n).comp (φ n) - (φ (n + 1)).comp (d n) = Δ n
  /-- `θ n ∘ φ (n + 1) = φ n ∘ θ n`. -/
  θCompφ : ∀ n, (θ n).comp (φ (n + 1)) = (φ n).comp (θ n)
  /-- `Δ n ∘ φ n = φ (n + 1) ∘ Δ n`. -/
  ΔCompφ : ∀ n, (Δ n).comp (φ n) = (φ (n + 1)).comp (Δ n)

namespace GradedSingletonData

variable {k : Type u} [Field k] (S : GradedSingletonData.{u, v} k)

/-- `φ` preserves the deleted subcomplex. -/
lemma φ_mem_deletedSub {n : ℕ} (x : S.deletedSub n) : S.φ n x.val ∈ S.deletedSub n := by
  have hx := S.mem_deletedSub_iff_proj_eq.mp x.prop
  refine ⟨S.φ n x.val, ?_⟩
  change S.θ n (S.Δ n (S.φ n x.val)) = S.φ n x.val
  have h1 : S.Δ n (S.φ n x.val) = S.φ (n + 1) (S.Δ n x.val) :=
    LinearMap.congr_fun (S.ΔCompφ n) x.val
  have h2 : S.θ n (S.φ (n + 1) (S.Δ n x.val)) = S.φ n (S.θ n (S.Δ n x.val)) :=
    LinearMap.congr_fun (S.θCompφ n) (S.Δ n x.val)
  rw [h1, h2]
  exact congrArg (S.φ n) hx

/-- Restriction of `φ` to the deleted subcomplex `deletedSub n`. -/
def φDel (n : ℕ) : S.deletedSub n →ₗ[k] S.deletedSub n where
  toFun x := ⟨S.φ n x.val, S.φ_mem_deletedSub x⟩
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)

/-- The deleted differential commutes with the restriction `φDel`. -/
lemma deletedDiff_comm_φDel (n : ℕ) (x : S.deletedSub n) :
    S.deletedDiff n (S.φDel n x) = S.φDel (n + 1) (S.deletedDiff n x) := by
  apply Subtype.ext
  have h1 : S.d n (S.φ n x.val) = S.φ (n + 1) (S.d n x.val) + S.Δ n x.val :=
    eq_add_of_sub_eq' (LinearMap.congr_fun (S.ΔEqComm n) x.val)
  change S.proj (n + 1) (S.d n (S.φ n x.val)) = S.φ (n + 1) (S.proj (n + 1) (S.d n x.val))
  rw [h1, map_add, S.proj_Δ, add_zero]
  change S.θ (n + 1) (S.Δ (n + 1) (S.φ (n + 1) (S.d n x.val))) =
    S.φ (n + 1) (S.θ (n + 1) (S.Δ (n + 1) (S.d n x.val)))
  have hΔφ : S.Δ (n + 1) (S.φ (n + 1) (S.d n x.val)) =
      S.φ (n + 2) (S.Δ (n + 1) (S.d n x.val)) :=
    LinearMap.congr_fun (S.ΔCompφ (n + 1)) (S.d n x.val)
  have hθφ : S.θ (n + 1) (S.φ (n + 2) (S.Δ (n + 1) (S.d n x.val))) =
      S.φ (n + 1) (S.θ (n + 1) (S.Δ (n + 1) (S.d n x.val))) :=
    LinearMap.congr_fun (S.θCompφ (n + 1)) (S.Δ (n + 1) (S.d n x.val))
  rw [hΔφ, hθφ]

/-- Induced endomorphism `φ_* : H^n(D) →ₗ[k] H^n(D)`. -/
def φCohom (n : ℕ) : S.DeletedCohom n →ₗ[k] S.DeletedCohom n :=
  Submodule.mapQ _ _
    { toFun := fun ⟨x, hx⟩ ↦ ⟨S.φDel n x, by
        change S.deletedDiff n (S.φDel n x) = 0
        rw [S.deletedDiff_comm_φDel, show S.deletedDiff n x = 0 from hx, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
    (by
      intro ⟨x, _⟩ hxB
      cases n with
      | zero => change S.φDel 0 x = 0; rw [show x = 0 from hxB, map_zero]
      | succ m =>
        obtain ⟨u, rfl⟩ := hxB
        exact ⟨S.φDel m u, S.deletedDiff_comm_φDel m u⟩)

/-- Canonical commutation `[δ_*, φ_*] = id` on `H^n(D)`. -/
lemma connectingCohom_comm_φCohom (n : ℕ) (w : S.DeletedCohom n) :
    S.connectingCohom n (S.φCohom n w) - S.φCohom n (S.connectingCohom n w) = w := by
  refine Submodule.Quotient.induction_on _ w fun ⟨x, hx⟩ ↦ ?_
  rw [GradedDeletedData.connectingCohom, φCohom, Submodule.mapQ_apply, Submodule.mapQ_apply,
    Submodule.mapQ_apply, Submodule.mapQ_apply, ← Submodule.Quotient.mk_sub]
  congr 1; apply Subtype.ext; apply Subtype.ext
  change S.θ n (S.d n (S.φ n x.val)) - S.φ n (S.θ n (S.d n x.val)) = x.val
  have hθφ : S.φ n (S.θ n (S.d n x.val)) = S.θ n (S.φ (n + 1) (S.d n x.val)) :=
    (LinearMap.congr_fun (S.θCompφ n) (S.d n x.val)).symm
  have hcomm : S.d n (S.φ n x.val) - S.φ (n + 1) (S.d n x.val) = S.Δ n x.val :=
    LinearMap.congr_fun (S.ΔEqComm n) x.val
  rw [hθφ, ← map_sub, hcomm]
  exact S.mem_deletedSub_iff_proj_eq.mp x.prop

/-- Power commutator: `δ (φ^r x) = φ^r (δ x) + r • φ^{r-1} x` for any `r ≥ 1`. -/
lemma connecting_comp_φ_pow (n : ℕ) :
    ∀ (r : ℕ) (w : S.DeletedCohom n),
      S.connectingCohom n ((S.φCohom n ^ r) w) =
        (S.φCohom n ^ r) (S.connectingCohom n w) +
          (r : k) • (S.φCohom n ^ (r - 1)) w
  | 0, w => by simp
  | r + 1, w => by
    rw [pow_succ', mul_apply_eq_comp]
    have h1 := S.connectingCohom_comm_φCohom n ((S.φCohom n ^ r) w)
    have h2 := eq_add_of_sub_eq h1
    rw [h2, connecting_comp_φ_pow n r w, map_add, map_smul,
      ← mul_apply_eq_comp, ← pow_succ']
    cases r with
    | zero => simp [add_comm]
    | succ m =>
      have hsm : ((m + 1 : ℕ) : k) • S.φCohom n ((S.φCohom n ^ m) w) =
          ((m + 1 : ℕ) : k) • (S.φCohom n ^ (m + 1)) w := by
        rw [← mul_apply_eq_comp, ← pow_succ']
      rw [show (m + 1 + 1 - 1) = m + 1 by omega, show (m + 1 - 1) = m by omega, hsm]
      push_cast; rw [add_smul ((m : k) + 1) 1, one_smul]; abel

/-- **Aldi–Bevins (2024), Lemma 13(2)**: over `[CharZero k]`, `ker (δ_*^N) ≤ range δ_*`. -/
theorem connectingCohom_ker_pow_le_range [CharZero k] (n N : ℕ) :
    LinearMap.ker (S.connectingCohom n ^ N) ≤ LinearMap.range (S.connectingCohom n) := by
  intro x hx
  have hnil : (S.connectingCohom n ^ N) x = 0 := hx
  let δ := S.connectingCohom n
  let φ := S.φCohom n
  let y : S.DeletedCohom n :=
    ∑ r ∈ Finset.Icc 1 N,
      (((-1 : k) ^ (r - 1)) / (r.factorial : k)) • ((φ ^ r) ((δ ^ (r - 1)) x))
  refine ⟨y, ?_⟩
  let a : ℕ → S.DeletedCohom n := fun r ↦
    (((-1 : k) ^ r) / (r.factorial : k)) • ((φ ^ r) ((δ ^ r) x))
  have hterm : ∀ r ∈ Finset.Icc 1 N,
      δ ((((-1 : k) ^ (r - 1)) / (r.factorial : k)) • ((φ ^ r) ((δ ^ (r - 1)) x))) =
        a (r - 1) - a r := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    rw [map_smul, S.connecting_comp_φ_pow n r ((δ ^ (r - 1)) x)]
    have hpowδ : δ ((δ ^ (r - 1)) x) = (δ ^ r) x := by
      rw [← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel hr1]
    rw [hpowδ, smul_add]
    have h1 : (((-1 : k) ^ (r - 1)) / (r.factorial : k)) • (φ ^ r) ((δ ^ r) x) = -(a r) := by
      dsimp only [a]; rw [← neg_smul]
      refine congrArg (· • (φ ^ r) ((δ ^ r) x)) ?_
      rw [show r = (r - 1) + 1 by omega, pow_succ]
      simp only [Nat.add_sub_cancel]; ring
    have h2 : (((-1 : k) ^ (r - 1)) / (r.factorial : k)) •
        ((r : k) • (φ ^ (r - 1)) ((δ ^ (r - 1)) x)) = a (r - 1) := by
      dsimp only [a]; rw [smul_smul]
      refine congrArg (· • (φ ^ (r - 1)) ((δ ^ (r - 1)) x)) ?_
      have hfac : (r.factorial : k) = (r : k) * ((r - 1).factorial : k) := by
        exact_mod_cast (Nat.mul_factorial_pred (by omega : r ≠ 0)).symm
      have hrne : (r : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hfac]; field_simp [hrne]
    rw [h1, h2, add_comm, sub_eq_add_neg]
  change δ y = x
  dsimp only [y]; rw [map_sum, Finset.sum_congr rfl hterm]
  have htele : ∀ M : ℕ, ∑ r ∈ Finset.Icc 1 M, (a (r - 1) - a r) = a 0 - a M := by
    intro M; induction M with
    | zero => simp
    | succ m ih =>
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
            ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), ih]
      simp only [Nat.add_sub_cancel]; abel
  rw [htele N]
  have ha0 : a 0 = x := by simp [a]
  have haN : a N = 0 := by
    dsimp only [a]; rw [show (δ ^ N) x = 0 from hnil, map_zero, smul_zero]
  rw [ha0, haN, sub_zero]

/-- **Aldi–Bevins (2024), Lemma 13(2) isomorphism**: if `H^n(D)` and `H^{n-1}(D)` are locally
annihilated by powers of `δ_*`, then `H^n(C) ≃ₗ[k] ker δ_*`. -/
noncomputable def totalCohomEquivKerConnecting [CharZero k] (n : ℕ)
    (hsurj : ∀ w : S.DeletedCohom (n - 1), ∃ N : ℕ, (S.connectingCohom (n - 1) ^ N) w = 0) :
    S.TotalCohom n ≃ₗ[k] LinearMap.ker (S.connectingCohom n) := by
  cases n with
  | zero => exact S.totalCohomZeroEquivKerConnecting
  | succ m =>
    have hδ_surj : LinearMap.range (S.connectingCohom m) = ⊤ := by
      ext w; simp only [Submodule.mem_top, iff_true]
      obtain ⟨N, hN⟩ := hsurj w
      exact S.connectingCohom_ker_pow_le_range m N hN
    have hmul_zero : S.mulCohom m = 0 := by
      apply LinearMap.ext; intro w
      have hw : w ∈ LinearMap.ker (S.mulCohom m) := by
        rw [S.exact_at_D_after_δ m, hδ_surj]; exact Submodule.mem_top
      exact hw
    have hker_zero : LinearMap.ker (S.projCohom (m + 1)) = ⊥ := by
      rw [S.exact_at_C_succ m, hmul_zero, LinearMap.range_zero]
    exact LinearEquiv.ofBijective
      ({ toFun := fun z ↦ ⟨S.projCohom (m + 1) z, by
          rw [S.exact_at_D_after_P (m + 1)]; exact ⟨z, rfl⟩⟩
         map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
         map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) } :
        S.TotalCohom (m + 1) →ₗ[k] LinearMap.ker (S.connectingCohom (m + 1)))
      ⟨fun x y h ↦ sub_eq_zero.mp <| by
          have hval : S.projCohom (m + 1) x = S.projCohom (m + 1) y := congrArg Subtype.val h
          have hk : x - y ∈ LinearMap.ker (S.projCohom (m + 1)) := by
            simp [LinearMap.mem_ker, map_sub, hval]
          rwa [hker_zero, Submodule.mem_bot] at hk,
       fun ⟨w, hw⟩ ↦ by
          rw [S.exact_at_D_after_P (m + 1)] at hw
          obtain ⟨z, rfl⟩ := hw
          exact ⟨z, rfl⟩⟩

end GradedSingletonData

/-- The operator `(polyDerivAdd T p)_m = T (p m) + (m + 1) • p (m + 1)` on `ℕ →₀ U`,
modeling `δ = T + d/dt` on `U[t]`. -/
noncomputable def polyDerivAdd {k : Type u} [Field k] {U : Type v} [AddCommGroup U] [Module k U]
    (T : U →ₗ[k] U) : (ℕ →₀ U) →ₗ[k] (ℕ →₀ U) where
  toFun p :=
    Finsupp.onFinset (p.support ∪ p.support.image (· - 1))
      (fun m ↦ T (p m) + ((m + 1 : ℕ) : k) • p (m + 1))
      (fun m hm ↦ by
        simp only [Finset.mem_union, Finset.mem_image, Finsupp.mem_support_iff]
        by_contra h
        push Not at h
        have h1 : p m = 0 := h.1
        have h2 : p (m + 1) = 0 := by
          by_contra hne
          exact h.2 (m + 1) hne (Nat.add_sub_cancel m 1)
        exact hm (by simp [h1, h2]))
  map_add' p q := by
    ext m; simp only [Finsupp.onFinset_apply, add_apply, map_add, smul_add]; abel
  map_smul' c p := by
    ext m; simp only [Finsupp.onFinset_apply, smul_apply, map_smul, smul_add,
      RingHom.id_apply]; rw [smul_comm]

/-- Coefficientwise formula `(polyDerivAdd T p) m = T (p m) + (m + 1) • p (m + 1)`. -/
@[simp]
lemma polyDerivAdd_apply {k : Type u} [Field k] {U : Type v} [AddCommGroup U] [Module k U]
    (T : U →ₗ[k] U) (p : ℕ →₀ U) (m : ℕ) :
    polyDerivAdd T p m = T (p m) + ((m + 1 : ℕ) : k) • p (m + 1) := rfl

/-- Over `[CharZero k]`, if `T ^ N = 0` on `U`, then `ker (polyDerivAdd T) ≃ₗ[k] U` via
evaluation at `0` (with inverse `u ↦ ∑_{m < N} ((-1)^m / m!) (T^m u) t^m`). -/
noncomputable def kerPolyDerivAddEquiv {k : Type u} [Field k] [CharZero k]
    {U : Type v} [AddCommGroup U] [Module k U] (T : U →ₗ[k] U) (N : ℕ) (hN : T ^ N = 0) :
    LinearMap.ker (polyDerivAdd T) ≃ₗ[k] U :=
  let expNeg : U →ₗ[k] (ℕ →₀ U) :=
    { toFun := fun u ↦ ∑ m ∈ Finset.range N,
        Finsupp.single m ((((-1 : k) ^ m) / (m.factorial : k)) • (T ^ m) u)
      map_add' := fun u v ↦ by
        simp only [map_add, smul_add, Finsupp.single_add, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        simp only [map_smul, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by
          rw [smul_comm (((-1 : k) ^ m) / (m.factorial : k)) c, ← Finsupp.smul_single] }
  have hexp_apply : ∀ u m, expNeg u m =
      if m < N then (((-1 : k) ^ m) / (m.factorial : k)) • (T ^ m) u else 0 := fun u m ↦ by
    dsimp only [expNeg, LinearMap.coe_mk, AddHom.coe_mk]
    rw [sum_apply]
    by_cases hm : m < N
    · rw [ite_eq_left hm, Finset.sum_eq_single m]
      · exact Finsupp.single_eq_same
      · intro j _ hjm; exact Finsupp.single_eq_of_ne hjm.symm
      · intro h; exact absurd (Finset.mem_range.mpr hm) h
    · rw [ite_eq_right hm]
      exact Finset.sum_eq_zero fun j hj ↦
        Finsupp.single_eq_of_ne (by have := Finset.mem_range.mp hj; omega : m ≠ j)
  have hexp_mem : ∀ u, expNeg u ∈ LinearMap.ker (polyDerivAdd T) := fun u ↦ by
    ext m; rw [polyDerivAdd_apply, hexp_apply, hexp_apply]
    change _ = (0 : U)
    by_cases hm1 : m + 1 < N
    · have hm : m < N := by omega
      rw [ite_eq_left hm, ite_eq_left hm1, map_smul, smul_smul,
        show T ((T ^ m) u) = (T ^ (m + 1)) u by rw [← mul_apply_eq_comp, ← pow_succ']]
      have hfac : ((m + 1).factorial : k) = ((m + 1 : ℕ) : k) * (m.factorial : k) := by
        exact_mod_cast Nat.factorial_succ m
      have hne : ((m + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hcoeff : ((-1 : k) ^ m) / (m.factorial : k) +
          ((m + 1 : ℕ) : k) * (((-1 : k) ^ (m + 1)) / ((m + 1).factorial : k)) = 0 := by
        rw [hfac, pow_succ]; field_simp [hne]; ring
      rw [← add_smul, hcoeff, zero_smul]
    · by_cases hm : m < N
      · have hEq : m + 1 = N := by omega
        rw [ite_eq_left hm, ite_eq_right hm1, smul_zero, add_zero, map_smul,
          show T ((T ^ m) u) = (T ^ N) u by rw [← hEq, ← mul_apply_eq_comp, ← pow_succ'],
          hN]; simp
      · rw [ite_eq_right hm, ite_eq_right hm1, map_zero, smul_zero, add_zero]
  have hrec : ∀ (p : ℕ →₀ U), p ∈ LinearMap.ker (polyDerivAdd T) →
      ∀ m : ℕ, p m = (((-1 : k) ^ m) / (m.factorial : k)) • (T ^ m) (p 0) := by
    intro p hp m; induction m with
    | zero => simp
    | succ r ih =>
      have h0 := congrArg (fun q : ℕ →₀ U ↦ q r) hp
      rw [polyDerivAdd_apply] at h0
      have hne : ((r + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
      have hstep : p (r + 1) = -(((r + 1 : ℕ) : k)⁻¹ • T (p r)) := by
        have := eq_neg_of_add_eq_zero_right h0
        calc p (r + 1) = ((r + 1 : ℕ) : k)⁻¹ • (((r + 1 : ℕ) : k) • p (r + 1)) := by
              rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
          _ = ((r + 1 : ℕ) : k)⁻¹ • (-(T (p r))) := by rw [this]
          _ = -(((r + 1 : ℕ) : k)⁻¹ • T (p r)) := smul_neg _ _
      rw [hstep, ih, map_smul, smul_smul, ← neg_smul,
        show T ((T ^ r) (p 0)) = (T ^ (r + 1)) (p 0) by
          rw [← mul_apply_eq_comp, ← pow_succ']]
      congr 1
      have hfac : ((r + 1).factorial : k) = ((r + 1 : ℕ) : k) * (r.factorial : k) := by
        exact_mod_cast Nat.factorial_succ r
      rw [hfac, pow_succ]; field_simp [hne]
  { toFun := fun ⟨p, _⟩ ↦ p 0
    invFun := fun u ↦ ⟨expNeg u, hexp_mem u⟩
    left_inv := fun ⟨p, hp⟩ ↦ Subtype.ext <| by
      ext m; rw [hexp_apply, hrec p hp m]
      by_cases hm : m < N
      · rw [ite_eq_left hm]
      · rw [ite_eq_right hm]
        have hpow0 : (T ^ m) (p 0) = 0 := by
          rw [show m = (m - N) + N by omega, pow_add, mul_apply_eq_comp, hN]
          simp
        rw [hpow0, smul_zero]
    right_inv := fun u ↦ by
      dsimp only; rw [hexp_apply]
      by_cases h0 : 0 < N
      · simp [h0]
      · have hN0 : N = 0 := by omega
        subst hN0
        have hu : u = 0 := by
          have := LinearMap.congr_fun hN u
          simpa using this
        simp [hu]
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

/-- Shift operator `t • ·` on `ℕ →₀ U`, sending `single m u ↦ single (m + 1) u`. -/
noncomputable def polyShift (k : Type u) [Field k] {U : Type v} [AddCommGroup U] [Module k U] :
    (ℕ →₀ U) →ₗ[k] (ℕ →₀ U) :=
  Finsupp.lsum k fun m ↦ (Finsupp.lsingle (m + 1) : U →ₗ[k] (ℕ →₀ U))

/-- `polyShift` sends `single m u` to `single (m + 1) u`. -/
@[simp]
lemma polyShift_single {k : Type u} [Field k] {U : Type v} [AddCommGroup U] [Module k U]
    (m : ℕ) (u : U) : polyShift k (Finsupp.single m u) = Finsupp.single (m + 1) u := by
  simp [polyShift]

/-- Uniqueness of `polyDerivAdd`: any linear endomorphism `δ` on `ℕ →₀ U` with `[δ, shift] = id`
that preserves constant elements `Finsupp.single 0 u` equals `polyDerivAdd T`. -/
lemma polyDerivAdd_eq_of_comm_shift {k : Type u} [Field k]
    {U : Type v} [AddCommGroup U] [Module k U]
    (δ : (ℕ →₀ U) →ₗ[k] (ℕ →₀ U)) (T : U →ₗ[k] U)
    (hconst : ∀ u : U, δ (Finsupp.single 0 u) = Finsupp.single 0 (T u))
    (hcomm : ∀ p : ℕ →₀ U, δ (polyShift k p) - polyShift k (δ p) = p) :
    δ = polyDerivAdd T := by
  have hsingle : ∀ (m : ℕ) (u : U),
      δ (Finsupp.single m u) = polyDerivAdd T (Finsupp.single m u) := by
    intro m; induction m with
    | zero =>
      intro u; rw [hconst u]; ext r
      rw [polyDerivAdd_apply]
      cases r with
      | zero => simp
      | succ s => simp
    | succ r ih =>
      intro u
      have hc := eq_add_of_sub_eq (hcomm (Finsupp.single r u))
      rw [polyShift_single, ih u] at hc
      rw [hc]; ext j
      rw [add_apply, polyDerivAdd_apply]
      have hshift_eq : ∀ q : ℕ →₀ U,
          polyShift k q j = if 0 < j then q (j - 1) else 0 := fun q ↦ by
        refine Finsupp.induction_linear q (by simp)
          (fun a b ha hb ↦ by
            rw [map_add, add_apply, add_apply, ha, hb]
            split_ifs <;> simp)
          (fun a b ↦ by
            rw [polyShift_single]
            by_cases hj : 0 < j
            · rw [ite_eq_left hj, Finsupp.single_apply, Finsupp.single_apply]
              exact if_congr (by omega : j = a + 1 ↔ j - 1 = a) rfl rfl
            · rw [ite_eq_right hj, Finsupp.single_eq_of_ne (by omega : j ≠ a + 1)])
      rw [hshift_eq]
      cases j with
      | zero =>
        rw [ite_eq_right (lt_irrefl 0), add_zero,
          Finsupp.single_eq_of_ne (by omega : (0 : ℕ) ≠ r + 1),
          Nat.cast_one, one_smul, T.map_zero, zero_add]
        by_cases hr0 : r = 0
        · subst hr0; simp
        · rw [Finsupp.single_eq_of_ne (by omega : (0 : ℕ) ≠ r),
            Finsupp.single_eq_of_ne (by omega : (1 : ℕ) ≠ r + 1)]
      | succ s =>
        rw [ite_eq_left (Nat.zero_lt_succ s), Nat.add_sub_cancel, polyDerivAdd_apply]
        by_cases h1 : r = s
        · subst h1
          rw [Finsupp.single_eq_of_ne (by omega : r + 1 ≠ r),
            Finsupp.single_eq_of_ne (by omega : r + 1 + 1 ≠ r + 1),
            Finsupp.single_eq_same, Finsupp.single_eq_same]
          simp
        · by_cases h2 : r = s + 1
          · subst h2
            rw [Finsupp.single_eq_same, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by omega : s ≠ s + 1),
              Finsupp.single_eq_of_ne (by omega : s + 1 ≠ s + 1 + 1)]
            simp only [map_zero, zero_add]
            push_cast; rw [add_smul ((s : k) + 1) 1, one_smul]; abel
          · rw [Finsupp.single_eq_of_ne (by omega : s + 1 ≠ r),
              Finsupp.single_eq_of_ne (by omega : s ≠ r),
              Finsupp.single_eq_of_ne (by omega : s + 1 ≠ r + 1),
              Finsupp.single_eq_of_ne (by omega : s + 1 + 1 ≠ r + 1)]
            simp
  refine Finsupp.lhom_ext' fun m ↦ LinearMap.ext fun u ↦ ?_
  exact hsingle m u

/-- Local nilpotency of `polyDerivAdd T` whenever `T` is nilpotent. -/
lemma polyDerivAdd_locally_nilpotent {k : Type u} [Field k]
    {U : Type v} [AddCommGroup U] [Module k U]
    (T : U →ₗ[k] U) (N : ℕ) (hN : T ^ N = 0) (q : ℕ →₀ U) :
    ∃ K : ℕ, (polyDerivAdd T ^ K) q = 0 := by
  let tMap : (ℕ →₀ U) →ₗ[k] (ℕ →₀ U) := Finsupp.mapRange.linearMap T
  let dMap : (ℕ →₀ U) →ₗ[k] (ℕ →₀ U) :=
    { toFun := fun p ↦ Finsupp.onFinset (p.support.image (· - 1))
        (fun m ↦ ((m + 1 : ℕ) : k) • p (m + 1))
        (fun m hm ↦ by
          simp only [Finset.mem_image, Finsupp.mem_support_iff]
          by_contra h; push Not at h
          have : p (m + 1) = 0 := by
            by_contra hne; exact h (m + 1) hne (Nat.add_sub_cancel m 1)
          exact hm (by simp [this]))
      map_add' := fun a b ↦ by ext m; simp [add_apply, smul_add]
      map_smul' := fun c a ↦ by ext m; simp [smul_apply, smul_comm c] }
  have hcomm : Commute tMap dMap := by
    change tMap.comp dMap = dMap.comp tMap
    apply LinearMap.ext; intro p; ext m
    simp only [LinearMap.comp_apply, tMap, dMap, Finsupp.mapRange.linearMap_apply,
      Finsupp.mapRange_apply, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.onFinset_apply, map_smul]
  have hsplit : polyDerivAdd T = tMap + dMap := by
    apply LinearMap.ext; intro p; ext m
    simp only [LinearMap.add_apply, add_apply, polyDerivAdd_apply, tMap, dMap,
      Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, LinearMap.coe_mk,
      AddHom.coe_mk, Finsupp.onFinset_apply]
  have ht_pow : ∀ (a : ℕ) (p : ℕ →₀ U) (m : ℕ), (tMap ^ a) p m = (T ^ a) (p m) := by
    intro a; induction a with
    | zero => intro p m; simp
    | succ r ih =>
      intro p m
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
      change T ((tMap ^ r) p m) = T ((T ^ r) (p m))
      rw [ih p m]
  have hd_pow_zero : ∀ (b : ℕ) (p : ℕ →₀ U),
      (∀ m, b ≤ m → p m = 0) → (dMap ^ b) p = 0 := by
    intro b; induction b with
    | zero =>
      intro p hp; ext m; exact hp m (Nat.zero_le m)
    | succ r ih =>
      intro p hp
      rw [pow_succ, mul_apply_eq_comp]
      refine ih (dMap p) fun m hm ↦ ?_
      change ((m + 1 : ℕ) : k) • p (m + 1) = 0
      rw [hp (m + 1) (by omega), smul_zero]
  let M : ℕ := q.support.sup id + 1
  refine ⟨N + M, ?_⟩
  rw [hsplit, hcomm.add_pow, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  by_cases hiN : N ≤ i
  · have ht0 : (tMap ^ i) ((dMap ^ (N + M - i)) q) = 0 := by
      ext m; rw [ht_pow]
      have hTi : T ^ i = 0 := by
        rw [show i = (i - N) + N by omega, pow_add, hN, mul_zero]
      rw [hTi]; simp
    have hq_nat : (((N + M).choose i : ℕ) : Module.End k (ℕ →₀ U)) q =
        ((N + M).choose i : ℕ) • q := rfl
    rw [hq_nat, map_nsmul, map_nsmul, ht0, smul_zero]
  · have hiM : M ≤ N + M - i := by omega
    have hd0 : (dMap ^ (N + M - i)) q = 0 := hd_pow_zero _ q fun m hm ↦ by
      by_contra hne
      have hmem : m ∈ q.support := Finsupp.mem_support_iff.mpr hne
      have hle : m ≤ q.support.sup id := Finset.le_sup (f := id) hmem
      omega
    have hq_nat : (((N + M).choose i : ℕ) : Module.End k (ℕ →₀ U)) q =
        ((N + M).choose i : ℕ) • q := rfl
    rw [hq_nat, map_nsmul, hd0, smul_zero, map_zero]

end Hypergraph
