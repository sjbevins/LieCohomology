/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.Hypergraph.ExactSeq
public import LieCohomology.Hypergraph.GradedCohom
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The kernel of the connecting map (Aldi–Bevins 2024, Lemma 13(2), chain level)

Chain-level refinement of Lemma 13 of Aldi–Bevins (2024) (`arXiv:2212.13608`).

For `S : GradedDeletedData k`, the cochain complex `C` is the mapping cone of the connecting map
`δ = θ ∘ d` on the deleted subcomplex `D`. Hence, when `δ` is surjective in degrees `< p`, the
cohomology `H^p(C)` is the cohomology of the kernel subcomplex `K = ker δ ≤ D`
(`totalCohomEquivKerConn`).

For `S : GradedSingletonData k` over `[CharZero k]`, the operators `δ` and `φ` satisfy the Weyl
relation `δ φ - φ δ = 1`. Given a *constant-term projection* `π` on `D` (`ConstTermData`), with
`δ` locally nilpotent, `π` restricts to an isomorphism of complexes `K ≃ range π`
(`kerConnEquivConst`), whence `H^p(C) ≃ H^p(range π)` (`totalCohomEquivConstCohom`).
-/

@[expose] public section

universe u v

namespace Hypergraph

section Weyl

variable {k : Type u} [Field k] {M : Type v} [AddCommGroup M] [Module k M]
  (δ φ : M →ₗ[k] M)

/-- Iterated Weyl relation: `δ^(n+1) ∘ φ = φ ∘ δ^(n+1) + (n+1) δ^n`. -/
lemma weyl_pow_comm (hcomm : ∀ x, δ (φ x) - φ (δ x) = x) (n : ℕ) (x : M) :
    (δ ^ (n + 1)) (φ x) = φ ((δ ^ (n + 1)) x) + ((n + 1 : ℕ) : k) • (δ ^ n) x := by
  induction n with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, Nat.cast_one, one_smul, one_apply_eq_self]
    exact eq_add_of_sub_eq' (hcomm x)
  | succ n ih =>
    have e1 : ∀ y, (δ ^ (n + 1 + 1)) y = δ ((δ ^ (n + 1)) y) := fun y ↦ by
      rw [pow_succ', mul_apply_eq_comp]
    have e2 : (δ ^ (n + 1)) x = δ ((δ ^ n) x) := by rw [pow_succ', mul_apply_eq_comp]
    rw [e1, ih, map_add, map_smul, ← e2, eq_add_of_sub_eq' (hcomm _), ← e1]
    push_cast
    simp only [add_smul, one_smul]
    abel

/-- Weyl relation for powers of `φ`: `δ ∘ φ^(r+1) = φ^(r+1) ∘ δ + (r+1) φ^r`. -/
lemma weyl_comm_pow (hcomm : ∀ x, δ (φ x) - φ (δ x) = x) (r : ℕ) (x : M) :
    δ ((φ ^ (r + 1)) x) = (φ ^ (r + 1)) (δ x) + ((r + 1 : ℕ) : k) • (φ ^ r) x := by
  induction r with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, Nat.cast_one, one_smul, one_apply_eq_self]
    exact eq_add_of_sub_eq' (hcomm x)
  | succ r ih =>
    have e1 : ∀ y, (φ ^ (r + 1 + 1)) y = φ ((φ ^ (r + 1)) y) := fun y ↦ by
      rw [pow_succ', mul_apply_eq_comp]
    have e2 : (φ ^ (r + 1)) x = φ ((φ ^ r) x) := by rw [pow_succ', mul_apply_eq_comp]
    rw [e1, e1, eq_add_of_sub_eq' (hcomm _), ih, map_add, map_smul, ← e2]
    push_cast
    simp only [add_smul, one_smul]
    abel

/-- Over `[CharZero k]`, if `δ φ - φ δ = 1` then every `x` with `δ^N x = 0` lies in `range δ`. -/
lemma weyl_mem_range [CharZero k] (hcomm : ∀ x, δ (φ x) - φ (δ x) = x) {N : ℕ} {x : M}
    (hx : (δ ^ N) x = 0) : x ∈ LinearMap.range δ := by
  induction N generalizing x with
  | zero =>
    rw [pow_zero, one_apply_eq_self] at hx
    rw [hx]; exact Submodule.zero_mem _
  | succ N ih =>
    have key : (δ ^ N) ((N : k) • x - φ (δ x)) = 0 := by
      cases N with
      | zero =>
        rw [pow_one] at hx
        rw [pow_zero, one_apply_eq_self, Nat.cast_zero, zero_smul, zero_sub, hx, map_zero,
          neg_zero]
      | succ m =>
        rw [map_sub, map_smul, weyl_pow_comm δ φ hcomm m (δ x),
          ← mul_apply_eq_comp (δ ^ (m + 1)) δ, ← pow_succ, hx, map_zero, zero_add,
          ← mul_apply_eq_comp (δ ^ m) δ, ← pow_succ, sub_self]
    obtain ⟨y, hy⟩ := ih key
    have hN : ((N : k) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    refine ⟨((N : k) + 1)⁻¹ • (y + φ x), ?_⟩
    rw [map_smul, map_add, hy, inv_smul_eq_iff₀ hN, eq_add_of_sub_eq' (hcomm x), add_smul,
      one_smul]
    abel

/-- Over `[CharZero k]`, if `δ φ - φ δ = 1`, `δ^N z = 0` and `δ (φ z) = 0`, then `z = 0`. -/
lemma weyl_eq_zero [CharZero k] (hcomm : ∀ x, δ (φ x) - φ (δ x) = x) {N : ℕ} {z : M}
    (hz : (δ ^ N) z = 0) (h : δ (φ z) = 0) : z = 0 := by
  induction N with
  | zero => rwa [pow_zero, one_apply_eq_self] at hz
  | succ N ih =>
    apply ih
    have h1 := weyl_pow_comm δ φ hcomm N z
    rw [hz, map_zero, zero_add, pow_succ, mul_apply_eq_comp, h, map_zero] at h1
    exact (smul_eq_zero.mp h1.symm).resolve_left (by exact_mod_cast Nat.succ_ne_zero N)

/-- The truncated exponential `u ↦ ∑_{j < N} ((-1)^j / j!) φ^j (δ^j u)`. -/
noncomputable def weylExp (N : ℕ) : M →ₗ[k] M :=
  ∑ j ∈ Finset.range N, (((-1 : k) ^ j / (j.factorial : k)) • (φ ^ j * δ ^ j))

/-- Pointwise formula for `weylExp`. -/
lemma weylExp_apply (N : ℕ) (u : M) : weylExp δ φ N u =
    ∑ j ∈ Finset.range N, ((-1 : k) ^ j / (j.factorial : k)) • (φ ^ j) ((δ ^ j) u) := by
  simp only [weylExp, LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp]

/-- Over `[CharZero k]`, `weylExp δ φ N u ∈ ker δ` whenever `δ^N u = 0`. -/
lemma delta_weylExp [CharZero k] (hcomm : ∀ x, δ (φ x) - φ (δ x) = x) {N : ℕ} {u : M}
    (hu : (δ ^ N) u = 0) : δ (weylExp δ φ N u) = 0 := by
  have key : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1),
      δ (((-1 : k) ^ j / (j.factorial : k)) • (φ ^ j) ((δ ^ j) u)) =
      ((-1 : k) ^ m / (m.factorial : k)) • (φ ^ m) ((δ ^ (m + 1)) u) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, map_smul, weyl_comm_pow δ φ hcomm m,
        ← mul_apply_eq_comp δ (δ ^ (m + 1)), ← pow_succ', smul_add, smul_smul]
      have hc : (-1 : k) ^ (m + 1) / ((m + 1).factorial : k) * ((m + 1 : ℕ) : k) =
          -((-1 : k) ^ m / (m.factorial : k)) := by
        have h1 : ((m : k) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        have h2 : (m.factorial : k) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
        rw [Nat.factorial_succ, pow_succ]
        push_cast
        field_simp
      rw [hc, neg_smul]
      abel
  cases N with
  | zero => simp [weylExp]
  | succ m => rw [weylExp_apply, map_sum, key, hu, map_zero, smul_zero]

/-- `weylExp δ φ N u - u ∈ range φ` for `1 ≤ N`. -/
lemma weylExp_sub_mem_range {N : ℕ} (hN : 1 ≤ N) (u : M) :
    weylExp δ φ N u - u ∈ LinearMap.range φ := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  rw [weylExp_apply, Finset.sum_range_succ']
  simp only [pow_zero, one_apply_eq_self, Nat.factorial_zero, Nat.cast_one, div_one, one_smul,
    add_sub_cancel_right]
  refine Submodule.sum_mem _ fun j _ ↦
    ⟨((-1 : k) ^ (j + 1) / ((j + 1).factorial : k)) • (φ ^ j) ((δ ^ (j + 1)) u), ?_⟩
  rw [map_smul, ← mul_apply_eq_comp φ (φ ^ j), ← pow_succ']

end Weyl

namespace GradedDeletedData

variable {k : Type u} [Field k] (S : GradedDeletedData.{u, v} k)

/-- The kernel subcomplex `K^n = ker (δ_n) ≤ D^n` of the connecting map. -/
def kerConn (n : ℕ) : Submodule k (S.deletedSub n) := LinearMap.ker (S.connectingMap n)

/-- The deleted differential preserves `ker δ`. -/
lemma deletedDiff_mem_kerConn {n : ℕ} {x : S.deletedSub n} (hx : x ∈ S.kerConn n) :
    S.deletedDiff n x ∈ S.kerConn (n + 1) := by
  have hx' : S.connectingMap n x = 0 := hx
  change S.connectingMap (n + 1) (S.deletedDiff n x) = 0
  rw [← S.deletedDiff_comp_connectingMap, hx', map_zero]

/-- The differential of the kernel subcomplex `K = ker δ`. -/
def kerConnDiff (n : ℕ) : S.kerConn n →ₗ[k] S.kerConn (n + 1) :=
  (S.deletedDiff n).restrict fun _ hx ↦ S.deletedDiff_mem_kerConn hx

/-- On the deleted subcomplex, `θ` is a left inverse of `Δ`. -/
lemma θ_Δ_of_mem {n : ℕ} (v : S.deletedSub n) : S.θ n (S.Δ n v.val) = v.val := by
  cases n with
  | zero => exact S.θ_Δ_zero
  | succ m => exact S.mem_deletedSub_iff_proj_eq.mp v.prop

/-- Uniqueness of the decomposition `C^{n+1} = D^{n+1} ⊕ Δ D^n`. -/
lemma decomp_unique {n : ℕ} {a b : S.deletedSub (n + 1)} {v w : S.deletedSub n}
    (h : a.val + S.Δ n v.val = b.val + S.Δ n w.val) : a = b ∧ v = w := by
  have hθ := congrArg (S.θ n) h
  rw [map_add, map_add, S.mem_deletedSub_succ_iff_θ_eq_zero.mp a.prop,
    S.mem_deletedSub_succ_iff_θ_eq_zero.mp b.prop, zero_add, zero_add, S.θ_Δ_of_mem,
    S.θ_Δ_of_mem] at hθ
  have hvw : v = w := Subtype.ext hθ
  subst hvw
  exact ⟨Subtype.ext (add_right_cancel h), rfl⟩

/-- Existence of the decomposition `C^{n+1} = D^{n+1} ⊕ Δ D^n`. -/
lemma exists_decomp {n : ℕ} (x : S.C (n + 1)) :
    ∃ (x₁ : S.deletedSub (n + 1)) (x₂ : S.deletedSub n), x = x₁.val + S.Δ n x₂.val :=
  ⟨⟨_, x, rfl⟩, ⟨_, S.θ_mem_deletedSub x⟩, (S.proj_add_Δ_θ x).symm⟩

/-- In degree `0`, every cochain lies in the deleted subcomplex. -/
lemma exists_deletedSub_zero (x : S.C 0) : ∃ x₁ : S.deletedSub 0, x = x₁.val :=
  ⟨⟨x, x, S.proj_zero_eq_id x⟩, rfl⟩

/-- The differential in cone form: `d (c₁ + Δ c₂) = D c₁ + Δ (δ c₁ - D c₂)`. -/
lemma d_add_Δ {n : ℕ} (c₁ : S.deletedSub (n + 1)) (c₂ : S.deletedSub n) :
    S.d (n + 1) (c₁.val + S.Δ n c₂.val) = (S.deletedDiff (n + 1) c₁).val +
      S.Δ (n + 1) (S.connectingMap (n + 1) c₁ - S.deletedDiff n c₂).val := by
  rw [map_add, S.d_eq_deletedDiff_add_Δ_connecting c₁, S.d_Δ,
    S.d_eq_deletedDiff_add_Δ_connecting c₂, map_add, S.Δ_Δ, Submodule.coe_sub, map_sub]
  abel

/-- A `K`-cocycle is a `D`-cocycle. -/
lemma deletedDiff_eq_zero_of_mem_ker {p : ℕ} (y : LinearMap.ker (S.kerConnDiff p)) :
    S.deletedDiff p y.val.val = 0 :=
  congrArg Subtype.val (LinearMap.mem_ker.mp y.prop)

/-- The inclusion `K ≤ D ≤ C` on cocycles. -/
def kerConnCocycleIncl (p : ℕ) : LinearMap.ker (S.kerConnDiff p) →ₗ[k] S.totalCocycles p where
  toFun y := ⟨y.val.val.val, by
    have hδ : S.connectingMap p y.val.val = 0 := y.val.prop
    change S.d p y.val.val.val = 0
    rw [S.d_eq_deletedDiff_add_Δ_connecting, S.deletedDiff_eq_zero_of_mem_ker, hδ]
    simp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The map `H^p(ker δ) → H^p(C)` induced by the inclusion `ker δ ≤ D ≤ C`. -/
def kerConnCohomToTotal (p : ℕ) : GradedCohom S.kerConnDiff p →ₗ[k] S.TotalCohom p :=
  Submodule.mapQ _ _ (S.kerConnCocycleIncl p) (by
    intro y hy
    cases p with
    | zero =>
      have hy0 : y.val = 0 := (Submodule.mem_bot k).mp (Submodule.mem_comap.mp hy)
      rw [Submodule.mem_comap]
      change y.val.val.val ∈ (⊥ : Submodule k (S.C 0))
      rw [hy0]
      exact Submodule.zero_mem _
    | succ n =>
      obtain ⟨c, hc⟩ := Submodule.mem_comap.mp hy
      rw [Submodule.mem_comap]
      change y.val.val.val ∈ LinearMap.range (S.d n)
      refine ⟨c.val.val, ?_⟩
      have hδ : S.connectingMap n c.val = 0 := c.prop
      have hc' : S.kerConnDiff n c = y.val := hc
      rw [S.d_eq_deletedDiff_add_Δ_connecting, hδ, ← hc']
      simp only [Submodule.coe_zero, map_zero, add_zero]
      rfl)

/-- The map `H^p(ker δ) → H^p(C)` is injective when `δ` is surjective in degrees `< p`. -/
lemma kerConnCohomToTotal_injective (p : ℕ)
    (hsurj : ∀ n < p, Function.Surjective (S.connectingMap n)) :
    Function.Injective (S.kerConnCohomToTotal p) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [kerConnCohomToTotal, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hz
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  cases p with
  | zero =>
    have hy : y.val.val.val = 0 := (Submodule.mem_bot k).mp (Submodule.mem_comap.mp hz)
    exact (Submodule.mem_bot k).mpr (Subtype.ext (Subtype.ext hy))
  | succ n =>
    obtain ⟨c, hc⟩ := Submodule.mem_comap.mp hz
    change S.d n c = y.val.val.val at hc
    change y.val ∈ LinearMap.range (S.kerConnDiff n)
    cases n with
    | zero =>
      obtain ⟨c₁, rfl⟩ := S.exists_deletedSub_zero c
      have h := S.d_eq_deletedDiff_add_Δ_connecting c₁
      rw [hc] at h
      obtain ⟨hD, hδ⟩ := S.decomp_unique (a := y.val.val) (b := S.deletedDiff 0 c₁)
        (w := S.connectingMap 0 c₁) (v := 0) (by rw [← h]; simp)
      exact ⟨⟨c₁, LinearMap.mem_ker.mpr hδ.symm⟩, Subtype.ext hD.symm⟩
    | succ m =>
      obtain ⟨c₁, c₂, rfl⟩ := S.exists_decomp c
      rw [S.d_add_Δ] at hc
      obtain ⟨hD, hδ⟩ := S.decomp_unique (b := y.val.val) (w := 0) (by rw [hc]; simp)
      obtain ⟨w, hw⟩ := hsurj m (by omega) c₂
      refine ⟨⟨c₁ - S.deletedDiff m w, LinearMap.mem_ker.mpr ?_⟩, Subtype.ext ?_⟩
      · rw [map_sub, ← S.deletedDiff_comp_connectingMap, hw]
        exact hδ
      · change S.deletedDiff (m + 1) (c₁ - S.deletedDiff m w) = y.val.val
        rw [map_sub, S.deletedDiff_sq, sub_zero, hD]

/-- The map `H^p(ker δ) → H^p(C)` is surjective when `δ` is surjective in degrees `< p`. -/
lemma kerConnCohomToTotal_surjective (p : ℕ)
    (hsurj : ∀ n < p, Function.Surjective (S.connectingMap n)) :
    Function.Surjective (S.kerConnCohomToTotal p) := by
  intro z
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have hx' : S.d p x = 0 := hx
  cases p with
  | zero =>
    obtain ⟨x₁, rfl⟩ := S.exists_deletedSub_zero x
    have h := S.d_eq_deletedDiff_add_Δ_connecting x₁
    rw [hx'] at h
    obtain ⟨hD, hδ⟩ := S.decomp_unique (a := S.deletedDiff 0 x₁) (b := 0)
      (v := S.connectingMap 0 x₁) (w := 0) (by rw [← h]; simp)
    refine ⟨Submodule.Quotient.mk ⟨⟨x₁, LinearMap.mem_ker.mpr hδ⟩,
      LinearMap.mem_ker.mpr (Subtype.ext hD)⟩, ?_⟩
    rw [kerConnCohomToTotal, Submodule.mapQ_apply]
    rfl
  | succ n =>
    obtain ⟨x₁, x₂, rfl⟩ := S.exists_decomp x
    rw [S.d_add_Δ] at hx'
    obtain ⟨hD, hδ⟩ := S.decomp_unique (b := 0) (w := 0) (by rw [hx']; simp)
    obtain ⟨w, hw⟩ := hsurj n (by omega) x₂
    have hy₀δ : S.connectingMap (n + 1) (x₁ - S.deletedDiff n w) = 0 := by
      rw [map_sub, ← S.deletedDiff_comp_connectingMap, hw]
      exact hδ
    have hy₀D : S.deletedDiff (n + 1) (x₁ - S.deletedDiff n w) = 0 := by
      rw [map_sub, S.deletedDiff_sq, sub_zero, hD]
    refine ⟨Submodule.Quotient.mk ⟨⟨x₁ - S.deletedDiff n w, LinearMap.mem_ker.mpr hy₀δ⟩,
      LinearMap.mem_ker.mpr (Subtype.ext hy₀D)⟩, ?_⟩
    rw [kerConnCohomToTotal, Submodule.mapQ_apply, Submodule.Quotient.eq, Submodule.mem_comap]
    change _ ∈ LinearMap.range (S.d n)
    refine ⟨-w.val, ?_⟩
    change S.d n (-w.val) = (x₁ - S.deletedDiff n w).val - (x₁.val + S.Δ n x₂.val)
    rw [map_neg, S.d_eq_deletedDiff_add_Δ_connecting w, hw, Submodule.coe_sub]
    abel

/-- **Cone lemma**: if `δ_n` is surjective for every `n < p`, then `H^p(C) ≃ H^p(ker δ)`, induced
by the inclusion `ker δ ≤ D ≤ C`. -/
noncomputable def totalCohomEquivKerConn (p : ℕ)
    (hsurj : ∀ n < p, Function.Surjective (S.connectingMap n)) :
    S.TotalCohom p ≃ₗ[k] GradedCohom S.kerConnDiff p :=
  (LinearEquiv.ofBijective (S.kerConnCohomToTotal p)
    ⟨S.kerConnCohomToTotal_injective p hsurj, S.kerConnCohomToTotal_surjective p hsurj⟩).symm

end GradedDeletedData

namespace GradedSingletonData

variable {k : Type u} [Field k] (S : GradedSingletonData.{u, v} k)

/-- Chain-level Weyl relation `δ φ - φ δ = 1` on the deleted subcomplex. -/
lemma connectingMap_φDel_sub (n : ℕ) (x : S.deletedSub n) :
    S.connectingMap n (S.φDel n x) - S.φDel n (S.connectingMap n x) = x := by
  apply Subtype.ext
  change S.θ n (S.d n (S.φ n x.val)) - S.φ n (S.θ n (S.d n x.val)) = x.val
  have hθφ : S.φ n (S.θ n (S.d n x.val)) = S.θ n (S.φ (n + 1) (S.d n x.val)) :=
    (LinearMap.congr_fun (S.θCompφ n) (S.d n x.val)).symm
  have hcomm : S.d n (S.φ n x.val) - S.φ (n + 1) (S.d n x.val) = S.Δ n x.val :=
    LinearMap.congr_fun (S.ΔEqComm n) x.val
  rw [hθφ, ← map_sub, hcomm]
  exact S.mem_deletedSub_iff_proj_eq.mp x.prop

/-- A *constant-term projection* on the deleted subcomplex: an idempotent `π` killing `range φ`,
complementary to `range φ`, commuting with the deleted differential, whose range is
`δ`-stable, and such that `δ` is locally nilpotent (uniformly on `range π`). -/
structure ConstTermData where
  /-- The projection `π_n : D^n → D^n`. -/
  π : ∀ n, S.deletedSub n →ₗ[k] S.deletedSub n
  /-- `π` is idempotent. -/
  π_π : ∀ n x, π n (π n x) = π n x
  /-- `π ∘ φ = 0`. -/
  π_φ : ∀ n x, π n (S.φDel n x) = 0
  /-- `x - π x ∈ range φ`. -/
  split : ∀ n x, ∃ y, x = π n x + S.φDel n y
  /-- `π` commutes with the deleted differential. -/
  π_diff : ∀ n x, π (n + 1) (S.deletedDiff n x) = S.deletedDiff n (π n x)
  /-- `range π` is stable under `δ`. -/
  π_conn : ∀ n x, π n (S.connectingMap n (π n x)) = S.connectingMap n (π n x)
  /-- `δ` is locally nilpotent on `D^n`. -/
  nil : ∀ n x, ∃ N, (S.connectingMap n ^ N) x = 0
  /-- `δ` is uniformly nilpotent on `range π_n`. -/
  nilConst : ∀ n, ∃ N, ∀ x, (S.connectingMap n ^ N) (π n x) = 0

variable {S} (T : S.ConstTermData)

/-- The constant-term subcomplex `range π ≤ D`. -/
def ConstTermData.constSub (n : ℕ) : Submodule k (S.deletedSub n) := LinearMap.range (T.π n)

/-- The deleted differential preserves `range π`. -/
lemma ConstTermData.deletedDiff_mem_constSub {n : ℕ} {x : S.deletedSub n}
    (hx : x ∈ T.constSub n) : S.deletedDiff n x ∈ T.constSub (n + 1) := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨S.deletedDiff n y, T.π_diff n y⟩

/-- The differential of the constant-term subcomplex. -/
def ConstTermData.constDiff (n : ℕ) : T.constSub n →ₗ[k] T.constSub (n + 1) :=
  (S.deletedDiff n).restrict fun _ hx ↦ T.deletedDiff_mem_constSub hx

include T in
/-- `δ` is surjective in every degree (from the Weyl relation and local nilpotency). -/
lemma ConstTermData.connectingMap_surjective [CharZero k] (n : ℕ) :
    Function.Surjective (S.connectingMap n) := by
  intro x
  obtain ⟨N, hN⟩ := T.nil n x
  exact LinearMap.mem_range.mp (weyl_mem_range _ _ (S.connectingMap_φDel_sub n) hN)

/-- The restriction `ker δ → range π` of `π`. -/
def ConstTermData.kerConnToConst (n : ℕ) : S.kerConn n →ₗ[k] T.constSub n :=
  ((T.π n).comp (S.kerConn n).subtype).codRestrict (T.constSub n) fun x ↦
    LinearMap.mem_range_self (T.π n) x.val

/-- `π : ker δ → range π` is injective. -/
lemma ConstTermData.kerConnToConst_injective [CharZero k] (n : ℕ) :
    Function.Injective (T.kerConnToConst n) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  have hπ : T.π n x.val = 0 := congrArg Subtype.val hx
  obtain ⟨y, hy⟩ := T.split n x.val
  rw [hπ, zero_add] at hy
  obtain ⟨N, hN⟩ := T.nil n y
  have hδ : S.connectingMap n (S.φDel n y) = 0 := by rw [← hy]; exact x.prop
  have hy0 := weyl_eq_zero _ _ (S.connectingMap_φDel_sub n) hN hδ
  apply Subtype.ext
  rw [hy, hy0, map_zero]
  rfl

/-- `π : ker δ → range π` is surjective. -/
lemma ConstTermData.kerConnToConst_surjective [CharZero k] (n : ℕ) :
    Function.Surjective (T.kerConnToConst n) := by
  rintro ⟨_, u₀, rfl⟩
  obtain ⟨N, hN⟩ := T.nilConst n
  have hu : (S.connectingMap n ^ (N + 1)) (T.π n u₀) = 0 := by
    rw [pow_succ', mul_apply_eq_comp, hN, map_zero]
  obtain ⟨z, hz⟩ := weylExp_sub_mem_range (S.connectingMap n) (S.φDel n)
    (Nat.le_add_left 1 N) (T.π n u₀)
  refine ⟨⟨weylExp (S.connectingMap n) (S.φDel n) (N + 1) (T.π n u₀),
    delta_weylExp _ _ (S.connectingMap_φDel_sub n) hu⟩, Subtype.ext ?_⟩
  change T.π n (weylExp (S.connectingMap n) (S.φDel n) (N + 1) (T.π n u₀)) = T.π n u₀
  rw [eq_add_of_sub_eq' hz.symm, map_add, T.π_π, T.π_φ, add_zero]

/-- **Kashiwara-type splitting**: `π` restricts to a linear equivalence `ker δ ≃ range π`. -/
noncomputable def ConstTermData.kerConnEquivConst [CharZero k] (n : ℕ) :
    S.kerConn n ≃ₗ[k] T.constSub n :=
  LinearEquiv.ofBijective (T.kerConnToConst n)
    ⟨T.kerConnToConst_injective n, T.kerConnToConst_surjective n⟩

/-- `kerConnEquivConst` is `x ↦ π x`. -/
lemma ConstTermData.kerConnEquivConst_apply [CharZero k] (n : ℕ) (x : S.kerConn n) :
    ((T.kerConnEquivConst n x : T.constSub n) : S.deletedSub n) = T.π n x :=
  rfl

/-- `kerConnEquivConst` is a chain map. -/
lemma ConstTermData.kerConnEquivConst_comm [CharZero k] (n : ℕ) (x : S.kerConn n) :
    T.kerConnEquivConst (n + 1) (S.kerConnDiff n x) = T.constDiff n (T.kerConnEquivConst n x) :=
  Subtype.ext (T.π_diff n x.val)

/-- **Lemma 13(2), chain-level form**: over `[CharZero k]`, `H^p(C) ≃ H^p(range π)`. -/
noncomputable def ConstTermData.totalCohomEquivConstCohom [CharZero k] (p : ℕ) :
    S.TotalCohom p ≃ₗ[k] GradedCohom T.constDiff p :=
  (S.totalCohomEquivKerConn p fun n _ ↦ T.connectingMap_surjective n).trans
    (GradedCohom.congr _ _ T.kerConnEquivConst (fun n x ↦ T.kerConnEquivConst_comm n x) p)

end GradedSingletonData

end Hypergraph
