/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.Gysin
public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.CupProduct
public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.GysinShuffle

/-!
# Connecting homomorphism of the Gysin exact sequence via cup product

For a 1-dimensional central ideal `I = R · z ⊆ LieAlgebra.center R L` acting trivially on `M`
with splitting `s : CentralLineSplitting I`, defines the extension 2-cocycle
`s.extensionTwoCocycle : cochain R (L ⧸ I) (TrivialLieModule R (L ⧸ I) R) 2` and proves that the
connecting homomorphism of `gysinShortExact M s` coincides with cupping by `-s.extensionTwoCocycle`:

* `LieModule.Cohomology.CentralLineSplitting.extensionTwoCocycle`
* `LieModule.Cohomology.CentralLineSplitting.extensionTwoCocycle_isCocycle`
* `LieModule.Cohomology.cupExtCocycle`
* `LieModule.Cohomology.ceDifferential_wedgePsi`
* `LieModule.Cohomology.gysinShiftedHomologyIso`
* `LieModule.Cohomology.gysinCupHom`
* `LieModule.Cohomology.gysin_connecting_eq_cup`
-/

@[expose] public section

universe u v

namespace LieModule.Cohomology

section GysinCup

variable {R : Type u} [CommRing R]
variable {L : Type v} [LieRing L] [LieAlgebra R L]

namespace CentralLineSplitting

variable {I : LieIdeal R L} (s : CentralLineSplitting I)

/-- The extension 2-cocycle `ω(q₁, q₂) = s.ψ ⁅s.sec q₁, s.sec q₂⁆` in `C²(L ⧸ I, R)`. -/
def extensionTwoCocycle : cochain R (L ⧸ I) (TrivialLieModule R (L ⧸ I) R) 2 :=
  let ωFun (v : Fin 2 → L ⧸ I) : R := s.ψ ⁅s.sec (v 0), s.sec (v 1)⁆
  { toFun := ωFun
    map_update_add' := @fun inst v j x y ↦ by
      have : inst = instDecidableEqFin 2 := Subsingleton.elim _ _; subst this
      change s.ψ ⁅s.sec (Function.update v j (x + y) 0),
          s.sec (Function.update v j (x + y) 1)⁆ = _
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), map_add, add_lie]
        rfl
      · simp only [Fin.mk_one, Fin.isValue, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), map_add, lie_add]
        rfl
    map_update_smul' := @fun inst v j r x ↦ by
      have : inst = instDecidableEqFin 2 := Subsingleton.elim _ _; subst this
      change s.ψ ⁅s.sec (Function.update v j (r • x) 0),
          s.sec (Function.update v j (r • x) 1)⁆ = _
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), map_smul, smul_lie]
        rfl
      · simp only [Fin.mk_one, Fin.isValue, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), map_smul, lie_smul]
        rfl
    map_eq_zero_of_eq' := fun v i j hij hne ↦ by
      have hv : v 0 = v 1 := by fin_cases i <;> fin_cases j <;> simp_all
      change s.ψ ⁅s.sec (v 0), s.sec (v 1)⁆ = 0
      rw [hv, lie_self, map_zero] }

@[simp]
lemma extensionTwoCocycle_apply (v : Fin 2 → L ⧸ I) :
    s.extensionTwoCocycle v = s.ψ ⁅s.sec (v 0), s.sec (v 1)⁆ := rfl

/-- The extension 2-cocycle `s.extensionTwoCocycle` is a Chevalley–Eilenberg 2-cocycle. -/
lemma extensionTwoCocycle_isCocycle :
    ceDifferential R (L ⧸ I) (TrivialLieModule R (L ⧸ I) R) 2 s.extensionTwoCocycle = 0 := by
  ext v
  rw [ceDifferential_succ_apply_of_isTrivial]
  change ∑ p : { p : Fin 3 × Fin 3 // p.1 < p.2 }, _ = 0
  have hbij : ∑ p : { p : Fin 3 × Fin 3 // p.1 < p.2 },
        (-1 : ℤ) ^ (p.val.1.val + p.val.2.val) •
          s.extensionTwoCocycle (Matrix.vecCons ⁅v p.val.1, v p.val.2⁆
            (removeTwo p.val.1 p.val.2 p.property v)) =
      (-1 : ℤ) ^ (0 + 1) • s.extensionTwoCocycle (Matrix.vecCons ⁅v 0, v 1⁆
          (removeTwo 0 1 (by decide) v)) +
      (-1 : ℤ) ^ (0 + 2) • s.extensionTwoCocycle (Matrix.vecCons ⁅v 0, v 2⁆
          (removeTwo 0 2 (by decide) v)) +
      (-1 : ℤ) ^ (1 + 2) • s.extensionTwoCocycle (Matrix.vecCons ⁅v 1, v 2⁆
          (removeTwo 1 2 (by decide) v)) := by
    let p01 : { p : Fin 3 × Fin 3 // p.1 < p.2 } := ⟨(0, 1), by decide⟩
    let p02 : { p : Fin 3 × Fin 3 // p.1 < p.2 } := ⟨(0, 2), by decide⟩
    let p12 : { p : Fin 3 × Fin 3 // p.1 < p.2 } := ⟨(1, 2), by decide⟩
    have huniv : (Finset.univ : Finset { p : Fin 3 × Fin 3 // p.1 < p.2 }) = {p01, p02, p12} := by
      ext ⟨⟨a, b⟩, h⟩
      fin_cases a <;> fin_cases b
      · exact absurd h (by decide)
      · simp [p01]
      · simp [p02]
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · simp [p12]
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp [p01, p02, p12, add_assoc]
  rw [hbij]
  have hrm01 : removeTwo (0 : Fin 3) 1 (by decide) v 0 = v 2 := rfl
  have hrm02 : removeTwo (0 : Fin 3) 2 (by decide) v 0 = v 1 := rfl
  have hrm12 : removeTwo (1 : Fin 3) 2 (by decide) v 0 = v 0 := rfl
  have hsec_z : ∀ q : L ⧸ I, ⁅s.z, s.sec q⁆ = 0 := fun q ↦ by
    have hz := s.z_mem_center
    rw [LieModule.mem_maxTrivSubmodule] at hz
    rw [← lie_skew, hz (s.sec q), neg_zero]
  have hterm : ∀ a b c : L ⧸ I,
      s.ψ ⁅s.sec ⁅a, b⁆, s.sec c⁆ = s.ψ ⁅⁅s.sec a, s.sec b⁆, s.sec c⁆ := fun a b c ↦ by
    rw [s.sec_lie, sub_lie, smul_lie, hsec_z c, smul_zero, sub_zero]
  simp only [extensionTwoCocycle_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    hrm01, hrm02, hrm12, hterm]
  change (-1 : ℤ) ^ (0 + 1) • s.ψ ⁅⁅s.sec (v 0), s.sec (v 1)⁆, s.sec (v 2)⁆ +
      (-1 : ℤ) ^ (0 + 2) • s.ψ ⁅⁅s.sec (v 0), s.sec (v 2)⁆, s.sec (v 1)⁆ +
      (-1 : ℤ) ^ (1 + 2) • s.ψ ⁅⁅s.sec (v 1), s.sec (v 2)⁆, s.sec (v 0)⁆ = 0
  simp only [show (-1 : ℤ) ^ (0 + 1) = -1 by decide, show (-1 : ℤ) ^ (0 + 2) = 1 by decide,
    show (-1 : ℤ) ^ (1 + 2) = -1 by decide, zsmul_eq_mul, Int.cast_neg, Int.cast_one,
    neg_one_mul, one_mul]
  rw [← map_neg, ← map_add, ← map_neg, ← map_add]
  have h0 : -⁅⁅s.sec (v 0), s.sec (v 1)⁆, s.sec (v 2)⁆ +
      ⁅⁅s.sec (v 0), s.sec (v 2)⁆, s.sec (v 1)⁆ +
      -⁅⁅s.sec (v 1), s.sec (v 2)⁆, s.sec (v 0)⁆ = 0 := by
    have hj := lie_jacobi (s.sec (v 0)) (s.sec (v 1)) (s.sec (v 2))
    rw [← lie_skew ⁅s.sec (v 0), s.sec (v 1)⁆ (s.sec (v 2)),
      ← lie_skew ⁅s.sec (v 0), s.sec (v 2)⁆ (s.sec (v 1)),
      ← lie_skew ⁅s.sec (v 1), s.sec (v 2)⁆ (s.sec (v 0)),
      ← lie_skew (s.sec (v 0)) (s.sec (v 2))]
    simp only [neg_neg, lie_neg]
    rw [← hj]; abel
  rw [h0, map_zero]

end CentralLineSplitting


section Connecting

variable (M : Type v) [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [LieModule.IsTrivial L M]
variable {I : LieIdeal R L} [LieRingModule (L ⧸ I) M] [LieModule R (L ⧸ I) M]
  [LieModule.IsTrivial (L ⧸ I) M]

/-- Left scalar-multiplication pairing `(r, m) ↦ r • m` on trivial `L ⧸ I`-modules. -/
def trivialSmulPairing :
    TrivialLieModule R (L ⧸ I) R →ₗ[R] M →ₗ[R] M := by
  dsimp only [TrivialLieModule]
  exact LinearMap.lsmul R M

omit [LieRingModule L M] [LieModule R L M] [LieModule.IsTrivial L M] [LieModule R (L ⧸ I) M] in
private lemma trivialSmulPairing_isEquivariant :
    IsEquivariantPairing (L ⧸ I) (trivialSmulPairing (R := R) (L := L) (I := I) M) := by
  intro x r m
  simp [trivial_lie_zero]

/-- Cup product with the extension 2-cocycle `s.extensionTwoCocycle`, mapping
`C^n(L ⧸ I, M) → C^{n+2}(L ⧸ I, M)`. -/
def cupExtCocycle (s : CentralLineSplitting I) (n : ℕ) :
    cochain R (L ⧸ I) M n →ₗ[R] cochain R (L ⧸ I) M (n + 2) where
  toFun β :=
    (cupProduct R (L ⧸ I) (trivialSmulPairing M) 2 n s.extensionTwoCocycle β).domDomCongr
      (finCongr (Nat.add_comm 2 n))
  map_add' β₁ β₂ := by
    ext v; simp [AlternatingMap.domDomCongr_apply, map_add]
  map_smul' r β := by
    ext v; simp [AlternatingMap.domDomCongr_apply, map_smul]

omit [LieRingModule L M] [LieModule R L M] [LieModule.IsTrivial L M] in
/-- `cupExtCocycle` commutes with the Chevalley–Eilenberg differential (degree `+2`). -/
lemma ceDifferential_cupExtCocycle (s : CentralLineSplitting I) (n : ℕ)
    (β : cochain R (L ⧸ I) M n) :
    ceDifferential R (L ⧸ I) M (n + 2) (cupExtCocycle M s n β) =
      cupExtCocycle M s (n + 1) (ceDifferential R (L ⧸ I) M n β) := by
  have hleib := ceDifferential_cupProduct (R := R) (L := L ⧸ I) (trivialSmulPairing M)
    (trivialSmulPairing_isEquivariant M) 2 n s.extensionTwoCocycle β
  rw [s.extensionTwoCocycle_isCocycle, map_zero, LinearMap.zero_apply] at hleib
  ext v
  simp only [cupExtCocycle, LinearMap.coe_mk, AddHom.coe_mk]
  have hd_cong : ∀ {a b : ℕ} (h : a = b) (γ : cochain R (L ⧸ I) M a),
      ceDifferential R (L ⧸ I) M b (γ.domDomCongr (finCongr h)) =
        (ceDifferential R (L ⧸ I) M a γ).domDomCongr (finCongr (congrArg (· + 1) h)) := by
    intro a b h γ; subst h; ext w; rfl
  rw [hd_cong (Nat.add_comm 2 n), AlternatingMap.domDomCongr_apply, hleib]
  simp only [add_apply, AlternatingMap.domDomCongr_apply, show (-1 : ℤ) ^ 2 = 1 by decide,
    one_smul, zero_apply, zero_add]
  exact congrArg _ (funext fun k ↦ congrArg v (Fin.ext (by simp)))

omit [LieRingModule (L ⧸ I) M] [LieModule R (L ⧸ I) M] [LieModule.IsTrivial (L ⧸ I) M] in
/-- Evaluation of `ceDifferential (wedgePsi β)` on lifted vectors `s.sec ∘ v` gives the sum
over sorted pairs `i < j` of `(-1)^{i+j} ω(v i, v j) • β(v̂_{i,j})`. -/
lemma ceDifferential_wedgePsi_comp_sec (s : CentralLineSplitting I) (n : ℕ)
    (β : cochain R (L ⧸ I) M n) :
    (ceDifferential R L M (n + 1) (wedgePsi M s n β)).compLinearMap s.sec =
      - cupExtCocycle M s n β := by
  ext v
  simp only [AlternatingMap.compLinearMap_apply, ceDifferential_succ_apply_of_isTrivial,
    neg_apply, cupExtCocycle, LinearMap.coe_mk, AddHom.coe_mk,
    AlternatingMap.domDomCongr_apply]
  have hterm : ∀ (p : { p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2 }),
      wedgePsi M s n β
        (Matrix.vecCons ⁅s.sec (v p.val.1), s.sec (v p.val.2)⁆
          (removeTwo p.val.1 p.val.2 p.property (s.sec ∘ v))) =
      trivialSmulPairing M (s.extensionTwoCocycle ![v p.val.1, v p.val.2])
        (β (removeTwo p.val.1 p.val.2 p.property v)) := fun p ↦ by
    change ∑ k : Fin (n + 1), (-1 : ℤ) ^ k.val •
      s.ψ (Matrix.vecCons ⁅s.sec (v p.val.1), s.sec (v p.val.2)⁆
        (removeTwo p.val.1 p.val.2 p.property (s.sec ∘ v)) k) •
      β (I.mkQ ∘ k.removeNth (Matrix.vecCons ⁅s.sec (v p.val.1), s.sec (v p.val.2)⁆
        (removeTwo p.val.1 p.val.2 p.property (s.sec ∘ v)))) = _
    rw [Fin.sum_univ_succ]
    have htail : ∀ k : Fin n,
        (-1 : ℤ) ^ k.succ.val •
          s.ψ (Matrix.vecCons ⁅s.sec (v p.val.1), s.sec (v p.val.2)⁆
            (removeTwo p.val.1 p.val.2 p.property (s.sec ∘ v)) k.succ) •
          β (I.mkQ ∘ k.succ.removeNth (Matrix.vecCons ⁅s.sec (v p.val.1), s.sec (v p.val.2)⁆
            (removeTwo p.val.1 p.val.2 p.property (s.sec ∘ v)))) = 0 := fun k ↦ by
      have hψ : s.ψ (Matrix.vecCons ⁅s.sec (v p.val.1), s.sec (v p.val.2)⁆
          (removeTwo p.val.1 p.val.2 p.property (s.sec ∘ v)) k.succ) = 0 := by
        change s.ψ (s.sec _) = 0; exact s.ψ_sec _
      rw [hψ, zero_smul, smul_zero]
    rw [Finset.sum_eq_zero (fun k _ ↦ htail k), add_zero]
    simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero]
    have harg : I.mkQ ∘ (0 : Fin (n + 1)).removeNth
        (Matrix.vecCons ⁅s.sec (v p.val.1), s.sec (v p.val.2)⁆
          (removeTwo p.val.1 p.val.2 p.property (s.sec ∘ v))) =
        removeTwo p.val.1 p.val.2 p.property v := by
      funext k; exact s.mkQ_sec _
    rw [harg]; rfl
  have hlhs_eq :
      ∑ p : { p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2 },
        (-1 : ℤ) ^ (p.val.1.val + p.val.2.val) •
          wedgePsi M s n β
            (Matrix.vecCons ⁅s.sec (v p.val.1), s.sec (v p.val.2)⁆
              (removeTwo p.val.1 p.val.2 p.property (fun i ↦ s.sec (v i)))) =
      ∑ p : { p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2 },
        (-1 : ℤ) ^ (p.val.1.val + p.val.2.val) •
          trivialSmulPairing M (s.extensionTwoCocycle ![v p.val.1, v p.val.2])
            (β (removeTwo p.val.1 p.val.2 p.property v)) :=
    Finset.sum_congr rfl fun p _ ↦ congrArg _ (hterm p)
  rw [hlhs_eq]
  have hcup : cupProduct R (L ⧸ I) (trivialSmulPairing M) 2 n s.extensionTwoCocycle β
        (v ∘ finCongr (Nat.add_comm 2 n)) =
      ∑ p : { p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2 },
        (-1 : ℤ) ^ (p.val.1.val + p.val.2.val - 1) •
          trivialSmulPairing M (s.extensionTwoCocycle ![v p.val.1, v p.val.2])
            (β (removeTwo p.val.1 p.val.2 p.property v)) := by
    simp only [cupProduct, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply]
    change TensorProduct.lift (trivialSmulPairing M)
      ((s.extensionTwoCocycle.domCoprod β).toMultilinearMap
        ((v ∘ finCongr (Nat.add_comm 2 n)) ∘ finSumFinEquiv)) = _
    rw [AlternatingMap.domCoprod_coe, sum_apply, map_sum]
    rw [← Equiv.sum_comp (pairShuffleEquiv n)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change TensorProduct.lift (trivialSmulPairing M)
      (AlternatingMap.domCoprod.summand s.extensionTwoCocycle β (Quotient.mk'' (pairShuffle p))
        ((v ∘ finCongr (Nat.add_comm 2 n)) ∘ finSumFinEquiv)) = _
    simp only [AlternatingMap.domCoprod.summand_mk'', smul_apply,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
      AlternatingMap.coe_multilinearMap, Function.comp_apply]
    change (TensorProduct.lift (trivialSmulPairing M))
      (((Equiv.Perm.sign (pairShuffle p) : ℤˣ) : ℤ) • _) = _
    rw [map_zsmul, TensorProduct.lift.tmul, pairShuffle_sign]
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    congr 1
    have hα : s.extensionTwoCocycle (fun a ↦ v (finCongr (Nat.add_comm 2 n)
        (finSumFinEquiv (pairShuffle p (Sum.inl a))))) =
        s.extensionTwoCocycle ![v p.val.1, v p.val.2] := by
      congr 1; funext a; fin_cases a
      · exact congrArg v (pairShuffle_inl_zero p)
      · exact congrArg v (pairShuffle_inl_one p)
    have hβ : β (fun b ↦ v (finCongr (Nat.add_comm 2 n)
        (finSumFinEquiv (pairShuffle p (Sum.inr b))))) =
        β (removeTwo p.val.1 p.val.2 p.property v) := by
      congr 1; funext b; exact congrArg v (pairShuffle_inr p b)
    exact congrArg₂ (fun a b ↦ trivialSmulPairing M a b) hα hβ
  rw [hcup, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hpow : (-1 : ℤ) ^ (p.val.1.val + p.val.2.val) =
      -((-1 : ℤ) ^ (p.val.1.val + p.val.2.val - 1)) := by
    have hpos : 1 ≤ p.val.1.val + p.val.2.val := by
      have := Fin.lt_def.mp p.property; omega
    conv_lhs => rw [show p.val.1.val + p.val.2.val = (p.val.1.val + p.val.2.val - 1) + 1 by omega,
      pow_succ]
    ring
  rw [hpow, neg_smul]

/-- Explicit coboundary formula for `wedgePsi`:
`d(ψ ∧ mkQ* β) = - ψ ∧ mkQ*(d β) - mkQ*(ω ⌣ β)`. -/
theorem ceDifferential_wedgePsi (s : CentralLineSplitting I) (n : ℕ)
    (β : cochain R (L ⧸ I) M n) :
    ceDifferential R L M (n + 1) (wedgePsi M s n β) =
      - wedgePsi M s (n + 1) (ceDifferential R (L ⧸ I) M n β) -
        (cupExtCocycle M s n β).compLinearMap I.mkQ.toLinearMap := by
  have hd := cochain_decomp_central M s (n + 1) (ceDifferential R L M (n + 1) (wedgePsi M s n β))
  have hι : (interiorProduct s.z (ceDifferential R L M (n + 1) (wedgePsi M s n β))).compLinearMap
        s.sec = - ceDifferential R (L ⧸ I) M n β := by
    rw [interiorProduct_ceDifferential_of_central M s.z_mem_center
      (fun m ↦ trivial_lie_zero L M s.z m) (wedgePsi M s n β),
      interiorProduct_z_wedgePsi]
    ext v
    change - (ceDifferential R L M n (β.compLinearMap I.mkQ.toLinearMap) (s.sec ∘ v)) =
      - ceDifferential R (L ⧸ I) M n β v
    congr 1
    cases n with
    | zero => simp [ceDifferential_zero_apply, trivial_lie_zero]
    | succ m =>
      simp only [ceDifferential_succ_apply_of_isTrivial, AlternatingMap.compLinearMap_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      congr 2; funext k; cases k using Fin.cases with
      | zero =>
        change I.mkQ ⁅s.sec (v p.val.1), s.sec (v p.val.2)⁆ = ⁅v p.val.1, v p.val.2⁆
        rw [LieHom.map_lie, s.mkQ_sec, s.mkQ_sec]
      | succ l => exact s.mkQ_sec _
  rw [hι, ceDifferential_wedgePsi_comp_sec M s n β] at hd
  have hneg1 : wedgePsi M s (n + 1) (-ceDifferential R (L ⧸ I) M n β) =
      -wedgePsi M s (n + 1) (ceDifferential R (L ⧸ I) M n β) := map_neg _ _
  have hneg2 : (-cupExtCocycle M s n β).compLinearMap I.mkQ.toLinearMap =
      -(cupExtCocycle M s n β).compLinearMap I.mkQ.toLinearMap := by ext v; rfl
  rw [hneg1, hneg2, ← sub_eq_add_neg] at hd
  exact hd

open CategoryTheory in
/-- Degree-`0` equivalence `H^1(C•(L ⧸ I, M)[-1]) ≃ₗ[R] H^0(L ⧸ I, M)`. -/
noncomputable def gysinShiftedHomologyZeroEquiv (I : LieIdeal R L)
    [LieRingModule (L ⧸ I) M] [LieModule R (L ⧸ I) M] :
    (LinearMap.ker ((shiftedQuotComplex M I).sc' 0 1 2).g.hom ⧸
        LinearMap.range ((shiftedQuotComplex M I).sc' 0 1 2).moduleCatToCycles) ≃ₗ[R]
      (LinearMap.ker ((ceCochainComplex R (L ⧸ I) M).sc' ((ComplexShape.up ℕ).prev 0) 0 1).g.hom ⧸
        LinearMap.range
          ((ceCochainComplex R (L ⧸ I) M).sc'
            ((ComplexShape.up ℕ).prev 0) 0 1).moduleCatToCycles) :=
  by
  let S₁ := (shiftedQuotComplex M I).sc' 0 1 2
  let S₂ := (ceCochainComplex R (L ⧸ I) M).sc' ((ComplexShape.up ℕ).prev 0) 0 1
  have hker : LinearMap.ker S₁.g.hom = LinearMap.ker S₂.g.hom := by
    apply Submodule.ext; intro α
    have hg₁ : S₁.g.hom α = -ceDifferential R (L ⧸ I) M 0 α := by
      change (((shiftedQuotComplex M I).d 1 2).hom) α = _
      rw [shiftedQuotComplex_d_succ]; rfl
    have hg₂ : S₂.g.hom α = ceDifferential R (L ⧸ I) M 0 α := by
      change (((ceCochainComplex R (L ⧸ I) M).d 0 1).hom) α = _
      rw [ceCochainComplex_d]; rfl
    change S₁.g.hom α = 0 ↔ S₂.g.hom α = 0
    rw [hg₁, hg₂]; exact neg_eq_zero
  have hr₁ : LinearMap.range S₁.moduleCatToCycles = ⊥ := by
    apply Submodule.ext; rintro ⟨α, _⟩
    simp only [LinearMap.mem_range, Submodule.mem_bot]
    constructor
    · rintro ⟨x, hx⟩; apply Subtype.ext
      have hf : S₁.f.hom x = 0 := by
        change (((shiftedQuotComplex M I).d 0 1).hom) x = 0
        rw [shiftedQuotComplex_d_zero]; rfl
      exact (congrArg Subtype.val hx).symm.trans hf
    · intro h0; exact ⟨0, by rw [map_zero]; exact h0.symm⟩
  have hr₂ : LinearMap.range S₂.moduleCatToCycles = ⊥ := by
    apply Submodule.ext; rintro ⟨α, _⟩
    simp only [LinearMap.mem_range, Submodule.mem_bot]
    constructor
    · rintro ⟨x, hx⟩; apply Subtype.ext
      have hf : S₂.f.hom x = 0 := by
        change (((ceCochainComplex R (L ⧸ I) M).d ((ComplexShape.up ℕ).prev 0) 0).hom) x = 0
        rw [(ceCochainComplex R (L ⧸ I) M).shape _ _
          (show ¬(ComplexShape.up ℕ).Rel ((ComplexShape.up ℕ).prev 0) 0 by simp)]
        rfl
      exact (congrArg Subtype.val hx).symm.trans hf
    · intro h0; exact ⟨0, by rw [map_zero]; exact h0.symm⟩
  let fwd : LinearMap.ker S₁.g.hom →ₗ[R] LinearMap.ker S₂.g.hom :=
    { toFun := fun x ↦ ⟨x.val, hker ▸ x.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let bwd : LinearMap.ker S₂.g.hom →ₗ[R] LinearMap.ker S₁.g.hom :=
    { toFun := fun x ↦ ⟨x.val, hker.symm ▸ x.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact
    { toFun := Submodule.liftQ _
        ((Submodule.mkQ (LinearMap.range S₂.moduleCatToCycles)).comp fwd) fun x hx ↦ by
          rw [hr₁, Submodule.mem_bot] at hx; subst hx; simp
      invFun := Submodule.liftQ _
        ((Submodule.mkQ (LinearMap.range S₁.moduleCatToCycles)).comp bwd) fun x hx ↦ by
          rw [hr₂, Submodule.mem_bot] at hx; subst hx; simp
      left_inv := fun x ↦ by induction x using Quotient.inductionOn; rfl
      right_inv := fun x ↦ by induction x using Quotient.inductionOn; rfl
      map_add' := fun x y ↦ by
        induction x using Quotient.inductionOn
        induction y using Quotient.inductionOn
        rfl
      map_smul' := fun r x ↦ by
        induction x using Quotient.inductionOn
        rfl }

open CategoryTheory in
/-- Auxiliary degree-`0` shift isomorphism `H^1(C•(L ⧸ I, M)[-1]) ≅ H^0(L ⧸ I, M)`. -/
noncomputable def gysinShiftedHomologyIsoZero (I : LieIdeal R L)
    [LieRingModule (L ⧸ I) M] [LieModule R (L ⧸ I) M] :
    (shiftedQuotComplex M I).homology 1 ≅ ceCohomology R (L ⧸ I) M 0 :=
  ShortComplex.homologyMapIso
      ((shiftedQuotComplex M I).isoSc' 0 1 2 (by simp) (by simp)) ≪≫
    ((shiftedQuotComplex M I).sc' 0 1 2).moduleCatHomologyIso ≪≫
    (gysinShiftedHomologyZeroEquiv M I).toModuleIso ≪≫
    ((ceCochainComplex R (L ⧸ I) M).sc'
      ((ComplexShape.up ℕ).prev 0) 0 1).moduleCatHomologyIso.symm ≪≫
    (ShortComplex.homologyMapIso
      ((ceCochainComplex R (L ⧸ I) M).isoSc' ((ComplexShape.up ℕ).prev 0) 0 1 rfl (by simp))).symm

open CategoryTheory in
/-- Auxiliary short-complex isomorphism for `gysinShiftedHomologyIso`. -/
noncomputable def gysinShiftedHomologySuccScIso (I : LieIdeal R L)
    [LieRingModule (L ⧸ I) M] [LieModule R (L ⧸ I) M] (q : ℕ) :
    (shiftedQuotComplex M I).sc' (q + 1) (q + 2) (q + 3) ≅
      (ceCochainComplex R (L ⧸ I) M).sc' q (q + 1) (q + 2) :=
  ShortComplex.isoMk
    (LinearEquiv.neg R (M := cochain R (L ⧸ I) M q)).toModuleIso
    (Iso.refl (ModuleCat.of R (cochain R (L ⧸ I) M (q + 1))))
    (LinearEquiv.neg R (M := cochain R (L ⧸ I) M (q + 2))).toModuleIso
    (by
      change (LinearEquiv.neg R (M := cochain R (L ⧸ I) M q)).toModuleIso.hom ≫
          (ceCochainComplex R (L ⧸ I) M).d q (q + 1) =
        (shiftedQuotComplex M I).d (q + 1) (q + 2) ≫
          (Iso.refl (ModuleCat.of R (cochain R (L ⧸ I) M (q + 1)))).hom
      rw [shiftedQuotComplex_d_succ, ceCochainComplex_d]
      apply ModuleCat.hom_ext; refine LinearMap.ext fun α ↦ ?_
      change ceDifferential R (L ⧸ I) M q (-α) = -ceDifferential R (L ⧸ I) M q α
      exact map_neg _ _)
    (by
      change (Iso.refl (ModuleCat.of R (cochain R (L ⧸ I) M (q + 1)))).hom ≫
          (ceCochainComplex R (L ⧸ I) M).d (q + 1) (q + 2) =
        (shiftedQuotComplex M I).d (q + 2) (q + 3) ≫
          (LinearEquiv.neg R (M := cochain R (L ⧸ I) M (q + 2))).toModuleIso.hom
      rw [shiftedQuotComplex_d_succ, ceCochainComplex_d]
      apply ModuleCat.hom_ext; refine LinearMap.ext fun α ↦ ?_
      change ceDifferential R (L ⧸ I) M (q + 1) α = -(-ceDifferential R (L ⧸ I) M (q + 1) α)
      rw [neg_neg])

open CategoryTheory in
/-- Identification `H^{p+1}(C•(L ⧸ I, M)[-1]) ≅ H^p(L ⧸ I, M)` for the shifted quotient complex
in the Gysin exact sequence. -/
noncomputable def gysinShiftedHomologyIso (I : LieIdeal R L)
    [LieRingModule (L ⧸ I) M] [LieModule R (L ⧸ I) M] : ∀ p : ℕ,
    (shiftedQuotComplex M I).homology (p + 1) ≅ ceCohomology R (L ⧸ I) M p
  | 0 => gysinShiftedHomologyIsoZero M I
  | q + 1 =>
    ShortComplex.homologyMapIso
      ((shiftedQuotComplex M I).isoSc' (q + 1) (q + 2) (q + 3) (by simp) (by simp)) ≪≫
    ShortComplex.homologyMapIso (gysinShiftedHomologySuccScIso M I q) ≪≫
    (ShortComplex.homologyMapIso
      ((ceCochainComplex R (L ⧸ I) M).isoSc' q (q + 1) (q + 2) (by simp) (by simp))).symm

open CategoryTheory in
omit [LieRingModule L M] [LieModule R L M] [LieModule.IsTrivial L M] in
private lemma gysinShiftedHomologyIso_hom_cyclesMk (I : LieIdeal R L)
    [LieRingModule (L ⧸ I) M] [LieModule R (L ⧸ I) M] (p : ℕ)
    (β : cochain R (L ⧸ I) M p)
    (hβ₁ : (forget₂ (ModuleCat.{v} R) Ab).map
      ((shiftedQuotComplex M I).d (p + 1) (p + 2)) β = 0)
    (hβ₂ : (forget₂ (ModuleCat.{v} R) Ab).map
      ((ceCochainComplex R (L ⧸ I) M).d p (p + 1)) β = 0) :
    (forget₂ (ModuleCat.{v} R) Ab).map (gysinShiftedHomologyIso M I p).hom
        ((forget₂ (ModuleCat.{v} R) Ab).map ((shiftedQuotComplex M I).homologyπ (p + 1))
          ((shiftedQuotComplex M I).cyclesMk β (p + 2) (by simp) hβ₁)) =
      (forget₂ (ModuleCat.{v} R) Ab).map ((ceCochainComplex R (L ⧸ I) M).homologyπ p)
        ((ceCochainComplex R (L ⧸ I) M).cyclesMk β (p + 1) (by simp) hβ₂) := by
  have hπnat : ∀ {A B : ShortComplex (ModuleCat.{v} R)} (φ : A ⟶ B) (x),
      (forget₂ (ModuleCat.{v} R) Ab).map (ShortComplex.homologyMap φ)
          ((forget₂ (ModuleCat.{v} R) Ab).map A.homologyπ x) =
        (forget₂ (ModuleCat.{v} R) Ab).map B.homologyπ
          ((forget₂ (ModuleCat.{v} R) Ab).map (ShortComplex.cyclesMap φ) x) :=
    fun φ x ↦ by
      have hc := ConcreteCategory.congr_hom ((forget₂ (ModuleCat.{v} R) Ab).congr_map
        (ShortComplex.homologyπ_naturality φ)) x
      simpa only [Functor.map_comp, ConcreteCategory.comp_apply] using hc
  have hi : ∀ {A B : ShortComplex (ModuleCat.{v} R)} (φ : A ⟶ B) (x),
      (forget₂ (ModuleCat.{v} R) Ab).map B.iCycles
          ((forget₂ (ModuleCat.{v} R) Ab).map (ShortComplex.cyclesMap φ) x) =
        (forget₂ (ModuleCat.{v} R) Ab).map φ.τ₂
          ((forget₂ (ModuleCat.{v} R) Ab).map A.iCycles x) := fun φ x ↦ by
    have hc := ConcreteCategory.congr_hom ((forget₂ (ModuleCat.{v} R) Ab).congr_map
      (ShortComplex.cyclesMap_i φ)) x
    simpa only [Functor.map_comp, ConcreteCategory.comp_apply] using hc
  cases p with
  | zero =>
    let S₁ := (shiftedQuotComplex M I).sc' 0 1 2
    let S₂ := (ceCochainComplex R (L ⧸ I) M).sc' ((ComplexShape.up ℕ).prev 0) 0 1
    have h1 : β ∈ LinearMap.ker S₁.g.hom := hβ₁
    have h2 : β ∈ LinearMap.ker S₂.g.hom := hβ₂
    change (forget₂ (ModuleCat.{v} R) Ab).map (gysinShiftedHomologyIsoZero M I).hom _ = _
    simp only [gysinShiftedHomologyIsoZero, Iso.trans_hom, ShortComplex.homologyMapIso_hom,
      Functor.map_comp, ConcreteCategory.comp_apply]
    have hiso1 : (forget₂ (ModuleCat.{v} R) Ab).map
          (ShortComplex.homologyMap
            ((shiftedQuotComplex M I).isoSc' 0 1 2 (by simp) (by simp)).hom)
          ((forget₂ (ModuleCat.{v} R) Ab).map ((shiftedQuotComplex M I).homologyπ 1)
            ((shiftedQuotComplex M I).cyclesMk β 2 (by simp) hβ₁)) =
        (forget₂ (ModuleCat.{v} R) Ab).map S₁.homologyπ (S₁.cyclesMk β h1) := by
      refine (hπnat ((shiftedQuotComplex M I).isoSc' 0 1 2 (by simp) (by simp)).hom _).trans ?_
      congr 1
      apply (ModuleCat.mono_iff_injective S₁.iCycles).mp inferInstance
      exact (hi _ _).trans ((congrArg _
        ((shiftedQuotComplex M I).i_cyclesMk (i := 1) β 2 (by simp) hβ₁)).trans
        (S₁.i_cyclesMk β h1).symm)
    have hiso2 : (forget₂ (ModuleCat.{v} R) Ab).map
          (ShortComplex.homologyMap
            ((ceCochainComplex R (L ⧸ I) M).isoSc' ((ComplexShape.up ℕ).prev 0) 0 1 rfl
              (by simp)).inv)
          ((forget₂ (ModuleCat.{v} R) Ab).map S₂.homologyπ (S₂.cyclesMk β h2)) =
        (forget₂ (ModuleCat.{v} R) Ab).map ((ceCochainComplex R (L ⧸ I) M).homologyπ 0)
          ((ceCochainComplex R (L ⧸ I) M).cyclesMk β 1 (by simp) hβ₂) := by
      refine (hπnat _ _).trans ?_
      congr 1
      apply (ModuleCat.mono_iff_injective
        ((ceCochainComplex R (L ⧸ I) M).iCycles 0)).mp inferInstance
      exact (hi _ _).trans ((congrArg _ (S₂.i_cyclesMk β h2)).trans
        ((ceCochainComplex R (L ⧸ I) M).i_cyclesMk β 1 (by simp) hβ₂).symm)
    rw [hiso1]
    have hπ₁ : (forget₂ (ModuleCat.{v} R) Ab).map S₁.moduleCatHomologyIso.hom
          ((forget₂ (ModuleCat.{v} R) Ab).map S₁.homologyπ (S₁.cyclesMk β h1)) =
        Submodule.Quotient.mk ⟨β, h1⟩ := by
      have hc := ConcreteCategory.congr_hom ((forget₂ (ModuleCat.{v} R) Ab).congr_map
        S₁.π_moduleCatCyclesIso_hom) (S₁.cyclesMk β h1)
      simp only [Functor.map_comp, ConcreteCategory.comp_apply] at hc
      have hk : S₁.moduleCatCyclesIso.hom (S₁.cyclesMk β h1) = ⟨β, h1⟩ :=
        Subtype.ext ((ConcreteCategory.congr_hom S₁.moduleCatCyclesIso_hom_i _).trans
          (S₁.i_cyclesMk β h1))
      exact hc.trans (congrArg (fun t ↦
        (forget₂ (ModuleCat.{v} R) Ab).map S₁.moduleCatLeftHomologyData.π t) hk)
    have hπ₂ : (forget₂ (ModuleCat.{v} R) Ab).map S₂.moduleCatHomologyIso.inv
          (Submodule.Quotient.mk ⟨β, h2⟩) =
        (forget₂ (ModuleCat.{v} R) Ab).map S₂.homologyπ (S₂.cyclesMk β h2) := by
      have hc := ConcreteCategory.congr_hom ((forget₂ (ModuleCat.{v} R) Ab).congr_map
        S₂.moduleCatCyclesIso_inv_π) ⟨β, h2⟩
      simp only [Functor.map_comp, ConcreteCategory.comp_apply] at hc
      have hcy : S₂.moduleCatCyclesIso.inv ⟨β, h2⟩ = S₂.cyclesMk β h2 := by
        apply (ModuleCat.mono_iff_injective S₂.iCycles).mp inferInstance
        exact (ConcreteCategory.congr_hom S₂.moduleCatCyclesIso_inv_iCycles _).trans
          (S₂.i_cyclesMk β h2).symm
      exact hc.symm.trans (congrArg (fun t ↦
        (forget₂ (ModuleCat.{v} R) Ab).map S₂.homologyπ t) hcy)
    rw [hπ₁]
    change (forget₂ (ModuleCat.{v} R) Ab).map _
        ((forget₂ (ModuleCat.{v} R) Ab).map S₂.moduleCatHomologyIso.inv
          (Submodule.Quotient.mk ⟨β, h2⟩)) = _
    rw [hπ₂]
    exact hiso2
  | succ q =>
    let ψ₁ := ((shiftedQuotComplex M I).isoSc' (q + 1) (q + 2) (q + 3) (by simp) (by simp)).hom
    let ψ₂ := (gysinShiftedHomologySuccScIso M I q).hom
    let ψ₃ := ((ceCochainComplex R (L ⧸ I) M).isoSc' q (q + 1) (q + 2) (by simp) (by simp)).inv
    let z₀ := (shiftedQuotComplex M I).cyclesMk (i := q + 2) β (q + 3) (by simp) hβ₁
    change (forget₂ (ModuleCat.{v} R) Ab).map _ _ = _
    simp only [gysinShiftedHomologyIso, Iso.trans_hom, ShortComplex.homologyMapIso_hom,
      Functor.map_comp, ConcreteCategory.comp_apply]
    refine (congrArg (fun t ↦ (forget₂ (ModuleCat.{v} R) Ab).map
        (ShortComplex.homologyMap ψ₃) ((forget₂ (ModuleCat.{v} R) Ab).map
          (ShortComplex.homologyMap ψ₂) t)) (hπnat ψ₁ z₀)).trans ?_
    refine (congrArg (fun t ↦ (forget₂ (ModuleCat.{v} R) Ab).map
        (ShortComplex.homologyMap ψ₃) t) (hπnat ψ₂ _)).trans ?_
    refine (hπnat ψ₃ _).trans ?_
    congr 1
    apply (ModuleCat.mono_iff_injective ((ceCochainComplex R (L ⧸ I) M).iCycles (q + 1))).mp
      inferInstance
    refine (hi ψ₃ _).trans ?_
    refine (congrArg ((forget₂ (ModuleCat.{v} R) Ab).map ψ₃.τ₂) (hi ψ₂ _)).trans ?_
    refine (congrArg ((forget₂ (ModuleCat.{v} R) Ab).map ψ₃.τ₂)
      (congrArg ((forget₂ (ModuleCat.{v} R) Ab).map ψ₂.τ₂) (hi ψ₁ z₀))).trans ?_
    have hz₀ := (shiftedQuotComplex M I).i_cyclesMk (i := q + 2) β (q + 3) (by simp) hβ₁
    have hz₂ := (ceCochainComplex R (L ⧸ I) M).i_cyclesMk (i := q + 1) β (q + 2) (by simp) hβ₂
    change (forget₂ (ModuleCat.{v} R) Ab).map ψ₃.τ₂
        ((forget₂ (ModuleCat.{v} R) Ab).map ψ₂.τ₂
          ((forget₂ (ModuleCat.{v} R) Ab).map ψ₁.τ₂
            ((forget₂ (ModuleCat.{v} R) Ab).map
              ((shiftedQuotComplex M I).iCycles (q + 2)) z₀))) =
      (forget₂ (ModuleCat.{v} R) Ab).map ((ceCochainComplex R (L ⧸ I) M).iCycles (q + 1))
        ((ceCochainComplex R (L ⧸ I) M).cyclesMk (i := q + 1) β (q + 2) (by simp) hβ₂)
    rw [hz₀, hz₂]; rfl

open CategoryTheory in
/-- The short-complex morphism inducing `gysinCupHom M s p`. -/
noncomputable def gysinCupScMap (s : CentralLineSplitting I) : ∀ p : ℕ,
    (ceCochainComplex R (L ⧸ I) M).sc' ((ComplexShape.up ℕ).prev p) p (p + 1) ⟶
      (ceCochainComplex R (L ⧸ I) M).sc' (p + 1) (p + 2) (p + 3)
  | 0 =>
    { τ₁ := 0
      τ₂ := ModuleCat.ofHom (cupExtCocycle M s 0)
      τ₃ := ModuleCat.ofHom (cupExtCocycle M s 1)
      comm₁₂ := by
        apply ModuleCat.hom_ext; refine LinearMap.ext fun a ↦ ?_
        have h0 : (ceCochainComplex R (L ⧸ I) M).d ((ComplexShape.up ℕ).prev 0) 0 a = 0 := by
          rw [(ceCochainComplex R (L ⧸ I) M).shape _ _ (by simp)]; rfl
        have hL : ((0 ≫ ((ceCochainComplex R (L ⧸ I) M).sc' 1 2 3).f).hom) a = 0 := by
          rw [Limits.zero_comp]; rfl
        have hR : (cupExtCocycle M s 0)
            ((ceCochainComplex R (L ⧸ I) M).d ((ComplexShape.up ℕ).prev 0) 0 a) = 0 := by
          rw [h0]; exact map_zero (cupExtCocycle M s 0)
        exact hL.trans hR.symm
      comm₂₃ := by
        apply ModuleCat.hom_ext; refine LinearMap.ext fun β ↦ ?_
        change (ceCochainComplex R (L ⧸ I) M).d 2 3 (cupExtCocycle M s 0 β) =
          cupExtCocycle M s 1 ((ceCochainComplex R (L ⧸ I) M).d 0 1 β)
        rw [ceCochainComplex_d, ceCochainComplex_d]
        exact ceDifferential_cupExtCocycle M s 0 β }
  | q + 1 =>
    { τ₁ := ((ceCochainComplex R (L ⧸ I) M).XIsoOfEq
        (by simp : (ComplexShape.up ℕ).prev (q + 1) = q)).hom ≫
        ModuleCat.ofHom (cupExtCocycle M s q)
      τ₂ := ModuleCat.ofHom (cupExtCocycle M s (q + 1))
      τ₃ := ModuleCat.ofHom (cupExtCocycle M s (q + 2))
      comm₁₂ := by
        apply ModuleCat.hom_ext; refine LinearMap.ext fun α ↦ ?_
        have hprev : (ComplexShape.up ℕ).prev (q + 1) = q := by simp
        change (ceCochainComplex R (L ⧸ I) M).d (q + 2) (q + 3)
            (cupExtCocycle M s q (((ceCochainComplex R (L ⧸ I) M).XIsoOfEq hprev).hom α)) =
          cupExtCocycle M s (q + 1)
            ((ceCochainComplex R (L ⧸ I) M).d ((ComplexShape.up ℕ).prev (q + 1)) (q + 1) α)
        have hcomm_gen : ∀ {i : ℕ} (hi : i = q),
            ((ceCochainComplex R (L ⧸ I) M).XIsoOfEq hi).hom ≫
              (ceCochainComplex R (L ⧸ I) M).d q (q + 1) =
            (ceCochainComplex R (L ⧸ I) M).d i (q + 1) := fun hi ↦ by
          subst hi; rw [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp]
        have hα := congrArg (fun f ↦ f.hom α) (hcomm_gen hprev)
        change (ceCochainComplex R (L ⧸ I) M).d q (q + 1)
            (((ceCochainComplex R (L ⧸ I) M).XIsoOfEq hprev).hom α) =
          (ceCochainComplex R (L ⧸ I) M).d ((ComplexShape.up ℕ).prev (q + 1)) (q + 1) α at hα
        rw [← hα, ceCochainComplex_d, ceCochainComplex_d]
        exact ceDifferential_cupExtCocycle M s q _
      comm₂₃ := by
        apply ModuleCat.hom_ext; refine LinearMap.ext fun β ↦ ?_
        change (ceCochainComplex R (L ⧸ I) M).d (q + 3) (q + 4) (cupExtCocycle M s (q + 1) β) =
          cupExtCocycle M s (q + 2) ((ceCochainComplex R (L ⧸ I) M).d (q + 1) (q + 2) β)
        rw [ceCochainComplex_d, ceCochainComplex_d]
        exact ceDifferential_cupExtCocycle M s (q + 1) β }

open CategoryTheory in
/-- The map on cohomology `H^p(L ⧸ I, M) ⟶ H^{p+2}(L ⧸ I, M)` induced by cupping with the
extension 2-cocycle `s.extensionTwoCocycle`. -/
noncomputable def gysinCupHom (s : CentralLineSplitting I) (p : ℕ) :
    ceCohomology R (L ⧸ I) M p ⟶ ceCohomology R (L ⧸ I) M (p + 2) :=
  ShortComplex.homologyMap
    ((ceCochainComplex R (L ⧸ I) M).isoSc' ((ComplexShape.up ℕ).prev p) p (p + 1)
      rfl (by simp)).hom ≫
  ShortComplex.homologyMap (gysinCupScMap M s p) ≫
  ShortComplex.homologyMap
    ((ceCochainComplex R (L ⧸ I) M).isoSc' (p + 1) (p + 2) (p + 3)
      (by simp) (by simp)).inv

open CategoryTheory in
/-- The Gysin connecting homomorphism `H^p(L ⧸ I, M) → H^{p+2}(L ⧸ I, M)` equals cupping by
`-s.extensionTwoCocycle` (`δ([β]) = -[ω ⌣ β]`). -/
theorem gysin_connecting_eq_cup (s : CentralLineSplitting I) (p : ℕ) :
    (gysinShiftedHomologyIso M I p).inv ≫ (gysinShortExact M s).δ (p + 1) (p + 2) rfl =
      - gysinCupHom M s p := by
  have hcomp :
      (gysinShortExact M s).δ (p + 1) (p + 2) rfl =
      (gysinShiftedHomologyIso M I p).hom ≫ (-gysinCupHom M s p) := by
    apply (cancel_epi ((shiftedQuotComplex M I).homologyπ (p + 1))).mp
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun z ↦ ?_
    let β : cochain R (L ⧸ I) M p := (shiftedQuotComplex M I).iCycles (p + 1) z
    have hβ₁ : (forget₂ (ModuleCat.{v} R) Ab).map
        ((shiftedQuotComplex M I).d (p + 1) (p + 2)) β = 0 := by
      have hz := congrArg (fun f ↦ f.hom z) ((shiftedQuotComplex M I).iCycles_d (p + 1) (p + 2))
      exact hz
    have hβ : ceDifferential R (L ⧸ I) M p β = 0 := by
      have h' : (((shiftedQuotComplex M I).d (p + 1) (p + 2)).hom) β = 0 := hβ₁
      rw [shiftedQuotComplex_d_succ M I p] at h'
      exact neg_eq_zero.mp h'
    have hβ₂ : (forget₂ (ModuleCat.{v} R) Ab).map
        ((ceCochainComplex R (L ⧸ I) M).d p (p + 1)) β = 0 := by
      rw [ceCochainComplex_d]; exact hβ
    let x₂ : cochain R L M (p + 1) := wedgePsi M s p β
    let x₁ : cochain R (L ⧸ I) M (p + 2) := -cupExtCocycle M s p β
    have hx₂ : (forget₂ (ModuleCat.{v} R) Ab).map ((gysinShortComplex M s).g.f (p + 1)) x₂ = β := by
      change (interiorProduct s.z (wedgePsi M s p β)).compLinearMap s.sec = β
      rw [interiorProduct_z_wedgePsi]
      ext v; change β (I.mkQ ∘ s.sec ∘ v) = β v
      congr 1; funext i; exact s.mkQ_sec (v i)
    have hx₁ : (forget₂ (ModuleCat.{v} R) Ab).map ((gysinShortComplex M s).f.f (p + 2)) x₁ =
        (forget₂ (ModuleCat.{v} R) Ab).map ((gysinShortComplex M s).X₂.d (p + 1) (p + 2)) x₂ := by
      have hX₂ : (forget₂ (ModuleCat.{v} R) Ab).map
          ((gysinShortComplex M s).X₂.d (p + 1) (p + 2)) x₂ =
          ceDifferential R L M (p + 1) (wedgePsi M s p β) := by
        change (((ceCochainComplex R L M).d (p + 1) (p + 2)).hom) x₂ = _
        rw [ceCochainComplex_d]; rfl
      rw [hX₂, ceDifferential_wedgePsi M s p β, hβ, map_zero, neg_zero, zero_sub]
      change (-cupExtCocycle M s p β).compLinearMap I.mkQ.toLinearMap =
        -(cupExtCocycle M s p β).compLinearMap I.mkQ.toLinearMap
      ext v; rfl
    have hx₁_d : (forget₂ (ModuleCat.{v} R) Ab).map
        ((ceCochainComplex R (L ⧸ I) M).d (p + 2) (p + 3)) x₁ = 0 := by
      rw [ceCochainComplex_d]
      change ceDifferential R (L ⧸ I) M (p + 2) (-cupExtCocycle M s p β) = 0
      rw [map_neg, ceDifferential_cupExtCocycle M s p β, hβ, map_zero, neg_zero]
    have hcycles : (shiftedQuotComplex M I).cyclesMk (i := p + 1) β (p + 2) (by simp) hβ₁ = z := by
      apply (ModuleCat.mono_iff_injective ((shiftedQuotComplex M I).iCycles (p + 1))).mp
        inferInstance
      exact (shiftedQuotComplex M I).i_cyclesMk (i := p + 1) β (p + 2) (by simp) hβ₁
    have hLHS :
        ((forget₂ (ModuleCat.{v} R) Ab).map
          ((shiftedQuotComplex M I).homologyπ (p + 1) ≫
            (gysinShortExact M s).δ (p + 1) (p + 2) rfl)) z =
        (forget₂ (ModuleCat.{v} R) Ab).map ((ceCochainComplex R (L ⧸ I) M).homologyπ (p + 2))
          ((ceCochainComplex R (L ⧸ I) M).cyclesMk (i := p + 2) x₁ (p + 3) (by simp) hx₁_d) := by
      rw [← hcycles]
      exact (gysinShortExact M s).δ_apply (p + 1) (p + 2) (by simp)
        β hβ₁ x₂ hx₂ x₁ hx₁ (p + 3) (by simp)
    have hRHS :
        ((forget₂ (ModuleCat.{v} R) Ab).map
          ((shiftedQuotComplex M I).homologyπ (p + 1) ≫
            (gysinShiftedHomologyIso M I p).hom ≫ (-gysinCupHom M s p))) z =
        (forget₂ (ModuleCat.{v} R) Ab).map ((ceCochainComplex R (L ⧸ I) M).homologyπ (p + 2))
          ((ceCochainComplex R (L ⧸ I) M).cyclesMk x₁ (p + 3) (by simp) hx₁_d) := by
      have hπnat : ∀ {A B : ShortComplex (ModuleCat.{v} R)} (φ : A ⟶ B) (x),
          (forget₂ (ModuleCat.{v} R) Ab).map (ShortComplex.homologyMap φ)
              ((forget₂ (ModuleCat.{v} R) Ab).map A.homologyπ x) =
            (forget₂ (ModuleCat.{v} R) Ab).map B.homologyπ
              ((forget₂ (ModuleCat.{v} R) Ab).map (ShortComplex.cyclesMap φ) x) :=
        fun φ x ↦ by
          have hc := ConcreteCategory.congr_hom ((forget₂ (ModuleCat.{v} R) Ab).congr_map
            (ShortComplex.homologyπ_naturality φ)) x
          simpa only [Functor.map_comp, ConcreteCategory.comp_apply] using hc
      have hi : ∀ {A B : ShortComplex (ModuleCat.{v} R)} (φ : A ⟶ B) (x),
          (forget₂ (ModuleCat.{v} R) Ab).map B.iCycles
              ((forget₂ (ModuleCat.{v} R) Ab).map (ShortComplex.cyclesMap φ) x) =
            (forget₂ (ModuleCat.{v} R) Ab).map φ.τ₂
              ((forget₂ (ModuleCat.{v} R) Ab).map A.iCycles x) := fun φ x ↦ by
        have hc := ConcreteCategory.congr_hom ((forget₂ (ModuleCat.{v} R) Ab).congr_map
          (ShortComplex.cyclesMap_i φ)) x
        simpa only [Functor.map_comp, ConcreteCategory.comp_apply] using hc
      rw [← hcycles]
      simp only [Preadditive.comp_neg, Functor.map_neg, Functor.map_comp]
      change -((forget₂ (ModuleCat.{v} R) Ab).map (gysinCupHom M s p)
          ((forget₂ (ModuleCat.{v} R) Ab).map (gysinShiftedHomologyIso M I p).hom
            ((forget₂ (ModuleCat.{v} R) Ab).map ((shiftedQuotComplex M I).homologyπ (p + 1))
              ((shiftedQuotComplex M I).cyclesMk (i := p + 1) β (p + 2) (by simp) hβ₁)))) = _
      rw [gysinShiftedHomologyIso_hom_cyclesMk M I p β hβ₁ hβ₂]
      let z₂ := (ceCochainComplex R (L ⧸ I) M).cyclesMk β (p + 1) (by simp) hβ₂
      let ψ₁ := ((ceCochainComplex R (L ⧸ I) M).isoSc' ((ComplexShape.up ℕ).prev p) p (p + 1)
        rfl (by simp)).hom
      let ψ₂ := gysinCupScMap M s p
      let ψ₃ := ((ceCochainComplex R (L ⧸ I) M).isoSc' (p + 1) (p + 2) (p + 3)
        (by simp) (by simp)).inv
      have hcup_d : (forget₂ (ModuleCat.{v} R) Ab).map
          ((ceCochainComplex R (L ⧸ I) M).d (p + 2) (p + 3)) (cupExtCocycle M s p β) = 0 := by
        rw [ceCochainComplex_d]
        change ceDifferential R (L ⧸ I) M (p + 2) (cupExtCocycle M s p β) = 0
        rw [ceDifferential_cupExtCocycle M s p β, hβ, map_zero]
      have hpos :
          (forget₂ (ModuleCat.{v} R) Ab).map (gysinCupHom M s p)
            ((forget₂ (ModuleCat.{v} R) Ab).map ((ceCochainComplex R (L ⧸ I) M).homologyπ p) z₂) =
          (forget₂ (ModuleCat.{v} R) Ab).map ((ceCochainComplex R (L ⧸ I) M).homologyπ (p + 2))
            ((ceCochainComplex R (L ⧸ I) M).cyclesMk (i := p + 2) (cupExtCocycle M s p β) (p + 3)
              (by simp) hcup_d) := by
        dsimp only [gysinCupHom]
        refine (congrArg (fun t ↦ (forget₂ (ModuleCat.{v} R) Ab).map
            (ShortComplex.homologyMap ψ₃) ((forget₂ (ModuleCat.{v} R) Ab).map
              (ShortComplex.homologyMap ψ₂) t)) (hπnat ψ₁ z₂)).trans ?_
        refine (congrArg (fun t ↦ (forget₂ (ModuleCat.{v} R) Ab).map
            (ShortComplex.homologyMap ψ₃) t) (hπnat ψ₂ _)).trans ?_
        refine (hπnat ψ₃ _).trans ?_
        congr 1
        apply (ModuleCat.mono_iff_injective ((ceCochainComplex R (L ⧸ I) M).iCycles (p + 2))).mp
          inferInstance
        refine (hi ψ₃ _).trans ?_
        refine (congrArg ((forget₂ (ModuleCat.{v} R) Ab).map ψ₃.τ₂) (hi ψ₂ _)).trans ?_
        refine (congrArg ((forget₂ (ModuleCat.{v} R) Ab).map ψ₃.τ₂)
          (congrArg ((forget₂ (ModuleCat.{v} R) Ab).map ψ₂.τ₂) (hi ψ₁ z₂))).trans ?_
        have hz₂ : (forget₂ (ModuleCat.{v} R) Ab).map
            ((ceCochainComplex R (L ⧸ I) M).sc p).iCycles z₂ = β :=
          (ceCochainComplex R (L ⧸ I) M).i_cyclesMk β (p + 1) (by simp) hβ₂
        have hcy : (forget₂ (ModuleCat.{v} R) Ab).map
            ((ceCochainComplex R (L ⧸ I) M).iCycles (p + 2))
            ((ceCochainComplex R (L ⧸ I) M).cyclesMk (i := p + 2)
              (cupExtCocycle M s p β) (p + 3) (by simp) hcup_d) = cupExtCocycle M s p β :=
          (ceCochainComplex R (L ⧸ I) M).i_cyclesMk (i := p + 2)
            (cupExtCocycle M s p β) (p + 3) (by simp) hcup_d
        have hψ₂ : ψ₂.τ₂ = ModuleCat.ofHom (cupExtCocycle M s p) := by
          cases p <;> rfl
        rw [hψ₂, hz₂]
        exact hcy.symm
      change -((forget₂ (ModuleCat.{v} R) Ab).map (gysinCupHom M s p)
        ((forget₂ (ModuleCat.{v} R) Ab).map ((ceCochainComplex R (L ⧸ I) M).homologyπ p) z₂)) = _
      rw [hpos]
      refine (map_neg (((forget₂ (ModuleCat.{v} R) Ab).map
        ((ceCochainComplex R (L ⧸ I) M).homologyπ (p + 2))).hom) _).symm.trans ?_
      congr 1
      apply (ModuleCat.mono_iff_injective ((ceCochainComplex R (L ⧸ I) M).iCycles (p + 2))).mp
        inferInstance
      have hi1 : (forget₂ (ModuleCat.{v} R) Ab).map
          ((ceCochainComplex R (L ⧸ I) M).iCycles (p + 2))
          ((ceCochainComplex R (L ⧸ I) M).cyclesMk (i := p + 2)
            (cupExtCocycle M s p β) (p + 3) (by simp) hcup_d) = cupExtCocycle M s p β :=
        (ceCochainComplex R (L ⧸ I) M).i_cyclesMk (i := p + 2)
          (cupExtCocycle M s p β) (p + 3) (by simp) hcup_d
      have hi2 : (forget₂ (ModuleCat.{v} R) Ab).map
          ((ceCochainComplex R (L ⧸ I) M).iCycles (p + 2))
          ((ceCochainComplex R (L ⧸ I) M).cyclesMk (i := p + 2)
            x₁ (p + 3) (by simp) hx₁_d) = x₁ :=
        (ceCochainComplex R (L ⧸ I) M).i_cyclesMk (i := p + 2)
          x₁ (p + 3) (by simp) hx₁_d
      refine (map_neg ((ceCochainComplex R (L ⧸ I) M).iCycles (p + 2)).hom _).trans ?_
      exact (congrArg Neg.neg hi1).trans hi2.symm
    exact hLHS.trans hRHS.symm
  change (gysinShiftedHomologyIso M I p).inv ≫
      (gysinShortExact M s).δ (p + 1) (p + 2) rfl = - gysinCupHom M s p
  rw [hcomp]
  exact Iso.inv_hom_id_assoc (gysinShiftedHomologyIso M I p) (-gysinCupHom M s p)

end Connecting

end GysinCup

end LieModule.Cohomology
