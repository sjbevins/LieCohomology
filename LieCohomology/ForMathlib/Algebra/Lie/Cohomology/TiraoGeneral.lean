/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.PoincareDuality
public import Mathlib.Order.Sum.Order

/-!
# Tirao's lower bound for arbitrary 2-step nilpotent Lie algebras

Proves Tirao's refined toral rank conjecture lower bound (2000) for **every** finite-dimensional
2-step nilpotent Lie algebra `L` over an arbitrary field `k`:

`2 ^ (dim Z + ⌊(dim L - dim Z + 1) / 2⌋) ≤ ∑_{p=0}^{dim L} dim H^p(L, k)`

for any central submodule `Z` satisfying `[L, L] ≤ Z ≤ center k L` (and in particular for
`Z = center k L`).

The proof decomposes `L = V ⊕ Z`, assigns weight `1` to `V` and weight `2` to `Z`, verifies that
the Chevalley–Eilenberg differential preserves total weight, and evaluates the weight-stratified
Euler characteristic at the imaginary unit `i ∈ ℤ[i]`, yielding `(1 - i)^{dim V} · 2^{dim Z}` whose
`L¹` norm is exactly `2^{dim Z + ⌊(dim V + 1) / 2⌋}`.

## Main results

* `LieModule.Cohomology.twoStepWt`, `LieModule.Cohomology.twoStepWeightCochain`:
  weight grading on scalar cochains of a 2-step nilpotent Lie algebra.
* `LieModule.Cohomology.ceDifferential_mem_twoStepWeightCochain`:
  weight preservation of `ceDifferential`.
* `LieModule.Cohomology.totalBetti_ge_tirao_general`:
  Tirao's bound for any central submodule `Z` containing `[L, L]`.
* `LieModule.Cohomology.totalBetti_ge_tirao_center`:
  specialization to `Z = center k L`.
-/

@[expose] public section

universe u

namespace LieModule.Cohomology

section GaussHelpers

/-- Multiplication on Gaussian integers `ℤ × ℤ`. -/
private def gaussMul (a b : ℤ × ℤ) : ℤ × ℤ :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- Powers of the imaginary unit `i = (0, 1)` in `ℤ × ℤ`. -/
private def gaussIPow : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => gaussMul (gaussIPow n) (0, 1)

private lemma gaussIPow_add (a b : ℕ) :
    gaussIPow (a + b) = gaussMul (gaussIPow a) (gaussIPow b) := by
  induction b with
  | zero => simp [gaussIPow, gaussMul]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, gaussIPow, ih, gaussIPow]
    dsimp [gaussMul]; ext <;> ring

private lemma gaussIPow_l1_eq_one (w : ℕ) : |(gaussIPow w).1| + |(gaussIPow w).2| = 1 := by
  have hmod : ∀ n : ℕ, gaussIPow (n + 4) = gaussIPow n := fun n ↦ by simp [gaussIPow, gaussMul]
  have haux : ∀ n : ℕ, gaussIPow n = gaussIPow (n % 4) := fun n ↦ by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases h : n < 4
      · rw [Nat.mod_eq_of_lt h]
      · have h1 := hmod (n - 4)
        rw [show n - 4 + 4 = n by omega] at h1
        rw [h1, ih (n - 4) (by omega), show (n - 4) % 4 = n % 4 by omega]
  rw [haux w]
  have hlt : w % 4 < 4 := Nat.mod_lt w (by decide)
  interval_cases w % 4 <;> decide

/-- Gaussian-integer product `(1 - i)^m * 2^z`. -/
private def tiraoGaussProd : ℕ → ℕ → ℤ × ℤ
  | 0, z => ((2 : ℤ) ^ z, 0)
  | m + 1, z => gaussMul (tiraoGaussProd m z) (1, -1)

private lemma tiraoGaussProd_succ_right (m z : ℕ) :
    tiraoGaussProd m (z + 1) = gaussMul (tiraoGaussProd m z) (2, 0) := by
  induction m with
  | zero => ext <;> simp [tiraoGaussProd, gaussMul, pow_succ]
  | succ m ih =>
    rw [tiraoGaussProd, ih, tiraoGaussProd]
    ext <;> dsimp [gaussMul] <;> ring

private lemma tiraoGaussProd_l1_norm (m z : ℕ) :
    |(tiraoGaussProd m z).1| + |(tiraoGaussProd m z).2| = (2 : ℤ) ^ (z + (m + 1) / 2) := by
  have h4 : ∀ n : ℕ, tiraoGaussProd (n + 4) z = gaussMul (tiraoGaussProd n z) (-4, 0) :=
    fun n ↦ by dsimp only [tiraoGaussProd, gaussMul]; exact Prod.ext (by ring) (by ring)
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m < 4
    · have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ z := by positivity
      interval_cases m
      · simp [tiraoGaussProd]
      · simp [tiraoGaussProd, gaussMul, pow_succ]; ring
      · simp only [tiraoGaussProd, gaussMul, pow_succ, Nat.reduceAdd, Nat.reduceDiv]
        have h1 : (2 ^ z * 1 - 0 * -1) * 1 - (2 ^ z * -1 + 0 * 1) * -1 = (0 : ℤ) := by ring
        have h2 : (2 ^ z * 1 - 0 * -1) * -1 + (2 ^ z * -1 + 0 * 1) * 1 = -(2 ^ z * 2) := by ring
        rw [h1, h2, abs_zero, zero_add, abs_neg, abs_of_nonneg (by positivity)]
      · simp only [tiraoGaussProd, gaussMul, pow_succ, Nat.reduceAdd, Nat.reduceDiv]
        have h1 : ((2 ^ z * 1 - 0 * -1) * 1 - (2 ^ z * -1 + 0 * 1) * -1) * 1 -
            ((2 ^ z * 1 - 0 * -1) * -1 + (2 ^ z * -1 + 0 * 1) * 1) * -1 = -(2 ^ z * 2) := by ring
        have h2 : ((2 ^ z * 1 - 0 * -1) * 1 - (2 ^ z * -1 + 0 * 1) * -1) * -1 +
            ((2 ^ z * 1 - 0 * -1) * -1 + (2 ^ z * -1 + 0 * 1) * 1) * 1 = -(2 ^ z * 2) := by ring
        rw [h1, h2, abs_neg, abs_of_nonneg (by positivity)]; ring
    · rw [show m = (m - 4) + 4 by omega, h4 (m - 4)]
      have hih := ih (m - 4) (by omega)
      have heq : gaussMul (tiraoGaussProd (m - 4) z) (-4, 0) =
          (-(4 * (tiraoGaussProd (m - 4) z).1), -(4 * (tiraoGaussProd (m - 4) z).2)) := by
        ext <;> dsimp [gaussMul] <;> ring
      rw [heq, abs_neg, abs_neg, abs_mul, abs_mul,
        show |(4 : ℤ)| = 4 by norm_num, ← mul_add, hih,
        show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add]
      congr 1; omega

/-- Triangle inequality for the `L¹` norm of a Gaussian-integer sum. -/
private lemma tirao_gauss_triangle {α : Type*} (s : Finset α) (c : α → ℤ) (w : α → ℕ) :
    |(∑ x ∈ s, (c x * (gaussIPow (w x)).1, c x * (gaussIPow (w x)).2)).1| +
    |(∑ x ∈ s, (c x * (gaussIPow (w x)).1, c x * (gaussIPow (w x)).2)).2| ≤
      ∑ x ∈ s, |c x| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    have h1 := abs_add_le (c x * (gaussIPow (w x)).1)
      (∑ y ∈ s, (c y * (gaussIPow (w y)).1, c y * (gaussIPow (w y)).2)).1
    have h2 := abs_add_le (c x * (gaussIPow (w x)).2)
      (∑ y ∈ s, (c y * (gaussIPow (w y)).1, c y * (gaussIPow (w y)).2)).2
    have hterm : |c x * (gaussIPow (w x)).1| + |c x * (gaussIPow (w x)).2| = |c x| := by
      rw [abs_mul, abs_mul, ← mul_add, gaussIPow_l1_eq_one (w x), mul_one]
    change |c x * (gaussIPow (w x)).1 + _| + |c x * (gaussIPow (w x)).2 + _| ≤ _
    omega

/-- Powerset evaluation `∑_{S ⊆ A} (-1)^|S| i^{wt(S)} = (1 - i)^|A_L| · 2^|A_R|`. -/
private lemma tirao_powerset_eval {m z : ℕ} (A : Finset (Fin m ⊕ Fin z)) :
    let wt : Fin m ⊕ Fin z → ℕ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 2)
    ∑ S ∈ A.powerset, ((-1 : ℤ) ^ S.card * (gaussIPow (S.sum wt)).1,
                       (-1 : ℤ) ^ S.card * (gaussIPow (S.sum wt)).2) =
      tiraoGaussProd (A.filter (fun x ↦ x.isLeft)).card (A.filter (fun x ↦ x.isRight)).card := by
  intro wt; classical
  induction A using Finset.induction_on with
  | empty => simp [tiraoGaussProd, gaussIPow]
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union (Finset.disjoint_left.mpr fun S h1 h2 ↦ by
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp h2
      exact ha (Finset.mem_powerset.mp h1 (Finset.mem_insert_self a T)))]
    rw [Finset.sum_image (fun T₁ hT₁ T₂ hT₂ heq ↦ by
      have h1 : a ∉ T₁ := fun h ↦ ha (Finset.mem_powerset.mp hT₁ h)
      have h2 : a ∉ T₂ := fun h ↦ ha (Finset.mem_powerset.mp hT₂ h)
      rw [← Finset.erase_insert h1, heq, Finset.erase_insert h2])]
    have hsum_ins : ∑ T ∈ s.powerset,
        ((-1 : ℤ) ^ (insert a T).card * (gaussIPow ((insert a T).sum wt)).1,
         (-1 : ℤ) ^ (insert a T).card * (gaussIPow ((insert a T).sum wt)).2) =
        ∑ T ∈ s.powerset, gaussMul
          ((-1 : ℤ) ^ T.card * (gaussIPow (T.sum wt)).1,
           (-1 : ℤ) ^ T.card * (gaussIPow (T.sum wt)).2)
          (-(gaussIPow (wt a)).1, -(gaussIPow (wt a)).2) :=
      Finset.sum_congr rfl fun T hT ↦ by
        have haT : a ∉ T := fun h ↦ ha (Finset.mem_powerset.mp hT h)
        rw [Finset.card_insert_of_notMem haT, Finset.sum_insert haT, pow_succ,
          add_comm (wt a), gaussIPow_add]
        ext <;> dsimp [gaussMul] <;> ring
    have hlin : ∀ (t : Finset (Finset (Fin m ⊕ Fin z)))
        (f : Finset (Fin m ⊕ Fin z) → ℤ × ℤ) (v : ℤ × ℤ),
        ∑ T ∈ t, gaussMul (f T) v = gaussMul (∑ T ∈ t, f T) v := fun t f v ↦ by
      induction t using Finset.induction_on with
      | empty => ext <;> simp [gaussMul]
      | insert x t hx iht =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx, iht]; ext <;> dsimp [gaussMul] <;> ring
    have hadd_g : ∀ v w : ℤ × ℤ, v + gaussMul v w = gaussMul v ((1, 0) + w) := fun v w ↦ by
      ext <;> dsimp [gaussMul] <;> ring
    rw [hsum_ins, hlin, hadd_g, ih]
    cases a with
    | inl v =>
      rw [Finset.filter_insert, Finset.filter_insert]
      simp only [Sum.isLeft_inl, Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp [ha])]
      ext <;> simp [wt, gaussIPow, gaussMul, tiraoGaussProd]
    | inr e =>
      rw [Finset.filter_insert, Finset.filter_insert]
      simp only [Sum.isLeft_inr, Sum.isRight_inr, Bool.false_eq_true, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp [ha]), tiraoGaussProd_succ_right]
      ext <;> simp [wt, gaussIPow, gaussMul]

/-- Alternating Euler-characteristic identity on a weight block. -/
private lemma tirao_weight_euler_eq (d : ℕ) (dimW rkW : ℕ → ℕ)
    (hrd : rkW d = 0)
    (hle : ∀ p, rkW p + (match p with | 0 => 0 | q + 1 => rkW q) ≤ dimW p) :
    let betW (p : ℕ) := dimW p - rkW p - match p with | 0 => 0 | q + 1 => rkW q
    ∑ p ∈ Finset.range (d + 1), (-1 : ℤ) ^ p * (betW p : ℤ) =
      ∑ p ∈ Finset.range (d + 1), (-1 : ℤ) ^ p * (dimW p : ℤ) := by
  intro betW
  have hrel : ∀ p, (betW p : ℤ) = (dimW p : ℤ) - (rkW p : ℤ) -
      (match p with | 0 => (0 : ℤ) | q + 1 => (rkW q : ℤ)) := fun p ↦ by
    have := hle p; cases p <;> dsimp only [betW] at * <;> omega
  simp_rw [hrel]
  have h1 : ∑ p ∈ Finset.range (d + 1), (-1 : ℤ) ^ p * (rkW p : ℤ) =
      ∑ p ∈ Finset.range d, (-1 : ℤ) ^ p * (rkW p : ℤ) := by
    rw [Finset.sum_range_succ, hrd]; simp
  have h2 : ∑ p ∈ Finset.range (d + 1),
      (-1 : ℤ) ^ p * (match p with | 0 => (0 : ℤ) | q + 1 => (rkW q : ℤ)) =
      -∑ p ∈ Finset.range d, (-1 : ℤ) ^ p * (rkW p : ℤ) := by
    rw [Finset.sum_range_succ', mul_zero, add_zero, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [pow_succ]; ring
  have hsplit : ∑ p ∈ Finset.range (d + 1),
      (-1 : ℤ) ^ p * ((rkW p : ℤ) + match p with | 0 => 0 | q + 1 => (rkW q : ℤ)) = 0 := by
    simp_rw [mul_add, Finset.sum_add_distrib, h1, h2, add_neg_cancel]
  have hre : ∀ p, (-1 : ℤ) ^ p *
      ((dimW p : ℤ) - (rkW p : ℤ) - match p with | 0 => (0 : ℤ) | q + 1 => (rkW q : ℤ)) =
      (-1 : ℤ) ^ p * (dimW p : ℤ) -
        (-1 : ℤ) ^ p * ((rkW p : ℤ) + match p with | 0 => (0 : ℤ) | q + 1 => (rkW q : ℤ)) :=
    fun _ ↦ by ring
  simp_rw [hre, Finset.sum_sub_distrib, hsplit, sub_zero]

end GaussHelpers

section TwoStepGrading

variable {k : Type u} [Field k] {L : Type u} [LieRing L] [LieAlgebra k L]

/-- Canonical lexicographic linear order on `Fin m ⊕ Fin z`. -/
@[instance_reducible]
def finSumLinOrd (m z : ℕ) : LinearOrder (Fin m ⊕ Fin z) :=
  LinearOrder.lift' toLex toLex.injective

/-- Generator weight for a 2-step nilpotent splitting `L = V ⊕ Z`: `1` on `V`, `2` on `Z`. -/
def twoStepWt {m z : ℕ} : Fin m ⊕ Fin z → ℕ :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ 2)

/-- Submodule of scalar `p`-cochains homogeneous of weight `w` with respect to a splitting basis
`b : Basis (Fin m ⊕ Fin z) k L`. -/
def twoStepWeightCochain {m z : ℕ} (b : Module.Basis (Fin m ⊕ Fin z) k L) (p w : ℕ) :
    Submodule k (cochain k L k p) where
  carrier := {α | ∀ f : Fin p → Fin m ⊕ Fin z,
    ∑ j : Fin p, twoStepWt (f j) ≠ w → α (b ∘ f) = 0}
  add_mem' {α β} hα hβ f hf := by
    change α (b ∘ f) + β (b ∘ f) = 0; rw [hα f hf, hβ f hf, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' r α hα f hf := by
    change r • α (b ∘ f) = 0; rw [hα f hf, smul_zero]

/-- Elementary scalar `p`-cochain dual to a `p`-subset `S ⊆ Fin m ⊕ Fin z`. -/
noncomputable def twoStepBasisCochain {m z : ℕ} (b : Module.Basis (Fin m ⊕ Fin z) k L)
    {p : ℕ} (S : { s : Finset (Fin m ⊕ Fin z) // s.card = p }) : cochain k L k p :=
  letI := finSumLinOrd m z
  Matrix.detRowAlternating.compLinearMap
    { toFun := fun v j ↦ b.repr v (S.val.orderEmbOfFin S.property j)
      map_add' := fun _ _ ↦ by funext j; simp
      map_smul' := fun _ _ ↦ by funext j; simp }

lemma twoStepBasisCochain_apply_orderEmb {m z : ℕ} (b : Module.Basis (Fin m ⊕ Fin z) k L)
    {p : ℕ} (S T : { s : Finset (Fin m ⊕ Fin z) // s.card = p }) :
    let _ := finSumLinOrd m z
    twoStepBasisCochain b S (b ∘ T.val.orderEmbOfFin T.property) = if S = T then 1 else 0 := by
  let _ := finSumLinOrd m z
  change Matrix.det (fun i j : Fin p ↦
    b.repr (b (T.val.orderEmbOfFin T.property i)) (S.val.orderEmbOfFin S.property j)) = _
  by_cases hST : S = T
  · subst hST; rw [ite_eq_left rfl]
    have hmat : (fun i j : Fin p ↦
        b.repr (b (S.val.orderEmbOfFin S.property i)) (S.val.orderEmbOfFin S.property j)) =
        (1 : Matrix _ _ k) := by
      ext i j; simp [Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply,
        (S.val.orderEmbOfFin S.property).injective.eq_iff, eq_comm]
    rw [hmat, Matrix.det_one]
  · rw [ite_eq_right hST]
    have hnot : ¬S.val ⊆ T.val := fun hsub ↦
      hST (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [S.property, T.property])))
    obtain ⟨x, hxS, hxT⟩ := Finset.not_subset.mp hnot
    obtain ⟨j, hj⟩ := (Finset.range_orderEmbOfFin S.val S.property ▸ hxS :
      x ∈ Set.range (S.val.orderEmbOfFin S.property))
    refine Matrix.det_eq_zero_of_column_eq_zero j fun i ↦ ?_
    simp only [Module.Basis.repr_self, Finsupp.single_apply]
    refine ite_eq_right fun heq ↦ False.elim (hxT ?_)
    have he : T.val.orderEmbOfFin T.property i = S.val.orderEmbOfFin S.property j := heq.symm
    rw [← hj, ← he]; exact Finset.orderEmbOfFin_mem T.val T.property i

lemma twoStepBasisCochain_apply_basis_eq_zero_of_ne {m z : ℕ}
    (b : Module.Basis (Fin m ⊕ Fin z) k L) {p : ℕ}
    (S : { s : Finset (Fin m ⊕ Fin z) // s.card = p }) (f : Fin p → Fin m ⊕ Fin z)
    (hne : Finset.univ.image f ≠ S.val) :
    twoStepBasisCochain b S (b ∘ f) = 0 := by
  let _ := finSumLinOrd m z
  by_cases hinj : Function.Injective f
  · let T : { s : Finset (Fin m ⊕ Fin z) // s.card = p } :=
      ⟨Finset.univ.image f, by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]⟩
    have hTS : S ≠ T := fun h ↦ hne (congrArg Subtype.val h).symm
    have hrange : ∀ i, f i ∈ Set.range (T.val.orderEmbOfFin T.property) := fun i ↦ by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)
    choose g hg using hrange
    let σ : Equiv.Perm (Fin p) := Equiv.ofBijective g
      (Finite.injective_iff_bijective.mp fun i j hij ↦
        hinj (by rw [← hg i, ← hg j, hij]))
    have hcomp : b ∘ f = (b ∘ T.val.orderEmbOfFin T.property) ∘ σ := funext fun i ↦ by
      simp [σ, hg]
    rw [hcomp, (twoStepBasisCochain b S).map_perm, twoStepBasisCochain_apply_orderEmb,
      ite_eq_right hTS, smul_zero]
  · unfold Function.Injective at hinj; push Not at hinj
    obtain ⟨i, j, hij, hne'⟩ := hinj
    exact (twoStepBasisCochain b S).map_eq_zero_of_eq _ (i := i) (j := j) (by simp [hij]) hne'

/-- Cochains agreeing on all ordered basis tuples are equal. -/
lemma cochain_eq_of_eq_on_twoStepBasis {m z : ℕ} (b : Module.Basis (Fin m ⊕ Fin z) k L)
    {p : ℕ} {α β : cochain k L k p}
    (h : let _ := finSumLinOrd m z
      ∀ S : { s : Finset (Fin m ⊕ Fin z) // s.card = p },
        α (b ∘ S.val.orderEmbOfFin S.property) = β (b ∘ S.val.orderEmbOfFin S.property)) :
    α = β := by
  let _ := finSumLinOrd m z
  have hzero : ∀ (γ : cochain k L k p),
      (∀ S : { s : Finset (Fin m ⊕ Fin z) // s.card = p },
        γ (b ∘ S.val.orderEmbOfFin S.property) = 0) → γ = 0 := fun γ hγ ↦ by
    ext v
    have hbas : ∀ f : Fin p → Fin m ⊕ Fin z, γ (b ∘ f) = 0 := fun f ↦ by
      by_cases hinj : Function.Injective f
      · let S : { s : Finset (Fin m ⊕ Fin z) // s.card = p } :=
          ⟨Finset.univ.image f, by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]⟩
        have hrange : ∀ i, f i ∈ Set.range (S.val.orderEmbOfFin S.property) := fun i ↦ by
          rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)
        choose g hg using hrange
        let σ : Equiv.Perm (Fin p) := Equiv.ofBijective g
          (Finite.injective_iff_bijective.mp fun i j hij ↦
            hinj (by rw [← hg i, ← hg j, hij]))
        have hcomp : b ∘ f = (b ∘ S.val.orderEmbOfFin S.property) ∘ σ := funext fun i ↦ by
          simp [σ, hg]
        rw [hcomp, γ.map_perm, hγ S, smul_zero]
      · unfold Function.Injective at hinj; push Not at hinj
        obtain ⟨i, j, hij, hne'⟩ := hinj
        exact γ.map_eq_zero_of_eq _ (i := i) (j := j) (by simp [hij]) hne'
    have hstep : ∀ (t : ℕ) (u : Fin p → L),
        (∀ i : Fin p, t ≤ i.val → ∃ j, u i = b j) → γ u = 0 := by
      intro t; induction t with
      | zero =>
        intro u hu
        choose f hf using fun i : Fin p ↦ hu i (Nat.zero_le _)
        rw [show u = b ∘ f from funext hf]; exact hbas f
      | succ t ih =>
        intro u hu
        by_cases ht : t < p
        · let idx : Fin p := ⟨t, ht⟩
          conv_lhs => rw [(Function.update_eq_self idx u).symm, (b.sum_repr (u idx)).symm]
          rw [γ.map_update_sum]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [γ.map_update_smul, ih _ fun i hi ↦ ?_, smul_zero]
          by_cases he : i = idx
          · subst he; exact ⟨j, by simp⟩
          · rw [Function.update_of_ne he]
            exact hu i (by have : i.val ≠ t := fun h' ↦ he (Fin.ext h'); omega)
        · exact ih u fun i hi ↦ hu i (by omega)
    exact hstep p v fun i hi ↦ by have := i.isLt; omega
  exact sub_eq_zero.mp (hzero (α - β) fun S ↦ sub_eq_zero.mpr (h S))

/-- Linear equivalence identifying `twoStepWeightCochain b p w` with functions on weight-`w`
`p`-subsets of `Fin m ⊕ Fin z`. -/
noncomputable def twoStepWeightEquiv {m z : ℕ} (b : Module.Basis (Fin m ⊕ Fin z) k L) (p w : ℕ) :
    twoStepWeightCochain b p w ≃ₗ[k]
      ({ S : { s : Finset (Fin m ⊕ Fin z) // s.card = p } // S.val.sum twoStepWt = w } → k) := by
  classical
  letI := finSumLinOrd m z
  let idx := { S : { s : Finset (Fin m ⊕ Fin z) // s.card = p } // S.val.sum twoStepWt = w }
  have hmem : ∀ S : idx, twoStepBasisCochain b S.val ∈ twoStepWeightCochain b p w := fun S f hf ↦
    twoStepBasisCochain_apply_basis_eq_zero_of_ne b S.val f fun hEq ↦ by
      apply hf; rw [← S.property, ← hEq]
      by_cases hinj : Function.Injective f
      · rw [Finset.sum_image (fun a _ c _ h ↦ hinj h)]
      · exfalso
        have hlt := Finset.card_image_le (s := Finset.univ) (f := f)
        have hne : (Finset.univ.image f).card = p := by rw [hEq, S.val.property]
        have hcard : (Finset.univ.image f).card = (Finset.univ : Finset (Fin p)).card := by
          rw [hne, Finset.card_univ, Fintype.card_fin]
        exact hinj fun a c h ↦
          Finset.injOn_of_card_image_eq hcard (Finset.mem_univ a) (Finset.mem_univ c) h
  have heval_sum : ∀ (g : idx → k) (T : { s : Finset (Fin m ⊕ Fin z) // s.card = p }),
      (∑ S : idx, g S • twoStepBasisCochain b S.val) (b ∘ T.val.orderEmbOfFin T.property) =
        ∑ S : idx, g S * if S.val = T then 1 else 0 := fun g T ↦ by
    have hs : ∀ (t : Finset idx),
        (∑ S ∈ t, g S • twoStepBasisCochain b S.val) (b ∘ T.val.orderEmbOfFin T.property) =
          ∑ S ∈ t, g S * if S.val = T then 1 else 0 := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih, smul_apply,
          twoStepBasisCochain_apply_orderEmb, smul_eq_mul]
    exact hs Finset.univ
  refine
    { toFun := fun α S ↦ α.val (b ∘ S.val.val.orderEmbOfFin S.val.property)
      invFun := fun g ↦
        ⟨∑ S : idx, g S • twoStepBasisCochain b S.val,
          Submodule.sum_mem _ fun S _ ↦ Submodule.smul_mem _ _ (hmem S)⟩
      left_inv := fun α ↦ Subtype.ext <| cochain_eq_of_eq_on_twoStepBasis b fun T ↦ by
        dsimp only; rw [heval_sum]
        by_cases hT : T.val.sum twoStepWt = w
        · rw [Finset.sum_eq_single ⟨T, hT⟩
            (fun S _ hST ↦ by simp [show S.val ≠ T from fun h ↦ hST (Subtype.ext h)])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp
        · rw [Finset.sum_eq_zero fun S _ ↦ by
            simp [show S.val ≠ T from fun h ↦ hT (h ▸ S.property)]]
          refine (α.property (T.val.orderEmbOfFin T.property) ?_).symm
          have heq_sum : ∑ j : Fin p, twoStepWt (T.val.orderEmbOfFin T.property j) =
              T.val.sum twoStepWt := by
            rw [← Finset.sum_image (fun a _ c _ h ↦ (T.val.orderEmbOfFin T.property).injective h)]
            congr 1; ext x
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            change x ∈ Set.range (T.val.orderEmbOfFin T.property) ↔ x ∈ T.val
            rw [Finset.range_orderEmbOfFin]; rfl
          rwa [heq_sum]
      right_inv := fun g ↦ funext fun T ↦ by
        change (∑ S : idx, g S • twoStepBasisCochain b S.val)
          (b ∘ T.val.val.orderEmbOfFin T.val.property) = g T
        rw [heval_sum, Finset.sum_eq_single T
          (fun S _ hST ↦ by simp [show S.val ≠ T.val from fun h ↦ hST (Subtype.ext h)])
          (fun h ↦ absurd (Finset.mem_univ T) h)]
        simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Weight-`w` projection on `cochain k L k p`. -/
noncomputable def twoStepWtProj {m z : ℕ} (b : Module.Basis (Fin m ⊕ Fin z) k L) (p w : ℕ) :
    cochain k L k p →ₗ[k] twoStepWeightCochain b p w :=
  letI := finSumLinOrd m z
  { toFun := fun α ↦ (twoStepWeightEquiv b p w).symm
      (fun S ↦ α (b ∘ S.val.val.orderEmbOfFin S.val.property))
    map_add' := fun _ _ ↦ map_add (twoStepWeightEquiv b p w).symm _ _
    map_smul' := fun r _ ↦ map_smul (twoStepWeightEquiv b p w).symm r _ }

lemma twoStepWtProj_sum_eq_self {m z : ℕ} (b : Module.Basis (Fin m ⊕ Fin z) k L) (p : ℕ)
    (α : cochain k L k p) :
    ∑ w ∈ Finset.range (m + 2 * z + 1), (twoStepWtProj b p w α).val = α := by
  let _ := finSumLinOrd m z
  have hwt_le : ∀ S : Finset (Fin m ⊕ Fin z), S.sum twoStepWt ≤ m + 2 * z := fun S ↦
    calc S.sum twoStepWt
        ≤ ∑ x : Fin m ⊕ Fin z, twoStepWt x := Finset.sum_le_sum_of_subset (Finset.subset_univ S)
      _ = m + 2 * z := by
          rw [Fintype.sum_sum_type]; simp [twoStepWt, mul_comm]
  refine cochain_eq_of_eq_on_twoStepBasis b fun T ↦ ?_
  have hsum_eval : ∀ (t : Finset ℕ),
      (∑ w ∈ t, (twoStepWtProj b p w α).val) (b ∘ T.val.orderEmbOfFin T.property) =
        ∑ w ∈ t, (twoStepWtProj b p w α).val (b ∘ T.val.orderEmbOfFin T.property) := fun t ↦ by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
  rw [hsum_eval, Finset.sum_eq_single (T.val.sum twoStepWt)]
  · exact congrFun ((twoStepWeightEquiv b p (T.val.sum twoStepWt)).apply_symm_apply
      (fun S ↦ α (b ∘ S.val.val.orderEmbOfFin S.val.property))) ⟨T, rfl⟩
  · intro w _ hne
    have hT_wt : ∑ j : Fin p, twoStepWt (T.val.orderEmbOfFin T.property j) ≠ w := by
      have heq_s : ∑ j : Fin p, twoStepWt (T.val.orderEmbOfFin T.property j) =
          T.val.sum twoStepWt := by
        rw [← Finset.sum_image (fun a _ c _ h ↦ (T.val.orderEmbOfFin T.property).injective h)]
        congr 1; ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        change x ∈ Set.range (T.val.orderEmbOfFin T.property) ↔ x ∈ T.val
        rw [Finset.range_orderEmbOfFin]; rfl
      rw [heq_s]; exact hne.symm
    exact (twoStepWtProj b p w α).property _ hT_wt
  · intro h; exact absurd (Finset.mem_range.mpr (by have := hwt_le T.val; omega)) h

/-- For a 2-step nilpotent splitting basis `b` (with `⁅L, L⁆ ≤ span(inr)` and `span(inr) ≤ center`),
`ceDifferential` preserves `twoStepWeightCochain`. -/
theorem ceDifferential_mem_twoStepWeightCochain [LieRingModule L k] [LieModule k L k]
    [LieModule.IsTrivial L k] {m z : ℕ} (b : Module.Basis (Fin m ⊕ Fin z) k L)
    (hcomm : ∀ i j : Fin m, ∀ a : Fin m, b.repr ⁅b (Sum.inl i), b (Sum.inl j)⁆ (Sum.inl a) = 0)
    (hcent : ∀ j : Fin z, ∀ x : L, ⁅b (Sum.inr j), x⁆ = 0)
    (p w : ℕ) {α : cochain k L k p} (hα : α ∈ twoStepWeightCochain b p w) :
    ceDifferential k L k p α ∈ twoStepWeightCochain b (p + 1) w := by
  intro f hf
  cases p with
  | zero => simp [ceDifferential_zero_apply, trivial_lie_zero]
  | succ q =>
    rw [ceDifferential_succ_apply_of_isTrivial]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    change (-1 : ℤ) ^ _ • α (Matrix.vecCons ⁅b (f r.val.1), b (f r.val.2)⁆
        (b ∘ removeTwo r.val.1 r.val.2 r.property f)) = 0
    suffices α (Matrix.vecCons ⁅b (f r.val.1), b (f r.val.2)⁆
        (b ∘ removeTwo r.val.1 r.val.2 r.property f)) = 0 by
      rw [this, smul_zero]
    have hrem_wt : ∑ j : Fin q, twoStepWt (removeTwo r.val.1 r.val.2 r.property f j) +
        twoStepWt (f r.val.1) + twoStepWt (f r.val.2) =
        ∑ j : Fin (q + 2), twoStepWt (f j) := by
      let r1 : Fin (q + 1) :=
        ⟨r.val.1.val, Nat.lt_of_lt_of_le r.property (Nat.lt_succ_iff.mp r.val.2.isLt)⟩
      have h1 : ∑ j : Fin (q + 2), twoStepWt (f j) =
          twoStepWt (f r.val.2) + ∑ j : Fin (q + 1), twoStepWt (r.val.2.removeNth f j) :=
        Fin.sum_univ_succAbove (fun j ↦ twoStepWt (f j)) r.val.2
      have h2 : ∑ j : Fin (q + 1), twoStepWt (r.val.2.removeNth f j) =
          twoStepWt (r.val.2.removeNth f r1) +
            ∑ j : Fin q, twoStepWt (r1.removeNth (r.val.2.removeNth f) j) :=
        Fin.sum_univ_succAbove (fun j ↦ twoStepWt (r.val.2.removeNth f j)) r1
      have hr1 : r.val.2.removeNth f r1 = f r.val.1 := by
        change f (r.val.2.succAbove r1) = f r.val.1
        congr 1; ext; rw [Fin.succAbove_of_castSucc_lt r.val.2 r1 (by
          change r.val.1.val < r.val.2.val; exact Fin.lt_def.mp r.property)]; rfl
      have hrm : r1.removeNth (r.val.2.removeNth f) = removeTwo r.val.1 r.val.2 r.property f := rfl
      rw [h1, h2, hr1, hrm]; omega
    cases h1 : f r.val.1 with
    | inr j => rw [hcent j, α.map_coord_zero 0 rfl]
    | inl i₁ =>
      cases h2 : f r.val.2 with
      | inr j =>
        have hlie0 : ⁅b (Sum.inl i₁), b (Sum.inr j)⁆ = 0 := by
          rw [← lie_skew, hcent j, neg_zero]
        rw [hlie0, α.map_coord_zero 0 rfl]
      | inl i₂ =>
        have hexp : ⁅b (Sum.inl i₁), b (Sum.inl i₂)⁆ =
            ∑ c : Fin z, b.repr ⁅b (Sum.inl i₁), b (Sum.inl i₂)⁆ (Sum.inr c) • b (Sum.inr c) := by
          conv_lhs => rw [(b.sum_repr ⁅b (Sum.inl i₁), b (Sum.inl i₂)⁆).symm]
          rw [Fintype.sum_sum_type]
          have hzeroL : ∑ a : Fin m,
              b.repr ⁅b (Sum.inl i₁), b (Sum.inl i₂)⁆ (Sum.inl a) • b (Sum.inl a) = 0 :=
            Finset.sum_eq_zero fun a _ ↦ by rw [hcomm i₁ i₂ a, zero_smul]
          rw [hzeroL, zero_add]
        have hupd : ∀ u : L,
            Function.update (Matrix.vecCons (0 : L) (b ∘ removeTwo r.val.1 r.val.2 r.property f))
              0 u = Matrix.vecCons u (b ∘ removeTwo r.val.1 r.val.2 r.property f) := fun u ↦ by
          funext t; cases t using Fin.cases <;> simp
        rw [hexp, ← hupd, α.map_update_sum]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        rw [α.map_update_smul, hupd]
        have hcons : Matrix.vecCons (b (Sum.inr c)) (b ∘ removeTwo r.val.1 r.val.2 r.property f) =
            b ∘ Matrix.vecCons (Sum.inr c) (removeTwo r.val.1 r.val.2 r.property f) := by
          funext t; cases t using Fin.cases <;> rfl
        rw [hcons, hα _ ?_, smul_zero]
        rw [Fin.sum_univ_succ]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
        have h1w : twoStepWt (f r.val.1) = 1 := by rw [h1]; rfl
        have h2w : twoStepWt (f r.val.2) = 1 := by rw [h2]; rfl
        rw [h1w, h2w] at hrem_wt
        have hrem_eq : twoStepWt (m := m) (Sum.inr c) +
            ∑ j : Fin q, twoStepWt (removeTwo r.val.1 r.val.2 r.property f j) =
            ∑ j : Fin (q + 2), twoStepWt (f j) := by
          change 2 + ∑ j : Fin q, twoStepWt (removeTwo r.val.1 r.val.2 r.property f j) =
            ∑ j : Fin (q + 2), twoStepWt (f j)
          omega
        change twoStepWt (m := m) (Sum.inr c) +
            ∑ j : Fin q, twoStepWt (removeTwo r.val.1 r.val.2 r.property f j) ≠ w
        rw [hrem_eq]; exact hf

/-- Weight decomposition of the rank of `ceDifferential k L k p` for a 2-step splitting basis. -/
private lemma tirao_weight_rank_sum [Module.Finite k L] [LieRingModule L k] [LieModule k L k]
    [LieModule.IsTrivial L k]
    {m z : ℕ} (b : Module.Basis (Fin m ⊕ Fin z) k L)
    (hcomm_b : ∀ i₁ i₂ : Fin m, ∀ a : Fin m,
      b.repr ⁅b (Sum.inl i₁), b (Sum.inl i₂)⁆ (Sum.inl a) = 0)
    (hcent_b : ∀ j : Fin z, ∀ x : L, ⁅b (Sum.inr j), x⁆ = 0)
    (p : ℕ) :
    let W := m + 2 * z
    let dW (w : ℕ) : twoStepWeightCochain b p w →ₗ[k] twoStepWeightCochain b (p + 1) w :=
      { toFun := fun α ↦ ⟨ceDifferential k L k p α.val,
          ceDifferential_mem_twoStepWeightCochain b hcomm_b hcent_b p w α.property⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun r _ ↦ Subtype.ext (map_smul _ r _) }
    Module.finrank k (LinearMap.range (ceDifferential k L k p)) =
      ∑ w ∈ Finset.range (W + 1), Module.finrank k (LinearMap.range (dW w)) := by
  classical
  let _ := finSumLinOrd m z
  intro W dW
  let Φ : (∀ w : Fin (W + 1), twoStepWeightCochain b p w.val) →ₗ[k] cochain k L k p :=
    { toFun := fun f ↦ ∑ w : Fin (W + 1), (f w).val
      map_add' := fun _ _ ↦ by rw [← Finset.sum_add_distrib]; rfl
      map_smul' := fun _ _ ↦ by rw [Finset.smul_sum]; rfl }
  have hΦ_surj : Function.Surjective Φ := fun α ↦
    ⟨fun w ↦ twoStepWtProj b p w.val α, by
      change ∑ w : Fin (W + 1), (twoStepWtProj b p w.val α).val = α
      rw [Fin.sum_univ_eq_sum_range (fun w ↦ (twoStepWtProj b p w α).val)]
      exact twoStepWtProj_sum_eq_self b p α⟩
  let Ψ : (∀ w : Fin (W + 1), twoStepWeightCochain b (p + 1) w.val) →ₗ[k]
      cochain k L k (p + 1) :=
    { toFun := fun f ↦ ∑ w : Fin (W + 1), (f w).val
      map_add' := fun _ _ ↦ by rw [← Finset.sum_add_distrib]; rfl
      map_smul' := fun _ _ ↦ by rw [Finset.smul_sum]; rfl }
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]; intro f hf; funext w
    apply Subtype.ext; refine cochain_eq_of_eq_on_twoStepBasis b fun T ↦ ?_
    have h0 := congrArg (fun γ : cochain k L k (p + 1) ↦
      γ (b ∘ T.val.orderEmbOfFin T.property)) hf
    have hsum_eval : ∀ (t : Finset (Fin (W + 1))),
        (∑ u ∈ t, (f u).val) (b ∘ T.val.orderEmbOfFin T.property) =
          ∑ u ∈ t, (f u).val (b ∘ T.val.orderEmbOfFin T.property) := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
    change (∑ u : Fin (W + 1), (f u).val) (b ∘ T.val.orderEmbOfFin T.property) = 0 at h0
    rw [hsum_eval] at h0
    have heq_s : ∑ j : Fin (p + 1), twoStepWt (T.val.orderEmbOfFin T.property j) =
        T.val.sum twoStepWt := by
      rw [← Finset.sum_image (fun a _ c _ h ↦ (T.val.orderEmbOfFin T.property).injective h)]
      congr 1; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      change x ∈ Set.range (T.val.orderEmbOfFin T.property) ↔ x ∈ T.val
      rw [Finset.range_orderEmbOfFin]; rfl
    by_cases hw : T.val.sum twoStepWt = w.val
    · rw [Finset.sum_eq_single w] at h0
      · exact h0
      · intro u _ huw
        exact (f u).property _ (by rw [heq_s, hw]; exact fun h ↦ huw (Fin.ext h.symm))
      · intro h; exact absurd (Finset.mem_univ w) h
    · exact (f w).property _ (by rwa [heq_s])
  let dPi : (∀ w : Fin (W + 1), twoStepWeightCochain b p w.val) →ₗ[k]
      (∀ w : Fin (W + 1), twoStepWeightCochain b (p + 1) w.val) :=
    LinearMap.pi fun w ↦ (dW w.val).comp (LinearMap.proj w)
  have hcomm_d : (ceDifferential k L k p).comp Φ = Ψ.comp dPi := by
    refine LinearMap.ext fun f ↦ ?_
    change ceDifferential k L k p (∑ w : Fin (W + 1), (f w).val) =
      ∑ w : Fin (W + 1), ceDifferential k L k p (f w).val
    exact map_sum _ _ _
  have hrange_eq : LinearMap.range (ceDifferential k L k p) = (LinearMap.range dPi).map Ψ := by
    rw [← LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hΦ_surj),
      hcomm_d, LinearMap.range_comp]
  rw [hrange_eq, (Submodule.equivMapOfInjective Ψ hΨ_inj _).symm.finrank_eq]
  have hrpi : LinearMap.range dPi =
      Submodule.pi Set.univ fun w : Fin (W + 1) ↦ LinearMap.range (dW w.val) := by
    ext g; simp only [LinearMap.mem_range, Submodule.mem_pi, Set.mem_univ, forall_const]
    constructor
    · rintro ⟨f, rfl⟩ w; exact ⟨f w, rfl⟩
    · intro h; choose f hf using h; exact ⟨f, funext hf⟩
  rw [hrpi]
  let ePi : (Submodule.pi Set.univ fun w : Fin (W + 1) ↦ LinearMap.range (dW w.val)) ≃ₗ[k]
      ∀ w : Fin (W + 1), LinearMap.range (dW w.val) :=
    { toFun := fun ⟨g, hg⟩ w ↦ ⟨g w, hg w (Set.mem_univ w)⟩
      invFun := fun u ↦ ⟨fun w ↦ (u w).val, fun w _ ↦ (u w).property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have : Module.Finite k (cochain k L k (p + 1)) := finite_cochain _
  have : ∀ w : Fin (W + 1), Module.Finite k (twoStepWeightCochain b (p + 1) w.val) :=
    fun w ↦ Module.Finite.equiv (twoStepWeightEquiv b (p + 1) w.val).symm
  let eCod (w : Fin (W + 1)) := twoStepWeightEquiv b (p + 1) w.val
  let eRng (w : Fin (W + 1)) :
      ↥(dW w.val).range ≃ₗ[k] ↥((dW w.val).range.map (eCod w).toLinearMap) :=
    Submodule.equivMapOfInjective (eCod w).toLinearMap (eCod w).injective _
  let ePi' := ePi.trans (LinearEquiv.piCongrRight eRng)
  have : ∀ w : Fin (W + 1), Module.Finite k ↥((dW w.val).range.map (eCod w).toLinearMap) :=
    fun _ ↦ Submodule.finiteDimensional_of_le le_top
  have : ∀ w : Fin (W + 1), Module.Free k ↥((dW w.val).range.map (eCod w).toLinearMap) :=
    fun _ ↦ Module.Free.of_divisionRing k _
  rw [ePi'.finrank_eq, Module.finrank_pi_fintype k]
  calc ∑ w : Fin (W + 1), Module.finrank k ↥((dW w.val).range.map (eCod w).toLinearMap)
      = ∑ w : Fin (W + 1), Module.finrank k (LinearMap.range (dW w.val)) :=
        Finset.sum_congr rfl fun w _ ↦ (eRng w).symm.finrank_eq
    _ = ∑ w ∈ Finset.range (W + 1), Module.finrank k (LinearMap.range (dW w)) :=
        Fin.sum_univ_eq_sum_range (fun w ↦ Module.finrank k (LinearMap.range (dW w))) (W + 1)

/-- Combinatorial Gaussian-integer evaluation of the weight-stratified Euler characteristics. -/
private lemma tirao_gauss_sum_eq (m z : ℕ) :
    let d := m + z
    let W := m + 2 * z
    let dimW (p w : ℕ) : ℕ :=
      Fintype.card { S : { s : Finset (Fin m ⊕ Fin z) // s.card = p } // S.val.sum twoStepWt = w }
    let c (w : ℕ) : ℤ := ∑ p ∈ Finset.range (d + 1), (-1 : ℤ) ^ p * (dimW p w : ℤ)
    ∑ w ∈ Finset.range (W + 1), (c w * (gaussIPow w).1, c w * (gaussIPow w).2) =
      tiraoGaussProd m z := by
  intro d W dimW c
  have hwt_le : ∀ S : Finset (Fin m ⊕ Fin z), S.sum twoStepWt ≤ W := fun S ↦
    calc S.sum twoStepWt
        ≤ ∑ x : Fin m ⊕ Fin z, twoStepWt x := Finset.sum_le_sum_of_subset (Finset.subset_univ S)
      _ = W := by rw [Fintype.sum_sum_type]; simp [twoStepWt, W, mul_comm]
  have hL_card : ((Finset.univ : Finset (Fin m ⊕ Fin z)).filter (fun x ↦ x.isLeft)).card = m := by
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ match x, hx with | Sum.inl v, _ => v
        invFun := fun v ↦ ⟨Sum.inl v, rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ by cases x <;> simp at hx ⊢
        right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin m)
  have hR_card : ((Finset.univ : Finset (Fin m ⊕ Fin z)).filter (fun x ↦ x.isRight)).card = z := by
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ match x, hx with | Sum.inr v, _ => v
        invFun := fun v ↦ ⟨Sum.inr v, rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ by cases x <;> simp at hx ⊢
        right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin z)
  have hprod := tirao_powerset_eval (Finset.univ : Finset (Fin m ⊕ Fin z))
  rw [hL_card, hR_card] at hprod; rw [← hprod]
  have hterm : ∀ w ∈ Finset.range (W + 1),
      (c w * (gaussIPow w).1, c w * (gaussIPow w).2) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m ⊕ Fin z) ↦ S.sum twoStepWt = w),
        ((-1 : ℤ) ^ S.card * (gaussIPow (S.sum twoStepWt)).1,
         (-1 : ℤ) ^ S.card * (gaussIPow (S.sum twoStepWt)).2) := fun w _ ↦ by
    have h1 : ∀ p : ℕ, (dimW p w : ℤ) =
        ∑ _S ∈ Finset.univ.filter
          (fun S : Finset (Fin m ⊕ Fin z) ↦ S.sum twoStepWt = w ∧ S.card = p), (1 : ℤ) :=
      fun p ↦ by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]; norm_cast
        dsimp only [dimW]; rw [Fintype.card_subtype]
        exact Finset.card_bij (fun S _ ↦ S.val)
          (fun S hS ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hS).2, S.property⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun S hS ↦ let hm := (Finset.mem_filter.mp hS).2
            ⟨⟨S, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩)
    have hc_eq : c w =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m ⊕ Fin z) ↦ S.sum twoStepWt = w),
          (-1 : ℤ) ^ S.card := by
      dsimp only [c]; simp_rw [h1, Finset.mul_sum, mul_one]
      have hpart : (Finset.univ.filter fun S : Finset (Fin m ⊕ Fin z) ↦ S.sum twoStepWt = w) =
          (Finset.range (d + 1)).biUnion fun p ↦
            Finset.univ.filter fun S : Finset (Fin m ⊕ Fin z) ↦
              S.sum twoStepWt = w ∧ S.card = p := by
        ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_range]
        exact ⟨fun hw ↦ ⟨S.card, by
          have := Finset.card_le_univ S
          rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this; omega,
          hw, rfl⟩, fun ⟨_, _, hw, _⟩ ↦ hw⟩
      rw [hpart, Finset.sum_biUnion (fun p₁ _ p₂ _ hne ↦ Finset.disjoint_left.mpr fun S h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2))]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun S hS ↦ by
        rw [(Finset.mem_filter.mp hS).2.2]
    rw [hc_eq]
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_mul] <;>
      exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]
  rw [Finset.sum_congr rfl hterm,
    ← Finset.sum_biUnion (fun w₁ _ w₂ _ hne ↦ Finset.disjoint_left.mpr fun S h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
  have hbi : (Finset.range (W + 1)).biUnion
      (fun w ↦ Finset.univ.filter fun S : Finset (Fin m ⊕ Fin z) ↦ S.sum twoStepWt = w) =
      Finset.univ := by
    ext S; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    exact ⟨S.sum twoStepWt, by have := hwt_le S; omega, rfl⟩
  rw [hbi, show (Finset.univ : Finset (Fin m ⊕ Fin z)).powerset = Finset.univ by ext S; simp]
  rfl

/-- Tirao's refined lower bound (2000) for any finite-dimensional 2-step nilpotent Lie algebra `L`
over any field `k` and any central submodule `Z` containing `[L, L]`:
`2 ^ (dim Z + ⌊(dim L - dim Z + 1) / 2⌋) ≤ ∑_{p=0}^{dim L} dim H^p(L, k)`. -/
theorem totalBetti_ge_tirao_general (k : Type u) [Field k] (L : Type u)
    [LieRing L] [LieAlgebra k L] [Module.Finite k L]
    [LieRingModule L k] [LieModule k L k] [LieModule.IsTrivial L k]
    (Z : Submodule k L)
    (hcommZ : (LieModule.lowerCentralSeries k L L 1).toSubmodule ≤ Z)
    (hZcent : Z ≤ (LieAlgebra.center k L).toSubmodule) :
    2 ^ (Module.finrank k Z + (Module.finrank k L - Module.finrank k Z + 1) / 2) ≤
      ∑ p ∈ Finset.range (Module.finrank k L + 1), Module.finrank k (ceCohomology k L k p) := by
  classical
  obtain ⟨V, hVZ⟩ := Submodule.exists_isCompl Z
  let m := Module.finrank k V
  let z := Module.finrank k Z
  let _ := finSumLinOrd m z
  let d := m + z
  let W := m + 2 * z
  have hdim_sum : d = Module.finrank k L := by
    have := Submodule.finrank_add_eq_of_isCompl hVZ; omega
  have hm_eq : m = Module.finrank k L - z := by omega
  let eVZ : (V × Z) ≃ₗ[k] L := Submodule.prodEquivOfIsCompl V Z hVZ.symm
  let bV := Module.finBasis k V
  let bZ := Module.finBasis k Z
  let bSum : Module.Basis (Fin m ⊕ Fin z) k (V × Z) := bV.prod bZ
  let b : Module.Basis (Fin m ⊕ Fin z) k L := bSum.map eVZ
  have hb_inl : ∀ i : Fin m, b (Sum.inl i) = (bV i : L) := fun i ↦ by
    rw [Module.Basis.map_apply]
    simp only [bSum, Module.Basis.prod_apply, Function.comp_apply, Sum.elim_inl,
      LinearMap.inl_apply]
    exact add_zero _
  have hb_inr : ∀ j : Fin z, b (Sum.inr j) = (bZ j : L) := fun j ↦ by
    rw [Module.Basis.map_apply]
    simp only [bSum, Module.Basis.prod_apply, Function.comp_apply, Sum.elim_inr,
      LinearMap.inr_apply]
    exact zero_add _
  have hcomm_b : ∀ i₁ i₂ : Fin m, ∀ a : Fin m,
      b.repr ⁅b (Sum.inl i₁), b (Sum.inl i₂)⁆ (Sum.inl a) = 0 := fun i₁ i₂ a ↦ by
    have hmem : ⁅b (Sum.inl i₁), b (Sum.inl i₂)⁆ ∈ Z := hcommZ (by
      change ⁅b (Sum.inl i₁), b (Sum.inl i₂)⁆ ∈ LieModule.lowerCentralSeries k L L 1
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie trivial trivial)
    have hrep : b.repr ⁅b (Sum.inl i₁), b (Sum.inl i₂)⁆ =
        bSum.repr (0, ⟨⁅b (Sum.inl i₁), b (Sum.inl i₂)⁆, hmem⟩) := by
      rw [Module.Basis.map_repr, LinearEquiv.trans_apply]
      congr 1; apply eVZ.injective
      rw [eVZ.apply_symm_apply]
      exact (zero_add _).symm
    rw [hrep]; simp [bSum]
  have hcent_b : ∀ j : Fin z, ∀ x : L, ⁅b (Sum.inr j), x⁆ = 0 := fun j x ↦ by
    rw [hb_inr]
    have hmem : (bZ j : L) ∈ LieAlgebra.center k L := hZcent (bZ j).property
    rw [LieModule.mem_maxTrivSubmodule] at hmem
    rw [← lie_skew, hmem x, neg_zero]
  let dimW (p w : ℕ) : ℕ :=
    Fintype.card { S : { s : Finset (Fin m ⊕ Fin z) // s.card = p } // S.val.sum twoStepWt = w }
  let dW (p w : ℕ) : twoStepWeightCochain b p w →ₗ[k] twoStepWeightCochain b (p + 1) w :=
    { toFun := fun α ↦ ⟨ceDifferential k L k p α.val,
        ceDifferential_mem_twoStepWeightCochain b hcomm_b hcent_b p w α.property⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun r _ ↦ Subtype.ext (map_smul _ r _) }
  let rkW (p w : ℕ) : ℕ := Module.finrank k (LinearMap.range (dW p w))
  let betW (p w : ℕ) : ℕ := dimW p w - rkW p w - match p with | 0 => 0 | q + 1 => rkW q w
  have : ∀ p, Module.Finite k (cochain k L k p) := fun p ↦ finite_cochain _
  have : ∀ p w, Module.Finite k (twoStepWeightCochain b p w) := fun p w ↦
    Module.Finite.equiv (twoStepWeightEquiv b p w).symm
  have hwt_le : ∀ S : Finset (Fin m ⊕ Fin z), S.sum twoStepWt ≤ W := fun S ↦
    calc S.sum twoStepWt
        ≤ ∑ x : Fin m ⊕ Fin z, twoStepWt x := Finset.sum_le_sum_of_subset (Finset.subset_univ S)
      _ = W := by rw [Fintype.sum_sum_type]; simp [twoStepWt, W, mul_comm]
  have hrk_sum : ∀ p : ℕ, Module.finrank k (LinearMap.range (ceDifferential k L k p)) =
      ∑ w ∈ Finset.range (W + 1), rkW p w :=
    fun p ↦ tirao_weight_rank_sum b hcomm_b hcent_b p
  have hdim_sum_w : ∀ p : ℕ, Nat.choose d p = ∑ w ∈ Finset.range (W + 1), dimW p w := fun p ↦ by
    have hc : Nat.choose d p = Fintype.card { s : Finset (Fin m ⊕ Fin z) // s.card = p } := by
      rw [Fintype.card_subtype]
      have : Finset.univ.filter (fun s : Finset (Fin m ⊕ Fin z) ↦ s.card = p) =
          Finset.univ.powersetCard p := by ext s; simp [Finset.mem_powersetCard]
      rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_sum,
        Fintype.card_fin, Fintype.card_fin]
    rw [hc]
    have heq := Fintype.card_congr
      { toFun := fun S : { s : Finset (Fin m ⊕ Fin z) // s.card = p } ↦
          (⟨⟨S.val.sum twoStepWt, by have := hwt_le S.val; omega⟩, ⟨S, rfl⟩⟩ :
            Σ w : Fin (W + 1), { S // S.val.sum twoStepWt = w.val })
        invFun := fun x ↦ x.2.val
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨w, ⟨S, h'⟩⟩ ↦ by
          cases w with | mk wv hwl =>
          dsimp only at h' ⊢; subst h'; rfl }
    rw [heq, Fintype.card_sigma, Fin.sum_univ_eq_sum_range (fun w ↦ dimW p w)]
  have hrk_le : ∀ p w : ℕ,
      rkW p w + (match p with | 0 => 0 | q + 1 => rkW q w) ≤ dimW p w := fun p w ↦ by
    let e₁ := twoStepWeightEquiv b p w
    let e₂ := twoStepWeightEquiv b (p + 1) w
    let fPi := e₂.toLinearMap.comp ((dW p w).comp e₁.symm.toLinearMap)
    have hrn := LinearMap.finrank_range_add_finrank_ker fPi
    have hrg : Module.finrank k (LinearMap.range fPi) = rkW p w := by
      have : LinearMap.range fPi = (LinearMap.range (dW p w)).map e₂.toLinearMap := by
        rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _
          (LinearMap.range_eq_top.mpr e₁.symm.surjective)]
      rw [this, (Submodule.equivMapOfInjective e₂.toLinearMap e₂.injective _).symm.finrank_eq]
    have hkr : Module.finrank k (LinearMap.ker fPi) =
        Module.finrank k (LinearMap.ker (dW p w)) := by
      let ek : LinearMap.ker (dW p w) ≃ₗ[k] LinearMap.ker fPi :=
        { toFun := fun ⟨x, hx⟩ ↦ ⟨e₁ x, by
            simp only [LinearMap.mem_ker, fPi, LinearMap.comp_apply,
              LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
              LinearMap.mem_ker.mp hx, map_zero]⟩
          invFun := fun ⟨y, hy⟩ ↦ ⟨e₁.symm y, by
            have := LinearMap.mem_ker.mp hy
            simp only [fPi, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at this
            exact e₂.map_eq_zero_iff.mp this⟩
          left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e₁.symm_apply_apply x)
          right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e₁.apply_symm_apply y)
          map_add' := fun _ _ ↦ Subtype.ext (map_add e₁ _ _)
          map_smul' := fun r _ ↦ Subtype.ext (map_smul e₁ r _) }
      exact ek.symm.finrank_eq
    have hd_eq : Module.finrank k
        ({ S : { s : Finset (Fin m ⊕ Fin z) // s.card = p } //
          S.val.sum twoStepWt = w } → k) = dimW p w := Module.finrank_pi k
    rw [hrg, hkr, hd_eq] at hrn
    cases p with
    | zero => dsimp only [rkW] at hrn ⊢; omega
    | succ q =>
      have hsub : LinearMap.range (dW q w) ≤ LinearMap.ker (dW (q + 1) w) := by
        rintro _ ⟨α, rfl⟩
        exact Subtype.ext (LinearMap.congr_fun (ceDifferential_comp_ceDifferential k L k q) α.val)
      have hle := Submodule.finrank_mono hsub
      dsimp only [rkW] at hrn hle ⊢; omega
  have hbet_sum : ∀ p : ℕ, Module.finrank k (ceCohomology k L k p) =
      ∑ w ∈ Finset.range (W + 1), betW p w := fun p ↦ by
    rw [finrank_ceCohomology_eq_sub k L p, ← hdim_sum, hdim_sum_w p, hrk_sum p]
    cases p with
    | zero =>
      dsimp only
      have hadd : (∑ w ∈ Finset.range (W + 1), betW 0 w) +
          (∑ w ∈ Finset.range (W + 1), rkW 0 w) =
          ∑ w ∈ Finset.range (W + 1), dimW 0 w := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun w _ ↦ by
          have := hrk_le 0 w; dsimp only [betW] at *; omega
      omega
    | succ q =>
      dsimp only; rw [hrk_sum q]
      have hadd : (∑ w ∈ Finset.range (W + 1), betW (q + 1) w) +
          (∑ w ∈ Finset.range (W + 1), rkW (q + 1) w) +
          (∑ w ∈ Finset.range (W + 1), rkW q w) =
          ∑ w ∈ Finset.range (W + 1), dimW (q + 1) w := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun w _ ↦ by
          have := hrk_le (q + 1) w; dsimp only [betW] at *; omega
      omega
  let c (w : ℕ) : ℤ := ∑ p ∈ Finset.range (d + 1), (-1 : ℤ) ^ p * (dimW p w : ℤ)
  have hgauss : ∑ w ∈ Finset.range (W + 1), (c w * (gaussIPow w).1, c w * (gaussIPow w).2) =
      tiraoGaussProd m z :=
    tirao_gauss_sum_eq m z
  have hnorm_le : (2 : ℤ) ^ (z + (m + 1) / 2) ≤ ∑ w ∈ Finset.range (W + 1), |c w| := by
    rw [← tiraoGaussProd_l1_norm m z, ← hgauss]
    exact tirao_gauss_triangle (Finset.range (W + 1)) c id
  have hc_le : ∀ w : ℕ, |c w| ≤ ∑ p ∈ Finset.range (d + 1), (betW p w : ℤ) := fun w ↦ by
    have hrd : rkW d w = 0 := by
      have hemp : IsEmpty { S : { s : Finset (Fin m ⊕ Fin z) // s.card = d + 1 } //
          S.val.sum twoStepWt = w } := ⟨fun ⟨S, _⟩ ↦ by
        have := Finset.card_le_univ S.val
        rw [S.property, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this; omega⟩
      have hsub : Subsingleton (twoStepWeightCochain b (d + 1) w) :=
        (twoStepWeightEquiv b (d + 1) w).toEquiv.subsingleton
      have : Subsingleton (LinearMap.range (dW d w)) :=
        ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.val b.val)⟩
      exact Module.finrank_zero_of_subsingleton
    have heul := tirao_weight_euler_eq d (fun p ↦ dimW p w) (fun p ↦ rkW p w) hrd
      (fun p ↦ hrk_le p w)
    rw [show c w = _ from heul.symm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [abs_mul, abs_pow, show |(-1 : ℤ)| = 1 by norm_num, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
  have htot : ((∑ p ∈ Finset.range (d + 1), Module.finrank k (ceCohomology k L k p) : ℕ) : ℤ) =
      ∑ w ∈ Finset.range (W + 1), ∑ p ∈ Finset.range (d + 1), (betW p w : ℤ) := by
    push_cast; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [hbet_sum p]; push_cast; rfl
  have hineq : ((2 ^ (z + (m + 1) / 2) : ℕ) : ℤ) ≤
      ((∑ p ∈ Finset.range (d + 1), Module.finrank k (ceCohomology k L k p) : ℕ) : ℤ) := by
    rw [htot]
    have hnorm' : ((2 ^ (z + (m + 1) / 2) : ℕ) : ℤ) ≤ ∑ w ∈ Finset.range (W + 1), |c w| := by
      push_cast; exact hnorm_le
    exact hnorm'.trans (Finset.sum_le_sum fun w _ ↦ hc_le w)
  have hgoal_eq : (Module.finrank k Z + (Module.finrank k L - Module.finrank k Z + 1) / 2) =
      z + (m + 1) / 2 := by rw [← hm_eq]
  rw [hgoal_eq, show Module.finrank k L = d from hdim_sum.symm]
  exact Int.ofNat_le.mp hineq

/-- Specialization of Tirao's lower bound to the full center `Z = center k L` of any
finite-dimensional 2-step nilpotent Lie algebra. -/
theorem totalBetti_ge_tirao_center (k : Type u) [Field k] (L : Type u)
    [LieRing L] [LieAlgebra k L] [Module.Finite k L]
    [LieRingModule L k] [LieModule k L k] [LieModule.IsTrivial L k]
    (h2step : LieModule.lowerCentralSeries k L L 2 = ⊥) :
    let Z := (LieAlgebra.center k L).toSubmodule
    2 ^ (Module.finrank k Z + (Module.finrank k L - Module.finrank k Z + 1) / 2) ≤
      ∑ p ∈ Finset.range (Module.finrank k L + 1), Module.finrank k (ceCohomology k L k p) := by
  intro Z
  refine totalBetti_ge_tirao_general k L Z ?_ le_rfl
  intro y hy
  rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule]
  intro x
  have hmem : ⁅x, y⁆ ∈ LieModule.lowerCentralSeries k L L 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie trivial hy
  rw [h2step] at hmem
  exact hmem

end TwoStepGrading

end LieModule.Cohomology
