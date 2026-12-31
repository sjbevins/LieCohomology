/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.PathGraphs.TotalPoly
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Saddle-point asymptotics for path-graph Betti numbers (`arXiv:2611.17014v2`, Theorem 6.4)

Proves that for every field `k` and every fixed offset `m : ℕ`,
`b_{n + m}(P_n) ~ √((5 + 3 √5) / (40 π n)) * (1 + √5) ^ n` as `n → ∞`.

Instead of taking complex logarithms or deforming contours, we rotate the characteristic roots
along the unit circle `x = e^{i θ}`: the factor `e^{-i θ}` turns both roots real,
`μ_±(θ) = cos θ ± √((1 + cos θ)^2 + 1)`. Real Fourier orthogonality yields an exact integral
representation (`pathBetti_fourier_integral`), the `μ_-` term decays exponentially since
`|μ_-(θ)| ≤ 2 < 1 + √5`, and a global Gaussian bound plus dominated convergence evaluates the
`μ_+` term (`pathBetti_saddlePoint_scaled`, `pathBetti_saddlePoint_asymptotic`).
-/

@[expose] public section

namespace DaniMainkar

open Filter Topology MeasureTheory

/-! ### Rotated real discriminant and characteristic roots -/

/-- Rotated discriminant `d(θ) = √((1 + cos θ)^2 + 1)` along the unit circle. -/
noncomputable def pathRotDisc (θ : ℝ) : ℝ :=
  Real.sqrt ((1 + Real.cos θ) ^ 2 + 1)

/-- Larger rotated real characteristic root `μ_+(θ) = cos θ + d(θ)`. -/
noncomputable def pathMuPlus (θ : ℝ) : ℝ :=
  Real.cos θ + pathRotDisc θ

/-- Smaller rotated real characteristic root `μ_-(θ) = cos θ - d(θ)`. -/
noncomputable def pathMuMinus (θ : ℝ) : ℝ :=
  Real.cos θ - pathRotDisc θ

private lemma pathRotDisc_sq (θ : ℝ) : pathRotDisc θ ^ 2 = (1 + Real.cos θ) ^ 2 + 1 :=
  Real.sq_sqrt (by positivity)

private lemma one_le_pathRotDisc (θ : ℝ) : 1 ≤ pathRotDisc θ := by
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (1 + Real.cos θ)])

private lemma pathRotDisc_le_sqrt_five (θ : ℝ) : pathRotDisc θ ≤ Real.sqrt 5 := by
  refine Real.sqrt_le_sqrt ?_
  have h1 : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have h2 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  nlinarith

private lemma pathRotDisc_zero : pathRotDisc 0 = Real.sqrt 5 := by
  rw [pathRotDisc, Real.cos_zero]
  norm_num

private lemma pathMuPlus_nonneg (θ : ℝ) : 0 ≤ pathMuPlus θ := by
  have h1 : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have h2 : 1 ≤ pathRotDisc θ := one_le_pathRotDisc θ
  rw [pathMuPlus]
  linarith

private lemma pathMuPlus_le (θ : ℝ) : pathMuPlus θ ≤ 1 + Real.sqrt 5 := by
  have h1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have h2 : pathRotDisc θ ≤ Real.sqrt 5 := pathRotDisc_le_sqrt_five θ
  rw [pathMuPlus]
  linarith

private lemma pathMuPlus_zero : pathMuPlus 0 = 1 + Real.sqrt 5 := by
  rw [pathMuPlus, Real.cos_zero, pathRotDisc_zero]

private lemma abs_pathMuMinus_le_two (θ : ℝ) : |pathMuMinus θ| ≤ 2 := by
  have hlo : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hhi : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hd : 1 ≤ pathRotDisc θ := one_le_pathRotDisc θ
  rw [pathMuMinus, abs_le]
  constructor
  · have hle : pathRotDisc θ ≤ Real.cos θ + 2 := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    linarith
  · linarith

private lemma pathMuPlus_sq (θ : ℝ) :
    pathMuPlus θ ^ 2 = 2 * Real.cos θ * pathMuPlus θ + 2 * (1 + Real.cos θ) := by
  rw [pathMuPlus]
  nlinarith [pathRotDisc_sq θ]

private lemma pathMuMinus_sq (θ : ℝ) :
    pathMuMinus θ ^ 2 = 2 * Real.cos θ * pathMuMinus θ + 2 * (1 + Real.cos θ) := by
  rw [pathMuMinus]
  nlinarith [pathRotDisc_sq θ]

/-! ### Real Fourier orthogonality and rotated Binet identity -/

private lemma integral_cos_int_mul (d : ℤ) :
    ∫ θ in -Real.pi..Real.pi, Real.cos ((d : ℝ) * θ) =
      if d = 0 then 2 * Real.pi else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp
    ring
  · rw [ite_eq_right hd]
    have hdr : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
    rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.cos x) hdr, integral_cos]
    have h1 : Real.sin ((d : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi d
    have h2 : Real.sin ((d : ℝ) * -Real.pi) = 0 := by
      rw [mul_neg, Real.sin_neg, h1, neg_zero]
    rw [h1, h2]
    simp

private lemma poly_coeff_eq_fourier (P : Polynomial ℕ) (q : ℕ) :
    (P.coeff q : ℝ) =
      (1 / (2 * Real.pi)) *
        ∫ θ in -Real.pi..Real.pi,
          (Complex.exp (-(q : ℂ) * θ * Complex.I) *
            (P.map (Nat.castRingHom ℂ)).eval (Complex.exp (θ * Complex.I))).re := by
  let N := max (P.natDegree + 1) (q + 1)
  have hmem : q ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have hint : ∀ θ : ℝ,
      (Complex.exp (-(q : ℂ) * θ * Complex.I) *
          (P.map (Nat.castRingHom ℂ)).eval (Complex.exp (θ * Complex.I))).re =
        ∑ j ∈ Finset.range N, (P.coeff j : ℝ) * Real.cos ((((j : ℤ) - (q : ℤ) : ℤ) : ℝ) * θ) := by
    intro θ
    have hev : (P.map (Nat.castRingHom ℂ)).eval (Complex.exp (θ * Complex.I)) =
        ∑ j ∈ Finset.range N, (P.coeff j : ℂ) * Complex.exp (θ * Complex.I) ^ j := by
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range' (Nat.castRingHom ℂ)
        (show P.natDegree < N by omega)]
      simp
    rw [hev, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : Complex.exp (-(q : ℂ) * θ * Complex.I) *
          ((P.coeff j : ℂ) * Complex.exp (θ * Complex.I) ^ j) =
        ((P.coeff j : ℝ) : ℂ) *
          Complex.exp (((((j : ℤ) - (q : ℤ) : ℤ) : ℝ) * θ : ℝ) * Complex.I) := by
      rw [← mul_assoc, mul_comm (Complex.exp _) (P.coeff j : ℂ), mul_assoc,
        ← Complex.exp_natCast_mul, ← Complex.exp_add]
      push_cast
      congr 2
      ring
    rw [hexp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  simp_rw [hint]
  have hsum_int : ∀ s : Finset ℕ,
      ∫ θ in -Real.pi..Real.pi,
          ∑ j ∈ s, (P.coeff j : ℝ) * Real.cos ((((j : ℤ) - (q : ℤ) : ℤ) : ℝ) * θ) =
        ∑ j ∈ s, ∫ θ in -Real.pi..Real.pi,
          (P.coeff j : ℝ) * Real.cos ((((j : ℤ) - (q : ℤ) : ℤ) : ℝ) * θ) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), ih]
  rw [hsum_int]
  simp_rw [intervalIntegral.integral_const_mul, integral_cos_int_mul]
  rw [Finset.sum_eq_single q]
  · simp only [sub_self, ite_true]
    have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
    field_simp [hpi]
  · intro j _ hj
    have hne : (j : ℤ) - (q : ℤ) ≠ 0 := by omega
    simp [hne]
  · intro hq
    exact absurd hmem hq

private lemma pathPolyRec_rot_binet (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) :
    Complex.exp (-(n : ℂ) * θ * Complex.I) *
        ((pathPolyRec n).map (Nat.castRingHom ℂ)).eval (Complex.exp (θ * Complex.I)) =
      ((1 + Complex.exp (-(θ : ℂ) * Complex.I)) / (2 * (pathRotDisc θ : ℂ))) *
        (((pathMuPlus θ : ℂ) ^ n - (pathMuMinus θ : ℂ) ^ n) +
          ((pathMuPlus θ : ℂ) ^ (n - 1) - (pathMuMinus θ : ℂ) ^ (n - 1))) := by
  let z : ℂ := Complex.exp (θ * Complex.I)
  let zi : ℂ := Complex.exp (-(θ : ℂ) * Complex.I)
  have hzz : z * zi = 1 := by
    change Complex.exp (θ * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1
    rw [← Complex.exp_add, show (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 by ring,
      Complex.exp_zero]
  have hsum_z : z + zi = 2 * (Real.cos θ : ℂ) := by
    dsimp only [z, zi]
    rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  have hpow_neg : ∀ r : ℕ, Complex.exp (-(r : ℂ) * θ * Complex.I) = zi ^ r := fun r ↦ by
    change Complex.exp (-(r : ℂ) * θ * Complex.I) = Complex.exp (-(θ : ℂ) * Complex.I) ^ r
    rw [← Complex.exp_natCast_mul]
    congr 1
    ring
  have hd_pos : 0 < pathRotDisc θ := lt_of_lt_of_le (by norm_num) (one_le_pathRotDisc θ)
  have hd_ne : (2 : ℂ) * (pathRotDisc θ : ℂ) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hd_pos.ne')
  have hdiff_mu : (pathMuPlus θ : ℂ) - (pathMuMinus θ : ℂ) = 2 * (pathRotDisc θ : ℂ) := by
    rw [pathMuPlus, pathMuMinus]
    push_cast
    ring
  have hsum_mu : (pathMuPlus θ : ℂ) + (pathMuMinus θ : ℂ) = 2 * (Real.cos θ : ℂ) := by
    rw [pathMuPlus, pathMuMinus]
    push_cast
    ring
  have hp_sq : (pathMuPlus θ : ℂ) ^ 2 =
      2 * (Real.cos θ : ℂ) * (pathMuPlus θ : ℂ) + 2 * (1 + (Real.cos θ : ℂ)) := by
    exact_mod_cast pathMuPlus_sq θ
  have hm_sq : (pathMuMinus θ : ℂ) ^ 2 =
      2 * (Real.cos θ : ℂ) * (pathMuMinus θ : ℂ) + 2 * (1 + (Real.cos θ : ℂ)) := by
    exact_mod_cast pathMuMinus_sq θ
  have hc1 : (1 + z ^ 2) * zi = 2 * (Real.cos θ : ℂ) := by
    calc (1 + z ^ 2) * zi = zi + z * (z * zi) := by ring
      _ = zi + z := by rw [hzz, mul_one]
      _ = 2 * (Real.cos θ : ℂ) := by rw [add_comm, hsum_z]
  have hc2 : z * (1 + z) ^ 2 * zi ^ 2 = 2 * (1 + (Real.cos θ : ℂ)) := by
    calc z * (1 + z) ^ 2 * zi ^ 2 = (z * zi) * (zi + 2 * (z * zi) + z * (z * zi)) := by ring
      _ = z + zi + 2 := by rw [hzz]; ring
      _ = 2 * (1 + (Real.cos θ : ℂ)) := by rw [hsum_z]; ring
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      rw [hpow_neg 1, pow_one, pow_one, pow_one, Nat.sub_self, pow_zero, pow_zero, sub_self,
        add_zero, hdiff_mu, div_mul_cancel₀ _ hd_ne, pathPolyRec]
      simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_X,
        Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
      change zi * (1 + z) = 1 + zi
      rw [mul_add, mul_one, mul_comm zi z, hzz, add_comm]
    | 2 =>
      rw [hpow_neg 2, show (2 : ℕ) - 1 = 1 by rfl, pow_one, pow_one, pathPolyRec]
      have hfac : ((pathMuPlus θ : ℂ) ^ 2 - (pathMuMinus θ : ℂ) ^ 2) +
            ((pathMuPlus θ : ℂ) - (pathMuMinus θ : ℂ)) =
          ((pathMuPlus θ : ℂ) - (pathMuMinus θ : ℂ)) *
            ((pathMuPlus θ : ℂ) + (pathMuMinus θ : ℂ) + 1) := by ring
      rw [hfac, hdiff_mu, hsum_mu]
      have hcancel : (1 + zi) / (2 * (pathRotDisc θ : ℂ)) *
            (2 * (pathRotDisc θ : ℂ) * (2 * (Real.cos θ : ℂ) + 1)) =
          (1 + zi) * (2 * (Real.cos θ : ℂ) + 1) := by
        rw [← mul_assoc, div_mul_cancel₀ _ hd_ne]
      rw [hcancel, ← hsum_z]
      simp only [Polynomial.map_add, Polynomial.map_one, ← Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_map,
        map_ofNat, map_one, Polynomial.eval₂_ofNat, pow_one, one_mul]
      change zi ^ 2 * (1 + 2 * z + 2 * z ^ 2 + z ^ 3) = (1 + zi) * (z + zi + 1)
      calc zi ^ 2 * (1 + 2 * z + 2 * z ^ 2 + z ^ 3)
          = zi ^ 2 + 2 * (z * zi) * zi + 2 * (z * zi) ^ 2 + (z * zi) ^ 2 * z := by ring
        _ = zi ^ 2 + 2 * zi + 2 + z := by rw [hzz]; ring
        _ = (1 + zi) * (z + zi + 1) - (z * zi - 1) := by ring
        _ = (1 + zi) * (z + zi + 1) := by rw [hzz]; ring
    | m + 3 =>
      have hrec := pathPolyRec (m + 3)
      rw [show pathPolyRec (m + 3) =
          (1 + Polynomial.X ^ 2) * pathPolyRec (m + 2) +
            Polynomial.X * (1 + Polynomial.X) ^ 2 * pathPolyRec (m + 1) from rfl]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hlhs :
          Complex.exp (-((m + 3 : ℕ) : ℂ) * θ * Complex.I) *
              ((1 + z ^ 2) * ((pathPolyRec (m + 2)).map (Nat.castRingHom ℂ)).eval z +
                z * (1 + z) ^ 2 * ((pathPolyRec (m + 1)).map (Nat.castRingHom ℂ)).eval z) =
            ((1 + z ^ 2) * zi) *
                (Complex.exp (-((m + 2 : ℕ) : ℂ) * θ * Complex.I) *
                  ((pathPolyRec (m + 2)).map (Nat.castRingHom ℂ)).eval z) +
              (z * (1 + z) ^ 2 * zi ^ 2) *
                (Complex.exp (-((m + 1 : ℕ) : ℂ) * θ * Complex.I) *
                  ((pathPolyRec (m + 1)).map (Nat.castRingHom ℂ)).eval z) := by
        rw [hpow_neg (m + 3), hpow_neg (m + 2), hpow_neg (m + 1)]
        ring
      change Complex.exp (-((m + 3 : ℕ) : ℂ) * θ * Complex.I) *
          ((1 + z ^ 2) * ((pathPolyRec (m + 2)).map (Nat.castRingHom ℂ)).eval z +
            z * (1 + z) ^ 2 * ((pathPolyRec (m + 1)).map (Nat.castRingHom ℂ)).eval z) = _
      rw [hlhs, hc1, hc2, ih (m + 2) (by omega) (by omega), ih (m + 1) (by omega) (by omega)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 - 1 = m + 1 by omega,
        show m + 1 - 1 = m by omega]
      have hpp1 : (pathMuPlus θ : ℂ) ^ (m + 3) =
          2 * (Real.cos θ : ℂ) * (pathMuPlus θ : ℂ) ^ (m + 2) +
            2 * (1 + (Real.cos θ : ℂ)) * (pathMuPlus θ : ℂ) ^ (m + 1) := by
        calc (pathMuPlus θ : ℂ) ^ (m + 3)
            = (pathMuPlus θ : ℂ) ^ 2 * (pathMuPlus θ : ℂ) ^ (m + 1) := by ring
          _ = _ := by rw [hp_sq]; ring
      have hpm1 : (pathMuMinus θ : ℂ) ^ (m + 3) =
          2 * (Real.cos θ : ℂ) * (pathMuMinus θ : ℂ) ^ (m + 2) +
            2 * (1 + (Real.cos θ : ℂ)) * (pathMuMinus θ : ℂ) ^ (m + 1) := by
        calc (pathMuMinus θ : ℂ) ^ (m + 3)
            = (pathMuMinus θ : ℂ) ^ 2 * (pathMuMinus θ : ℂ) ^ (m + 1) := by ring
          _ = _ := by rw [hm_sq]; ring
      have hpp0 : (pathMuPlus θ : ℂ) ^ (m + 2) =
          2 * (Real.cos θ : ℂ) * (pathMuPlus θ : ℂ) ^ (m + 1) +
            2 * (1 + (Real.cos θ : ℂ)) * (pathMuPlus θ : ℂ) ^ m := by
        calc (pathMuPlus θ : ℂ) ^ (m + 2)
            = (pathMuPlus θ : ℂ) ^ 2 * (pathMuPlus θ : ℂ) ^ m := by ring
          _ = _ := by rw [hp_sq]; ring
      have hpm0 : (pathMuMinus θ : ℂ) ^ (m + 2) =
          2 * (Real.cos θ : ℂ) * (pathMuMinus θ : ℂ) ^ (m + 1) +
            2 * (1 + (Real.cos θ : ℂ)) * (pathMuMinus θ : ℂ) ^ m := by
        calc (pathMuMinus θ : ℂ) ^ (m + 2)
            = (pathMuMinus θ : ℂ) ^ 2 * (pathMuMinus θ : ℂ) ^ m := by ring
          _ = _ := by rw [hm_sq]; ring
      rw [hpp1, hpm1, hpp0, hpm0]
      ring

private lemma coeff_poincarePoly_eq_bettiNumber (k : Type) [Field k]
    {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ) :
    (poincarePoly k G).coeff p = bettiNumber k G p := by
  rw [poincarePoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hp : p < Fintype.card V + Fintype.card (OrderedEdge G) + 1
  · rw [Finset.sum_eq_single p (fun q _ hq ↦ by simp [hq])
      (fun h ↦ absurd (Finset.mem_range.mpr hp) h)]
    simp
  · rw [bettiNumber_eq_zero_of_lt k G (by omega)]
    exact Finset.sum_eq_zero fun q hq ↦ by
      have hne : q ≠ p := ne_of_lt (by rw [Finset.mem_range] at hq; omega)
      simp [hne]

/-- Exact real Fourier integral representation for `b_{n + m}(P_n)` (obtained by rotating the
unit-circle Cauchy integral of `arXiv:2611.17014v2`, Theorem 6.4). -/
theorem pathBetti_fourier_integral (k : Type) [Field k] (n m : ℕ) (hn : 1 ≤ n) :
    (bettiNumber k (SimpleGraph.pathGraph n) (n + m) : ℝ) =
      (1 / (2 * Real.pi)) *
        ∫ θ in -Real.pi..Real.pi,
          ((Real.cos ((m : ℝ) * θ) + Real.cos (((m + 1 : ℕ) : ℝ) * θ)) /
            (2 * pathRotDisc θ)) *
            (pathMuPlus θ ^ (n - 1) * (1 + pathMuPlus θ) -
              pathMuMinus θ ^ (n - 1) * (1 + pathMuMinus θ)) := by
  rw [← coeff_poincarePoly_eq_bettiNumber k (SimpleGraph.pathGraph n) (n + m),
    poincarePoly_pathGraph_eq_rec k n, poly_coeff_eq_fourier]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hsplit : Complex.exp (-((n + m : ℕ) : ℂ) * θ * Complex.I) =
      Complex.exp (-(m : ℂ) * θ * Complex.I) * Complex.exp (-(n : ℂ) * θ * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hsplit, mul_assoc, pathPolyRec_rot_binet n hn θ]
  have hreal_part :
      ((pathMuPlus θ : ℂ) ^ n - (pathMuMinus θ : ℂ) ^ n) +
        ((pathMuPlus θ : ℂ) ^ (n - 1) - (pathMuMinus θ : ℂ) ^ (n - 1)) =
      ((pathMuPlus θ ^ (n - 1) * (1 + pathMuPlus θ) -
          pathMuMinus θ ^ (n - 1) * (1 + pathMuMinus θ) : ℝ) : ℂ) := by
    have hpn : (pathMuPlus θ : ℂ) ^ n = (pathMuPlus θ : ℂ) ^ (n - 1) * (pathMuPlus θ : ℂ) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    have hmn : (pathMuMinus θ : ℂ) ^ n = (pathMuMinus θ : ℂ) ^ (n - 1) * (pathMuMinus θ : ℂ) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    rw [hpn, hmn]
    push_cast
    ring
  have hcos_re :
      (Complex.exp (-(m : ℂ) * θ * Complex.I) * (1 + Complex.exp (-(θ : ℂ) * Complex.I))).re =
        Real.cos ((m : ℝ) * θ) + Real.cos (((m + 1 : ℕ) : ℝ) * θ) := by
    rw [mul_add, mul_one, ← Complex.exp_add, Complex.add_re]
    have h1 : (Complex.exp (-(m : ℂ) * θ * Complex.I)).re = Real.cos ((m : ℝ) * θ) := by
      rw [show -(m : ℂ) * θ * Complex.I = ((-(m : ℝ) * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I_re, show -(m : ℝ) * θ = -((m : ℝ) * θ) by ring,
        Real.cos_neg]
    have h2 : (Complex.exp (-(m : ℂ) * θ * Complex.I + -(θ : ℂ) * Complex.I)).re =
        Real.cos (((m + 1 : ℕ) : ℝ) * θ) := by
      rw [show -(m : ℂ) * θ * Complex.I + -(θ : ℂ) * Complex.I =
        ((-(((m + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    rw [h1, h2]
  rw [hreal_part]
  have hre_eq :
      (Complex.exp (-(m : ℂ) * θ * Complex.I) *
          ((1 + Complex.exp (-(θ : ℂ) * Complex.I)) / (2 * (pathRotDisc θ : ℂ)) *
            ((pathMuPlus θ ^ (n - 1) * (1 + pathMuPlus θ) -
                pathMuMinus θ ^ (n - 1) * (1 + pathMuMinus θ) : ℝ) : ℂ))) =
        (Complex.exp (-(m : ℂ) * θ * Complex.I) * (1 + Complex.exp (-(θ : ℂ) * Complex.I))) *
          (((pathMuPlus θ ^ (n - 1) * (1 + pathMuPlus θ) -
              pathMuMinus θ ^ (n - 1) * (1 + pathMuMinus θ)) / (2 * pathRotDisc θ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hre_eq, Complex.re_mul_ofReal, hcos_re]
  ring

/-! ### Saddle-point dominated convergence proof (Theorem 6.4) -/

private noncomputable def saddleL : ℝ := 1 + Real.sqrt 5
private noncomputable def saddleC : ℝ := (5 + 3 * Real.sqrt 5) / 20
private noncomputable def saddleF (θ : ℝ) : ℝ := pathMuPlus θ / saddleL

private noncomputable def saddleW (m : ℕ) (θ : ℝ) : ℝ :=
  ((Real.cos ((m : ℝ) * θ) + Real.cos (((m + 1 : ℕ) : ℝ) * θ)) / (2 * pathRotDisc θ)) *
    ((1 + pathMuPlus θ) / saddleL)

private lemma saddleL_pos : 0 < saddleL := by
  have : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  rw [saddleL]; linarith

private lemma saddleC_pos : 0 < saddleC := by
  have : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  rw [saddleC]; linarith

private lemma saddleF_nonneg (θ : ℝ) : 0 ≤ saddleF θ :=
  div_nonneg (pathMuPlus_nonneg θ) saddleL_pos.le

private lemma saddleF_zero : saddleF 0 = 1 := by
  rw [saddleF, pathMuPlus_zero, ← saddleL, div_self saddleL_pos.ne']

private lemma saddleW_zero (m : ℕ) : saddleW m 0 = saddleC := by
  rw [saddleW, mul_zero, mul_zero, Real.cos_zero, pathRotDisc_zero, pathMuPlus_zero,
    saddleL, saddleC]
  have h5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hL : 1 + Real.sqrt 5 ≠ 0 := saddleL_pos.ne'
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  field_simp [h5, hL]
  ring_nf
  rw [show Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5 by ring, hsq]
  ring

private lemma abs_saddleW_le_two (m : ℕ) (θ : ℝ) : |saddleW m θ| ≤ 2 := by
  rw [saddleW, abs_mul, abs_div, abs_div]
  have hd : 1 ≤ pathRotDisc θ := one_le_pathRotDisc θ
  have hL : 0 < saddleL := saddleL_pos
  have hc1 : |Real.cos ((m : ℝ) * θ)| ≤ 1 := Real.abs_cos_le_one ((m : ℝ) * θ)
  have hc2 : |Real.cos (((m + 1 : ℕ) : ℝ) * θ)| ≤ 1 := Real.abs_cos_le_one (((m + 1 : ℕ) : ℝ) * θ)
  have hcos : |Real.cos ((m : ℝ) * θ) + Real.cos (((m + 1 : ℕ) : ℝ) * θ)| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith)
  have hf1 : |Real.cos ((m : ℝ) * θ) + Real.cos (((m + 1 : ℕ) : ℝ) * θ)| /
      |2 * pathRotDisc θ| ≤ 1 := by
    rw [abs_of_pos (by linarith : (0 : ℝ) < 2 * pathRotDisc θ), div_le_one (by linarith)]
    linarith
  have hmu_lo : 0 ≤ pathMuPlus θ := pathMuPlus_nonneg θ
  have hmu_hi : pathMuPlus θ ≤ saddleL := pathMuPlus_le θ
  have hf2 : |1 + pathMuPlus θ| / |saddleL| ≤ 2 := by
    rw [abs_of_nonneg (by linarith), abs_of_pos hL, div_le_iff₀ hL]
    have h1L : 1 ≤ saddleL := by
      have : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
      rw [saddleL]; linarith
    linarith
  exact (mul_le_mul hf1 hf2 (by positivity) (by norm_num)).trans (by norm_num)

private lemma one_sub_saddleF_eq (θ : ℝ) :
    1 - saddleF θ =
      ((1 - Real.cos θ) / saddleL) *
        (1 + (4 - (1 - Real.cos θ)) / (Real.sqrt 5 + pathRotDisc θ)) := by
  have hL : saddleL ≠ 0 := saddleL_pos.ne'
  have hd_pos : 0 < Real.sqrt 5 + pathRotDisc θ := by
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5), one_le_pathRotDisc θ]
  have hdiff : Real.sqrt 5 - pathRotDisc θ =
      (1 - Real.cos θ) * (4 - (1 - Real.cos θ)) / (Real.sqrt 5 + pathRotDisc θ) := by
    rw [eq_div_iff hd_pos.ne']
    have hsq1 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hsq2 : pathRotDisc θ ^ 2 = (1 + Real.cos θ) ^ 2 + 1 := pathRotDisc_sq θ
    nlinarith
  rw [saddleF, pathMuPlus]
  field_simp [hL, hd_pos.ne']
  rw [eq_div_iff hd_pos.ne'] at hdiff
  rw [saddleL]
  nlinarith

private lemma saddleF_le_exp_neg_sq {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    saddleF θ ≤ Real.exp (-(2 / (Real.pi ^ 2 * saddleL)) * θ ^ 2) := by
  have hcos := Real.cos_le_one_sub_mul_cos_sq hθ
  have h1c : 2 / Real.pi ^ 2 * θ ^ 2 ≤ 1 - Real.cos θ := by linarith
  have hu_le : 1 - Real.cos θ ≤ 2 := by linarith [Real.neg_one_le_cos θ]
  have hden_pos : 0 < Real.sqrt 5 + pathRotDisc θ := by
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5), one_le_pathRotDisc θ]
  have hfac : 1 ≤ 1 + (4 - (1 - Real.cos θ)) / (Real.sqrt 5 + pathRotDisc θ) := by
    have : 0 ≤ (4 - (1 - Real.cos θ)) / (Real.sqrt 5 + pathRotDisc θ) :=
      div_nonneg (by linarith) hden_pos.le
    linarith
  have hsub : 2 / (Real.pi ^ 2 * saddleL) * θ ^ 2 ≤ 1 - saddleF θ := by
    rw [one_sub_saddleF_eq]
    calc 2 / (Real.pi ^ 2 * saddleL) * θ ^ 2
        = (2 / Real.pi ^ 2 * θ ^ 2) / saddleL := by ring
      _ ≤ (1 - Real.cos θ) / saddleL := by
          have := saddleL_pos.le; gcongr
      _ = ((1 - Real.cos θ) / saddleL) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hfac (div_nonneg (by linarith [Real.cos_le_one θ])
            saddleL_pos.le)
  have hle : saddleF θ ≤ -(2 / (Real.pi ^ 2 * saddleL)) * θ ^ 2 + 1 := by linarith
  exact hle.trans (Real.add_one_le_exp _)

private lemma tendsto_mul_one_sub_cos_div_sqrt (t : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - Real.cos (t / Real.sqrt n)))
      atTop (nhds (t ^ 2 / 2)) := by
  have h0 : Tendsto (fun n : ℕ ↦ t ^ 4 / (24 * (n : ℝ))) atTop (nhds 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hmul : Tendsto (fun n : ℕ ↦ (t ^ 4 / 24) * (n : ℝ)⁻¹) atTop (nhds 0) := by
      simpa using hinv.const_mul (t ^ 4 / 24)
    exact hmul.congr fun n ↦ by ring
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0)
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  let y : ℝ := t / (2 * Real.sqrt (n : ℝ))
  have hcos : 1 - Real.cos (t / Real.sqrt n) = 2 * Real.sin y ^ 2 := by
    have hy2 : t / Real.sqrt (n : ℝ) = 2 * y := by dsimp [y]; field_simp [hsq_pos.ne']
    rw [hy2, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq y]
  have hy2 : 2 * (n : ℝ) * y ^ 2 = t ^ 2 / 2 := by
    dsimp [y]
    field_simp [hsq_pos.ne']
    nlinarith
  have hsub : (n : ℝ) * (1 - Real.cos (t / Real.sqrt n)) - t ^ 2 / 2 =
      2 * (n : ℝ) * (Real.sin y ^ 2 - y ^ 2) := by
    rw [hcos, ← hy2]; ring
  rw [Real.norm_eq_abs, hsub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
  have hsin_sub : |Real.sin y - y| ≤ |y| ^ 3 / 6 := by
    rw [abs_sub_comm]; exact Real.abs_sub_sin_le y
  have hsin_add : |Real.sin y + y| ≤ 2 * |y| := by
    have hsy : |Real.sin y| ≤ |y| := Real.abs_sin_le_abs
    exact (abs_add_le _ _).trans (by linarith)
  have hdiff_sq : |Real.sin y ^ 2 - y ^ 2| ≤ y ^ 4 / 3 := by
    rw [show Real.sin y ^ 2 - y ^ 2 = (Real.sin y - y) * (Real.sin y + y) by ring, abs_mul]
    calc |Real.sin y - y| * |Real.sin y + y|
        ≤ (|y| ^ 3 / 6) * (2 * |y|) := mul_le_mul hsin_sub hsin_add (abs_nonneg _) (by positivity)
      _ = |y| ^ 4 / 3 := by ring
      _ = y ^ 4 / 3 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  calc 2 * (n : ℝ) * |Real.sin y ^ 2 - y ^ 2|
      ≤ 2 * (n : ℝ) * (y ^ 4 / 3) := by gcongr
    _ = t ^ 4 / (24 * (n : ℝ)) := by
        dsimp [y]
        have hsq4 : Real.sqrt (n : ℝ) ^ 4 = (n : ℝ) ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]
        field_simp [hsq_pos.ne', hn_pos.ne']
        rw [hsq4]
        ring

private lemma tendsto_saddleF_pow (t : ℝ) :
    Tendsto (fun n : ℕ ↦ saddleF (t / Real.sqrt n) ^ (n - 1))
      atTop (nhds (Real.exp (-(saddleC / 2) * t ^ 2))) := by
  have ht0 : Tendsto (fun n : ℕ ↦ t / Real.sqrt n) atTop (nhds 0) := by
    have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsq).const_mul t
  have hcos_t : Tendsto (fun n : ℕ ↦ Real.cos (t / Real.sqrt n)) atTop (nhds 1) := by
    simpa [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp ht0
  have hd_t : Tendsto (fun n : ℕ ↦ pathRotDisc (t / Real.sqrt n)) atTop (nhds (Real.sqrt 5)) := by
    have hcont : Continuous pathRotDisc := by unfold pathRotDisc; fun_prop
    simpa [Function.comp_def, pathRotDisc_zero] using (hcont.tendsto 0).comp ht0
  have hf_t : Tendsto (fun n : ℕ ↦ saddleF (t / Real.sqrt n)) atTop (nhds 1) := by
    have hcont : Continuous saddleF := by unfold saddleF pathMuPlus pathRotDisc; fun_prop
    simpa [Function.comp_def, saddleF_zero] using (hcont.tendsto 0).comp ht0
  have hfactor : Tendsto (fun n : ℕ ↦
      (1 / saddleL) * (1 + (4 - (1 - Real.cos (t / Real.sqrt n))) /
        (Real.sqrt 5 + pathRotDisc (t / Real.sqrt n))))
      atTop (nhds saddleC) := by
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).add
      (((tendsto_const_nhds (x := (4 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hcos_t)).div
        ((tendsto_const_nhds (x := Real.sqrt 5)).add hd_t)
        (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]))).const_mul (1 / saddleL)
    have heq : (1 / saddleL) * (1 + (4 - (1 - 1)) / (Real.sqrt 5 + Real.sqrt 5)) = saddleC := by
      have h5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hL : 1 + Real.sqrt 5 ≠ 0 := saddleL_pos.ne'
      have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      rw [saddleL, saddleC]
      field_simp [h5, hL]
      ring_nf
      rw [show Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5 by ring, hsq]
      ring
    rwa [heq] at hlim
  have hns : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - saddleF (t / Real.sqrt n)))
      atTop (nhds (saddleC / 2 * t ^ 2)) := by
    have hmul := (tendsto_mul_one_sub_cos_div_sqrt t).mul hfactor
    rw [show t ^ 2 / 2 * saddleC = saddleC / 2 * t ^ 2 by ring] at hmul
    refine hmul.congr fun n ↦ ?_
    rw [one_sub_saddleF_eq]
    ring
  have hratio : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 - (n : ℝ)⁻¹) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [Nat.cast_sub hn, Nat.cast_one]
    field_simp [hn_ne]
  have hlow : Tendsto (fun n : ℕ ↦
      -(((n - 1 : ℕ) : ℝ) / (n : ℝ)) * ((n : ℝ) * (1 - saddleF (t / Real.sqrt n))) /
        saddleF (t / Real.sqrt n)) atTop (nhds (-(saddleC / 2) * t ^ 2)) := by
    have hdiv := (hratio.neg.mul hns).div hf_t one_ne_zero
    simpa [Pi.div_def, neg_mul] using hdiv
  have hhigh : Tendsto (fun n : ℕ ↦
      -(((n - 1 : ℕ) : ℝ) / (n : ℝ)) * ((n : ℝ) * (1 - saddleF (t / Real.sqrt n))))
      atTop (nhds (-(saddleC / 2) * t ^ 2)) := by
    simpa [neg_mul] using (hratio.neg.mul hns)
  have hlog : Tendsto (fun n : ℕ ↦
      ((n - 1 : ℕ) : ℝ) * Real.log (saddleF (t / Real.sqrt n)))
      atTop (nhds (-(saddleC / 2) * t ^ 2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · filter_upwards [hf_t.eventually (Ioi_mem_nhds one_pos),
        Filter.eventually_ge_atTop 1] with n hfp hn
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have h1 := Real.one_sub_inv_le_log_of_pos hfp
      have hrew : 1 - (saddleF (t / Real.sqrt n))⁻¹ =
          -(1 - saddleF (t / Real.sqrt n)) / saddleF (t / Real.sqrt n) := by
        field_simp [hfp.ne']
        ring
      rw [hrew] at h1
      have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (n - 1))
      calc -(((n - 1 : ℕ) : ℝ) / (n : ℝ)) * ((n : ℝ) * (1 - saddleF (t / Real.sqrt n))) /
              saddleF (t / Real.sqrt n)
          = ((n - 1 : ℕ) : ℝ) * (-(1 - saddleF (t / Real.sqrt n)) / saddleF (t / Real.sqrt n)) :=
              by field_simp [hn_ne, hfp.ne']
        _ ≤ ((n - 1 : ℕ) : ℝ) * Real.log (saddleF (t / Real.sqrt n)) := this
    · filter_upwards [hf_t.eventually (Ioi_mem_nhds one_pos),
        Filter.eventually_ge_atTop 1] with n hfp hn
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have h1 : Real.log (saddleF (t / Real.sqrt n)) ≤ -(1 - saddleF (t / Real.sqrt n)) := by
        linarith [Real.log_le_sub_one_of_pos hfp]
      have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (n - 1))
      calc ((n - 1 : ℕ) : ℝ) * Real.log (saddleF (t / Real.sqrt n))
          ≤ ((n - 1 : ℕ) : ℝ) * -(1 - saddleF (t / Real.sqrt n)) := this
        _ = -(((n - 1 : ℕ) : ℝ) / (n : ℝ)) * ((n : ℝ) * (1 - saddleF (t / Real.sqrt n))) := by
              field_simp [hn_ne]
  have hexp := (Real.continuous_exp.tendsto _).comp hlog
  refine hexp.congr' ?_
  filter_upwards [hf_t.eventually (Ioi_mem_nhds one_pos)] with n hfp
  dsimp only [Function.comp_def]
  rw [Real.exp_natCast_mul, Real.exp_log hfp]

private lemma tendsto_saddlePlus_integral (m : ℕ) :
    Tendsto (fun n : ℕ ↦
      Real.sqrt (n : ℝ) / saddleL ^ n *
        ((1 / (2 * Real.pi)) *
          ∫ θ in -Real.pi..Real.pi,
            ((Real.cos ((m : ℝ) * θ) + Real.cos (((m + 1 : ℕ) : ℝ) * θ)) /
              (2 * pathRotDisc θ)) *
              (pathMuPlus θ ^ (n - 1) * (1 + pathMuPlus θ))))
      atTop (nhds (Real.sqrt ((5 + 3 * Real.sqrt 5) / (40 * Real.pi)))) := by
  let F : ℕ → ℝ → ℝ := fun n t ↦
    (Set.Ioc (-(Real.pi * Real.sqrt n)) (Real.pi * Real.sqrt n)).indicator
      (fun u ↦ saddleW m (u / Real.sqrt n) * saddleF (u / Real.sqrt n) ^ (n - 1)) t
  let bound : ℝ → ℝ := fun t ↦ 2 * Real.exp (-(1 / (Real.pi ^ 2 * saddleL)) * t ^ 2)
  have hL : 0 < saddleL := saddleL_pos
  have hC : 0 < saddleC := saddleC_pos
  have hcont_w : Continuous (saddleW m) := by
    have hd_cont : Continuous pathRotDisc := by unfold pathRotDisc; fun_prop
    have hm_cont : Continuous pathMuPlus := by unfold pathMuPlus; fun_prop
    unfold saddleW
    refine (Continuous.div (by fun_prop) (continuous_const.mul hd_cont) fun θ ↦ ?_).mul
      ((continuous_const.add hm_cont).div_const saddleL)
    change 2 * pathRotDisc θ ≠ 0
    linarith [one_le_pathRotDisc θ]
  have hcont_f : Continuous saddleF := by unfold saddleF pathMuPlus pathRotDisc; fun_prop
  have hmeas : ∀ᶠ n : ℕ in atTop, AEStronglyMeasurable (F n) volume := by
    refine Eventually.of_forall fun n ↦ ?_
    have hcont : Continuous (fun u : ℝ ↦
        saddleW m (u / Real.sqrt n) * saddleF (u / Real.sqrt n) ^ (n - 1)) :=
      (hcont_w.comp (continuous_id.div_const _)).mul
        ((hcont_f.comp (continuous_id.div_const _)).pow _)
    exact hcont.aestronglyMeasurable.indicator measurableSet_Ioc
  have hbound_int : Integrable bound volume :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (Real.pi ^ 2 * saddleL))).const_mul 2
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ᵐ t ∂volume, ‖F n t‖ ≤ bound t := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    refine Eventually.of_forall fun t ↦ ?_
    by_cases ht : t ∈ Set.Ioc (-(Real.pi * Real.sqrt n)) (Real.pi * Real.sqrt n)
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      have habs : |t / Real.sqrt (n : ℝ)| ≤ Real.pi := by
        rw [abs_div, abs_of_pos hsq_pos, div_le_iff₀ hsq_pos, abs_le]
        exact ⟨ht.1.le, ht.2⟩
      have hf_nn : 0 ≤ saddleF (t / Real.sqrt n) := saddleF_nonneg _
      have hf_exp : saddleF (t / Real.sqrt n) ^ (n - 1) ≤
          Real.exp (-(1 / (Real.pi ^ 2 * saddleL)) * t ^ 2) := by
        calc saddleF (t / Real.sqrt n) ^ (n - 1)
            ≤ Real.exp (-(2 / (Real.pi ^ 2 * saddleL)) * (t / Real.sqrt n) ^ 2) ^ (n - 1) :=
                pow_le_pow_left₀ hf_nn (saddleF_le_exp_neg_sq habs) _
          _ = Real.exp (((n - 1 : ℕ) : ℝ) *
                (-(2 / (Real.pi ^ 2 * saddleL)) * (t / Real.sqrt n) ^ 2)) := by
                rw [Real.exp_natCast_mul]
          _ ≤ Real.exp (-(1 / (Real.pi ^ 2 * saddleL)) * t ^ 2) := by
                refine Real.exp_le_exp.mpr ?_
                have hhalf : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
                  have : n ≤ 2 * (n - 1) := by omega
                  exact_mod_cast this
                have hdiv : (t / Real.sqrt (n : ℝ)) ^ 2 = t ^ 2 / (n : ℝ) := by
                  rw [div_pow, hsq]
                rw [hdiv]
                have hbase : 0 ≤ 1 / (Real.pi ^ 2 * saddleL) * t ^ 2 := by positivity
                have hge : 1 ≤ 2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ) := (one_le_div hn_pos).mpr hhalf
                have hcoeff : 1 / (Real.pi ^ 2 * saddleL) * t ^ 2 ≤
                    2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ) * (1 / (Real.pi ^ 2 * saddleL) * t ^ 2) := by
                  simpa using mul_le_mul_of_nonneg_right hge hbase
                have hneg_eq : ((n - 1 : ℕ) : ℝ) *
                      (-(2 / (Real.pi ^ 2 * saddleL)) * (t ^ 2 / (n : ℝ))) =
                    -(2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ) * (1 / (Real.pi ^ 2 * saddleL) * t ^ 2)) :=
                  by ring
                rw [hneg_eq]
                linarith
      simp only [F, Set.indicator_of_mem ht, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (pow_nonneg hf_nn _), bound]
      exact mul_le_mul (abs_saddleW_le_two m _) hf_exp (pow_nonneg hf_nn _) (by norm_num)
    · simp only [F, Set.indicator_of_notMem ht, norm_zero, bound]
      positivity
  have hlim : ∀ᵐ t ∂volume, Tendsto (fun n ↦ F n t) atTop
      (nhds (saddleC * Real.exp (-(saddleC / 2) * t ^ 2))) := by
    refine Eventually.of_forall fun t ↦ ?_
    have hw : Tendsto (fun n : ℕ ↦ saddleW m (t / Real.sqrt n)) atTop (nhds saddleC) := by
      have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have ht0 : Tendsto (fun n : ℕ ↦ t / Real.sqrt n) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsq).const_mul t
      simpa [Function.comp_def, saddleW_zero m] using (hcont_w.tendsto 0).comp ht0
    refine (hw.mul (tendsto_saddleF_pow t)).congr' ?_
    have hpi_sq : Tendsto (fun n : ℕ ↦ Real.pi * Real.sqrt n) atTop atTop :=
      Tendsto.const_mul_atTop Real.pi_pos
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [hpi_sq.eventually (Ici_mem_atTop (|t| + 1))] with n hn
    have hmem : t ∈ Set.Ioc (-(Real.pi * Real.sqrt n)) (Real.pi * Real.sqrt n) := by
      have := abs_le.mp (show |t| ≤ Real.pi * Real.sqrt n - 1 by linarith)
      exact ⟨by linarith, by linarith⟩
    dsimp only [F]
    exact (Set.indicator_of_mem hmem
      (fun u ↦ saddleW m (u / Real.sqrt n) * saddleF (u / Real.sqrt n) ^ (n - 1))).symm
  have hdct := (MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    bound hmeas hbound hbound_int hlim).const_mul (1 / (2 * Real.pi))
  have hgauss : (1 / (2 * Real.pi)) * ∫ t : ℝ, saddleC * Real.exp (-(saddleC / 2) * t ^ 2) =
      Real.sqrt ((5 + 3 * Real.sqrt 5) / (40 * Real.pi)) := by
    rw [integral_const_mul, integral_gaussian (saddleC / 2)]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hlhs_nn : 0 ≤ (1 / (2 * Real.pi)) * (saddleC * Real.sqrt (Real.pi / (saddleC / 2))) := by
      positivity
    refine ((Real.sqrt_eq_iff_eq_sq (by positivity) hlhs_nn).mpr ?_).symm
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), saddleC]
    field_simp [hpi.ne']
    ring
  rw [hgauss] at hdct
  refine hdct.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hrew : ∫ θ in -Real.pi..Real.pi,
        ((Real.cos ((m : ℝ) * θ) + Real.cos (((m + 1 : ℕ) : ℝ) * θ)) / (2 * pathRotDisc θ)) *
          (pathMuPlus θ ^ (n - 1) * (1 + pathMuPlus θ)) =
      saddleL ^ n * ∫ θ in -Real.pi..Real.pi, saddleW m θ * saddleF θ ^ (n - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hLn : saddleL ^ n = saddleL ^ (n - 1) * saddleL := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    rw [hLn, saddleW, saddleF, div_pow]
    field_simp [hL.ne', pow_ne_zero (n - 1) hL.ne']
  have hsub : Real.sqrt (n : ℝ) *
        ∫ θ in -Real.pi..Real.pi, saddleW m θ * saddleF θ ^ (n - 1) =
      ∫ t : ℝ, F n t := by
    have hle : -(Real.pi * Real.sqrt n) ≤ Real.pi * Real.sqrt n := by
      have : 0 ≤ Real.pi * Real.sqrt n := by positivity
      linarith
    rw [show ∫ t : ℝ, F n t = ∫ t in Set.Ioc (-(Real.pi * Real.sqrt n)) (Real.pi * Real.sqrt n),
          saddleW m (t / Real.sqrt n) * saddleF (t / Real.sqrt n) ^ (n - 1) from
        MeasureTheory.integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le hle,
      show -(Real.pi * Real.sqrt n) = -Real.pi * Real.sqrt n by ring]
    have hcomp := intervalIntegral.integral_comp_div
      (f := fun u ↦ saddleW m u * saddleF u ^ (n - 1)) hsq_pos.ne'
      (a := -Real.pi * Real.sqrt n) (b := Real.pi * Real.sqrt n)
    rw [mul_div_cancel_right₀ _ hsq_pos.ne', mul_div_cancel_right₀ _ hsq_pos.ne'] at hcomp
    simpa [smul_eq_mul] using hcomp.symm
  rw [hrew, ← hsub]
  field_simp [hL.ne']

private lemma tendsto_saddleMinus_integral (m : ℕ) :
    Tendsto (fun n : ℕ ↦
      Real.sqrt (n : ℝ) / saddleL ^ n *
        ((1 / (2 * Real.pi)) *
          ∫ θ in -Real.pi..Real.pi,
            ((Real.cos ((m : ℝ) * θ) + Real.cos (((m + 1 : ℕ) : ℝ) * θ)) /
              (2 * pathRotDisc θ)) *
              (pathMuMinus θ ^ (n - 1) * (1 + pathMuMinus θ))))
      atTop (nhds 0) := by
  have hr : 1 < saddleL / 2 := by
    have : 2 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    rw [saddleL]; linarith
  have hdom : Tendsto (fun n : ℕ ↦ (3 / 2 : ℝ) * ((n : ℝ) ^ 1 / (saddleL / 2) ^ n))
      atTop (nhds 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1 hr).const_mul (3 / 2 : ℝ)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom)
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hL : 0 < saddleL := saddleL_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnorm_int :
      ‖∫ θ in -Real.pi..Real.pi,
          ((Real.cos ((m : ℝ) * θ) + Real.cos (((m + 1 : ℕ) : ℝ) * θ)) / (2 * pathRotDisc θ)) *
            (pathMuMinus θ ^ (n - 1) * (1 + pathMuMinus θ))‖ ≤
        (3 * (2 : ℝ) ^ (n - 1)) * (2 * Real.pi) := by
    have hle : -Real.pi ≤ Real.pi := by linarith
    have hpt : ∀ θ ∈ Set.uIoc (-Real.pi) Real.pi,
        ‖((Real.cos ((m : ℝ) * θ) + Real.cos (((m + 1 : ℕ) : ℝ) * θ)) / (2 * pathRotDisc θ)) *
            (pathMuMinus θ ^ (n - 1) * (1 + pathMuMinus θ))‖ ≤ 3 * (2 : ℝ) ^ (n - 1) := by
      intro θ _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_div]
      have hd : 1 ≤ pathRotDisc θ := one_le_pathRotDisc θ
      have hc1 : |Real.cos ((m : ℝ) * θ)| ≤ 1 := Real.abs_cos_le_one ((m : ℝ) * θ)
      have hc2 : |Real.cos (((m + 1 : ℕ) : ℝ) * θ)| ≤ 1 :=
        Real.abs_cos_le_one (((m + 1 : ℕ) : ℝ) * θ)
      have hd_pos : 0 < 2 * pathRotDisc θ := by linarith
      have hf1 : |Real.cos ((m : ℝ) * θ) + Real.cos (((m + 1 : ℕ) : ℝ) * θ)| /
          |2 * pathRotDisc θ| ≤ 1 := by
        rw [abs_of_pos hd_pos, div_le_one hd_pos]
        have hsum : |Real.cos ((m : ℝ) * θ) + Real.cos (((m + 1 : ℕ) : ℝ) * θ)| ≤ 2 :=
          (abs_add_le _ _).trans (by linarith)
        linarith
      have hmu : |pathMuMinus θ| ≤ 2 := abs_pathMuMinus_le_two θ
      have h1mu : |1 + pathMuMinus θ| ≤ 3 :=
        (abs_add_le _ _).trans (by rw [abs_one]; linarith)
      have hpow : |pathMuMinus θ| ^ (n - 1) ≤ (2 : ℝ) ^ (n - 1) :=
        pow_le_pow_left₀ (abs_nonneg _) hmu _
      calc _ ≤ 1 * ((2 : ℝ) ^ (n - 1) * 3) :=
            mul_le_mul hf1 (mul_le_mul hpow h1mu (abs_nonneg _) (by positivity))
              (by positivity) (by norm_num)
        _ = 3 * (2 : ℝ) ^ (n - 1) := by ring
    have := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have habs_pi : |Real.pi - -Real.pi| = 2 * Real.pi := by
      rw [sub_neg_eq_add, abs_of_pos (by linarith)]
      ring
    rwa [habs_pi] at this
  have hsq_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  calc Real.sqrt (n : ℝ) / saddleL ^ n *
          ((1 / (2 * Real.pi)) *
            ‖∫ θ in -Real.pi..Real.pi,
              ((Real.cos ((m : ℝ) * θ) + Real.cos (((m + 1 : ℕ) : ℝ) * θ)) /
                (2 * pathRotDisc θ)) *
                (pathMuMinus θ ^ (n - 1) * (1 + pathMuMinus θ))‖)
      ≤ (n : ℝ) / saddleL ^ n * ((1 / (2 * Real.pi)) * ((3 * (2 : ℝ) ^ (n - 1)) * (2 * Real.pi))) :=
          mul_le_mul (by gcongr) (mul_le_mul_of_nonneg_left hnorm_int (by positivity))
            (by positivity) (by positivity)
    _ = (3 / 2 : ℝ) * ((n : ℝ) ^ 1 / (saddleL / 2) ^ n) := by
          have h2n : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
          rw [pow_one, div_pow, h2n]
          field_simp [hpi.ne', hL.ne', pow_ne_zero n hL.ne']

/-- Scaled saddle-point limit for path-graph Betti numbers (`arXiv:2611.17014v2`, Theorem 6.4):
`√n / (1 + √5)^n * b_{n + m}(P_n) → √((5 + 3 √5) / (40 π))`, over any field `k`. -/
theorem pathBetti_saddlePoint_scaled (k : Type) [Field k] (m : ℕ) :
    Tendsto (fun n : ℕ ↦
      Real.sqrt (n : ℝ) / (1 + Real.sqrt 5) ^ n *
        (bettiNumber k (SimpleGraph.pathGraph n) (n + m) : ℝ))
      atTop (nhds (Real.sqrt ((5 + 3 * Real.sqrt 5) / (40 * Real.pi)))) := by
  have hcomb := (tendsto_saddlePlus_integral m).sub (tendsto_saddleMinus_integral m)
  rw [sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [pathBetti_fourier_integral k n m hn]
  have hI1 : IntervalIntegrable (fun θ : ℝ ↦
      ((Real.cos ((m : ℝ) * θ) + Real.cos (((m + 1 : ℕ) : ℝ) * θ)) / (2 * pathRotDisc θ)) *
        (pathMuPlus θ ^ (n - 1) * (1 + pathMuPlus θ))) volume (-Real.pi) Real.pi := by
    have hd_cont : Continuous pathRotDisc := by unfold pathRotDisc; fun_prop
    have hm_cont : Continuous pathMuPlus := by unfold pathMuPlus; fun_prop
    refine Continuous.intervalIntegrable ?_ _ _
    refine (Continuous.div (by fun_prop) (continuous_const.mul hd_cont) fun θ ↦ ?_).mul
      ((hm_cont.pow _).mul (continuous_const.add hm_cont))
    change 2 * pathRotDisc θ ≠ 0
    linarith [one_le_pathRotDisc θ]
  have hI2 : IntervalIntegrable (fun θ : ℝ ↦
      ((Real.cos ((m : ℝ) * θ) + Real.cos (((m + 1 : ℕ) : ℝ) * θ)) / (2 * pathRotDisc θ)) *
        (pathMuMinus θ ^ (n - 1) * (1 + pathMuMinus θ))) volume (-Real.pi) Real.pi := by
    have hd_cont : Continuous pathRotDisc := by unfold pathRotDisc; fun_prop
    have hm_cont : Continuous pathMuMinus := by unfold pathMuMinus; fun_prop
    refine Continuous.intervalIntegrable ?_ _ _
    refine (Continuous.div (by fun_prop) (continuous_const.mul hd_cont) fun θ ↦ ?_).mul
      ((hm_cont.pow _).mul (continuous_const.add hm_cont))
    change 2 * pathRotDisc θ ≠ 0
    linarith [one_le_pathRotDisc θ]
  have hsub :
      ∫ θ in -Real.pi..Real.pi,
          ((Real.cos ((m : ℝ) * θ) + Real.cos (((m + 1 : ℕ) : ℝ) * θ)) / (2 * pathRotDisc θ)) *
            (pathMuPlus θ ^ (n - 1) * (1 + pathMuPlus θ) -
              pathMuMinus θ ^ (n - 1) * (1 + pathMuMinus θ)) =
        (∫ θ in -Real.pi..Real.pi,
            ((Real.cos ((m : ℝ) * θ) + Real.cos (((m + 1 : ℕ) : ℝ) * θ)) / (2 * pathRotDisc θ)) *
              (pathMuPlus θ ^ (n - 1) * (1 + pathMuPlus θ))) -
          ∫ θ in -Real.pi..Real.pi,
            ((Real.cos ((m : ℝ) * θ) + Real.cos (((m + 1 : ℕ) : ℝ) * θ)) / (2 * pathRotDisc θ)) *
              (pathMuMinus θ ^ (n - 1) * (1 + pathMuMinus θ)) := by
    simp_rw [mul_sub]
    exact intervalIntegral.integral_sub hI1 hI2
  rw [hsub, saddleL]
  ring

/-- Saddle-point asymptotic equivalence for path-graph Betti numbers (`arXiv:2611.17014v2`,
Theorem 6.4): for any fixed `m : ℕ` and any field `k`,
`b_{n + m}(P_n) ~ √((5 + 3 √5) / (40 π n)) * (1 + √5) ^ n` as `n → ∞`. -/
theorem pathBetti_saddlePoint_asymptotic (k : Type) [Field k] (m : ℕ) :
    Tendsto (fun n : ℕ ↦
      (bettiNumber k (SimpleGraph.pathGraph n) (n + m) : ℝ) /
        (Real.sqrt ((5 + 3 * Real.sqrt 5) / (40 * Real.pi * (n : ℝ))) *
          (1 + Real.sqrt 5) ^ n))
      atTop (nhds 1) := by
  let c : ℝ := Real.sqrt ((5 + 3 * Real.sqrt 5) / (40 * Real.pi))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by
    have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)
    have := Real.pi_pos
    positivity)
  have hdiv := (pathBetti_saddlePoint_scaled k m).div_const c
  rw [div_self hc_pos.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_eq : Real.sqrt ((5 + 3 * Real.sqrt 5) / (40 * Real.pi * (n : ℝ))) =
      c / Real.sqrt (n : ℝ) := by
    rw [show (5 + 3 * Real.sqrt 5) / (40 * Real.pi * (n : ℝ)) =
      ((5 + 3 * Real.sqrt 5) / (40 * Real.pi)) / (n : ℝ) by ring,
      Real.sqrt_div (by positivity)]
  rw [hsqrt_eq]
  field_simp [hc_pos.ne', hsq_pos.ne', pow_ne_zero n saddleL_pos.ne']

end DaniMainkar
