/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.PathGraphs.TotalPoly
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Remaining results of `arXiv:2611.17014v2`: vanishing order, GFs, Binet & limits

Completes all algebraic and real-analytic results of `arXiv:2611.17014v2` (leaving only the
complex-analytic saddle-point Theorem 6.4 for Phase 5), over an arbitrary field `k`:

* `DaniMainkar.pathEssPoincarePoly_vanishing_order` (Corollary 4.4)
* `DaniMainkar.pathEssPoincarePoly_gf` (Theorem 4.3 generating function)
* `DaniMainkar.pathPoincarePoly_gf` (Theorem 5.4 generating function)
* `DaniMainkar.pathPoincarePoly_binet` (Theorem 5.5 Binet-style algebraic formula)
* `DaniMainkar.pathTotalBetti_asymptotic` (Theorem 6.1 asymptotic)
* `DaniMainkar.pathTotalBetti_tirao_ratio_tendsto` (Remark 6.2 exponential gap over Tirao)
-/

@[expose] public section

namespace DaniMainkar

open Filter Topology

/-! ### Corollary 4.4 — Order of vanishing of essential Poincaré polynomials -/

private lemma coeff_pathEssPolyRec_step (m p : ℕ) :
    (pathEssPolyRec (m + 4)).coeff p =
      (if 2 ≤ p then (pathEssPolyRec (m + 3)).coeff (p - 2) else 0) +
      3 * (if 2 ≤ p then (pathEssPolyRec (m + 2)).coeff (p - 2) else 0) +
      (if 3 ≤ p then (pathEssPolyRec (m + 2)).coeff (p - 3) else 0) +
      (if 2 ≤ p then (pathEssPolyRec (m + 1)).coeff (p - 2) else 0) +
      (if 3 ≤ p then (pathEssPolyRec (m + 1)).coeff (p - 3) else 0) := by
  have hrew : pathEssPolyRec (m + 4) =
      Polynomial.X ^ 2 * pathEssPolyRec (m + 3) +
      Polynomial.C 3 * (Polynomial.X ^ 2 * pathEssPolyRec (m + 2)) +
      Polynomial.X ^ 3 * pathEssPolyRec (m + 2) +
      Polynomial.X ^ 2 * pathEssPolyRec (m + 1) +
      Polynomial.X ^ 3 * pathEssPolyRec (m + 1) := by
    rw [pathEssPolyRec]
    change _ = _ + (3 : Polynomial ℕ) * _ + _ + _ + _
    ring
  rw [hrew]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']

private lemma pathEssPolyRec_vanishing_aux (r : ℕ) :
    ((∀ p < 2 * r + 1, (pathEssPolyRec (3 * r + 1)).coeff p = 0) ∧
      (pathEssPolyRec (3 * r + 1)).coeff (2 * r + 1) = 1) ∧
    ((∀ p < 2 * r + 2, (pathEssPolyRec (3 * r + 2)).coeff p = 0) ∧
      (pathEssPolyRec (3 * r + 2)).coeff (2 * r + 2) = 3 * r + 2) ∧
    ((∀ p < 2 * r + 2, (pathEssPolyRec (3 * r + 3)).coeff p = 0) ∧
      (pathEssPolyRec (3 * r + 3)).coeff (2 * r + 2) = 1) := by
  induction r with
  | zero =>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro p hp; interval_cases p; simp [pathEssPolyRec]
    · simp [pathEssPolyRec]
    · intro p hp; interval_cases p <;> simp [pathEssPolyRec]
    · simp [pathEssPolyRec]
    · intro p hp; interval_cases p <;> simp [pathEssPolyRec]
    · simp [pathEssPolyRec]
  | succ r ih =>
    rcases ih with ⟨⟨h1z, h1c⟩, ⟨h2z, h2c⟩, ⟨h3z, h3c⟩⟩
    have h1'z : ∀ p < 2 * (r + 1) + 1, (pathEssPolyRec (3 * (r + 1) + 1)).coeff p = 0 := by
      intro p hp
      rw [show 3 * (r + 1) + 1 = 3 * r + 4 by omega, coeff_pathEssPolyRec_step]
      have a : (if 2 ≤ p then (pathEssPolyRec (3 * r + 3)).coeff (p - 2) else 0) = 0 := by
        split_ifs with h
        · exact h3z (p - 2) (by omega)
        · rfl
      have b : (if 2 ≤ p then (pathEssPolyRec (3 * r + 2)).coeff (p - 2) else 0) = 0 := by
        split_ifs with h
        · exact h2z (p - 2) (by omega)
        · rfl
      have c : (if 3 ≤ p then (pathEssPolyRec (3 * r + 2)).coeff (p - 3) else 0) = 0 := by
        split_ifs with h
        · exact h2z (p - 3) (by omega)
        · rfl
      have d : (if 2 ≤ p then (pathEssPolyRec (3 * r + 1)).coeff (p - 2) else 0) = 0 := by
        split_ifs with h
        · exact h1z (p - 2) (by omega)
        · rfl
      have e : (if 3 ≤ p then (pathEssPolyRec (3 * r + 1)).coeff (p - 3) else 0) = 0 := by
        split_ifs with h
        · exact h1z (p - 3) (by omega)
        · rfl
      omega
    have h1'c : (pathEssPolyRec (3 * (r + 1) + 1)).coeff (2 * (r + 1) + 1) = 1 := by
      rw [show 3 * (r + 1) + 1 = 3 * r + 4 by omega, coeff_pathEssPolyRec_step]
      have h2le : 2 ≤ 2 * (r + 1) + 1 := by omega
      have h3le : 3 ≤ 2 * (r + 1) + 1 := by omega
      simp only [h2le, h3le, ite_true, show 2 * (r + 1) + 1 - 2 = 2 * r + 1 by omega,
        show 2 * (r + 1) + 1 - 3 = 2 * r by omega]
      rw [h3z (2 * r + 1) (by omega), h2z (2 * r + 1) (by omega),
        h2z (2 * r) (by omega), h1c, h1z (2 * r) (by omega)]
    have h2'z : ∀ p < 2 * (r + 1) + 2, (pathEssPolyRec (3 * (r + 1) + 2)).coeff p = 0 := by
      intro p hp
      rw [show 3 * (r + 1) + 2 = (3 * r + 1) + 4 by omega, coeff_pathEssPolyRec_step]
      simp only [show 3 * r + 1 + 3 = 3 * (r + 1) + 1 by omega,
        show 3 * r + 1 + 2 = 3 * r + 3 by omega,
        show 3 * r + 1 + 1 = 3 * r + 2 by omega]
      have a : (if 2 ≤ p then (pathEssPolyRec (3 * (r + 1) + 1)).coeff (p - 2) else 0) = 0 := by
        split_ifs with h
        · exact h1'z (p - 2) (by omega)
        · rfl
      have b : (if 2 ≤ p then (pathEssPolyRec (3 * r + 3)).coeff (p - 2) else 0) = 0 := by
        split_ifs with h
        · exact h3z (p - 2) (by omega)
        · rfl
      have c : (if 3 ≤ p then (pathEssPolyRec (3 * r + 3)).coeff (p - 3) else 0) = 0 := by
        split_ifs with h
        · exact h3z (p - 3) (by omega)
        · rfl
      have d : (if 2 ≤ p then (pathEssPolyRec (3 * r + 2)).coeff (p - 2) else 0) = 0 := by
        split_ifs with h
        · exact h2z (p - 2) (by omega)
        · rfl
      have e : (if 3 ≤ p then (pathEssPolyRec (3 * r + 2)).coeff (p - 3) else 0) = 0 := by
        split_ifs with h
        · exact h2z (p - 3) (by omega)
        · rfl
      rw [a, b, c, d, e]
    have h2'c : (pathEssPolyRec (3 * (r + 1) + 2)).coeff (2 * (r + 1) + 2) = 3 * (r + 1) + 2 := by
      rw [show 3 * (r + 1) + 2 = (3 * r + 1) + 4 by omega, coeff_pathEssPolyRec_step]
      have h2le : 2 ≤ 2 * (r + 1) + 2 := by omega
      have h3le : 3 ≤ 2 * (r + 1) + 2 := by omega
      simp only [h2le, h3le, ite_true, show 2 * (r + 1) + 2 - 2 = 2 * r + 2 by omega,
        show 2 * (r + 1) + 2 - 3 = 2 * r + 1 by omega,
        show 3 * r + 1 + 3 = 3 * (r + 1) + 1 by omega,
        show 3 * r + 1 + 2 = 3 * r + 3 by omega,
        show 3 * r + 1 + 1 = 3 * r + 2 by omega]
      rw [h1'z (2 * r + 2) (by omega), h3c, h3z (2 * r + 1) (by omega),
        h2c, h2z (2 * r + 1) (by omega)]
      ring
    have h3'z : ∀ p < 2 * (r + 1) + 2, (pathEssPolyRec (3 * (r + 1) + 3)).coeff p = 0 := by
      intro p hp
      rw [show 3 * (r + 1) + 3 = (3 * r + 2) + 4 by omega, coeff_pathEssPolyRec_step]
      simp only [show 3 * r + 2 + 3 = 3 * (r + 1) + 2 by omega,
        show 3 * r + 2 + 2 = 3 * (r + 1) + 1 by omega,
        show 3 * r + 2 + 1 = 3 * r + 3 by omega]
      have a : (if 2 ≤ p then (pathEssPolyRec (3 * (r + 1) + 2)).coeff (p - 2) else 0) = 0 := by
        split_ifs with h
        · exact h2'z (p - 2) (by omega)
        · rfl
      have b : (if 2 ≤ p then (pathEssPolyRec (3 * (r + 1) + 1)).coeff (p - 2) else 0) = 0 := by
        split_ifs with h
        · exact h1'z (p - 2) (by omega)
        · rfl
      have c : (if 3 ≤ p then (pathEssPolyRec (3 * (r + 1) + 1)).coeff (p - 3) else 0) = 0 := by
        split_ifs with h
        · exact h1'z (p - 3) (by omega)
        · rfl
      have d : (if 2 ≤ p then (pathEssPolyRec (3 * r + 3)).coeff (p - 2) else 0) = 0 := by
        split_ifs with h
        · exact h3z (p - 2) (by omega)
        · rfl
      have e : (if 3 ≤ p then (pathEssPolyRec (3 * r + 3)).coeff (p - 3) else 0) = 0 := by
        split_ifs with h
        · exact h3z (p - 3) (by omega)
        · rfl
      omega
    have h3'c : (pathEssPolyRec (3 * (r + 1) + 3)).coeff (2 * (r + 1) + 2) = 1 := by
      rw [show 3 * (r + 1) + 3 = (3 * r + 2) + 4 by omega, coeff_pathEssPolyRec_step]
      have h2le : 2 ≤ 2 * (r + 1) + 2 := by omega
      have h3le : 3 ≤ 2 * (r + 1) + 2 := by omega
      simp only [h2le, h3le, ite_true, show 2 * (r + 1) + 2 - 2 = 2 * r + 2 by omega,
        show 2 * (r + 1) + 2 - 3 = 2 * r + 1 by omega,
        show 3 * r + 2 + 3 = 3 * (r + 1) + 2 by omega,
        show 3 * r + 2 + 2 = 3 * (r + 1) + 1 by omega,
        show 3 * r + 2 + 1 = 3 * r + 3 by omega]
      rw [h2'z (2 * r + 2) (by omega), h1'z (2 * r + 2) (by omega),
        h1'z (2 * r + 1) (by omega), h3c, h3z (2 * r + 1) (by omega)]
    exact ⟨⟨h1'z, h1'c⟩, ⟨h2'z, h2'c⟩, ⟨h3'z, h3'c⟩⟩

/-- Order of vanishing and leading nonzero essential Betti number of path graphs
(`arXiv:2611.17014v2`, Corollary 4.4), over any field `k`. -/
theorem pathEssPoincarePoly_vanishing_order (k : Type) [Field k] (r : ℕ) :
    ((∀ p < 2 * r + 1, essentialBetti k (SimpleGraph.pathGraph (3 * r + 1)) p = 0) ∧
      essentialBetti k (SimpleGraph.pathGraph (3 * r + 1)) (2 * r + 1) = 1) ∧
    ((∀ p < 2 * r + 2, essentialBetti k (SimpleGraph.pathGraph (3 * r + 2)) p = 0) ∧
      essentialBetti k (SimpleGraph.pathGraph (3 * r + 2)) (2 * r + 2) = 3 * r + 2) ∧
    ((∀ p < 2 * r + 2, essentialBetti k (SimpleGraph.pathGraph (3 * r + 3)) p = 0) ∧
      essentialBetti k (SimpleGraph.pathGraph (3 * r + 3)) (2 * r + 2) = 1) := by
  have h := pathEssPolyRec_vanishing_aux r
  have heq : ∀ n p, essentialBetti k (SimpleGraph.pathGraph n) p =
      (pathEssPolyRec n).coeff p := fun n p ↦ by
    rw [← coeff_essentialPoincarePoly k _ p, essentialPoincarePoly_pathGraph_eq_rec k n]
  simpa only [heq] using h


/-! ### Formal power series generating functions (Theorems 4.3 & 5.4) -/

/-- Formal power series generating function for essential Poincaré polynomials of path graphs
(`arXiv:2611.17014v2`, Theorem 4.3), in `PowerSeries (Polynomial ℤ)`. -/
theorem pathEssPoincarePoly_gf (k : Type) [Field k] :
    (1 - PowerSeries.C (Polynomial.X ^ 2 : Polynomial ℤ) * PowerSeries.X -
      PowerSeries.C (Polynomial.X ^ 2 * (3 + Polynomial.X) : Polynomial ℤ) * PowerSeries.X ^ 2 -
      PowerSeries.C (Polynomial.X ^ 2 * (1 + Polynomial.X) : Polynomial ℤ) * PowerSeries.X ^ 3) *
      PowerSeries.mk (fun n ↦
        (essentialPoincarePoly k (SimpleGraph.pathGraph (n + 1))).map (Nat.castRingHom ℤ)) =
      PowerSeries.C (Polynomial.X : Polynomial ℤ) +
      PowerSeries.C (2 * Polynomial.X ^ 2 : Polynomial ℤ) * PowerSeries.X +
      PowerSeries.C (Polynomial.X ^ 2 * (1 + Polynomial.X) : Polynomial ℤ) * PowerSeries.X ^ 2 := by
  let β (n : ℕ) : Polynomial ℤ :=
    (essentialPoincarePoly k (SimpleGraph.pathGraph n)).map (Nat.castRingHom ℤ)
  let h : PowerSeries (Polynomial ℤ) := PowerSeries.mk (fun n ↦ β (n + 1))
  have hrec : ∀ n, β (n + 4) =
      Polynomial.X ^ 2 * β (n + 3) +
      Polynomial.X ^ 2 * (3 + Polynomial.X) * β (n + 2) +
      Polynomial.X ^ 2 * (1 + Polynomial.X) * β (n + 1) := fun n ↦ by
    dsimp only [β]
    have hp := pathEssPoincarePoly_rec k (n + 4) (by omega)
    rw [show n + 4 - 1 = n + 3 by omega, show n + 4 - 2 = n + 2 by omega,
      show n + 4 - 3 = n + 1 by omega] at hp
    rw [hp]
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat]
  have hβ1 : β 1 = Polynomial.X := by
    dsimp only [β]
    rw [essentialPoincarePoly_pathGraph_eq_rec k 1, pathEssPolyRec]
    exact Polynomial.map_X _
  have hβ2 : β 2 = 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
    dsimp only [β]
    rw [essentialPoincarePoly_pathGraph_eq_rec k 2, pathEssPolyRec]
    simp [← Polynomial.C_mul_X_pow_eq_monomial]
  have hβ3 : β 3 = Polynomial.X ^ 2 + 4 * Polynomial.X ^ 3 +
      3 * Polynomial.X ^ 4 + Polynomial.X ^ 5 := by
    dsimp only [β]
    rw [essentialPoincarePoly_pathGraph_eq_rec k 3, pathEssPolyRec]
    simp [← Polynomial.C_mul_X_pow_eq_monomial]
  refine PowerSeries.ext fun n ↦ ?_
  have hlhs :
      (PowerSeries.coeff n)
        ((1 - PowerSeries.C (Polynomial.X ^ 2 : Polynomial ℤ) * PowerSeries.X -
          PowerSeries.C (Polynomial.X ^ 2 * (3 + Polynomial.X) : Polynomial ℤ) *
            PowerSeries.X ^ 2 -
          PowerSeries.C (Polynomial.X ^ 2 * (1 + Polynomial.X) : Polynomial ℤ) *
            PowerSeries.X ^ 3) * h) =
      (PowerSeries.coeff n) h -
      (Polynomial.X ^ 2 : Polynomial ℤ) * (if 1 ≤ n then (PowerSeries.coeff (n - 1)) h else 0) -
      (Polynomial.X ^ 2 * (3 + Polynomial.X) : Polynomial ℤ) *
        (if 2 ≤ n then (PowerSeries.coeff (n - 2)) h else 0) -
      (Polynomial.X ^ 2 * (1 + Polynomial.X) : Polynomial ℤ) *
        (if 3 ≤ n then (PowerSeries.coeff (n - 3)) h else 0) := by
    simp only [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
    rw [show PowerSeries.X * h = PowerSeries.X ^ 1 * h by rw [pow_one],
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  change (PowerSeries.coeff n) ((1 - _ - _ - _) * h) = _
  rw [hlhs]
  have hCX : ∀ (p : Polynomial ℤ) (j : ℕ),
      (PowerSeries.coeff n) (PowerSeries.C p * PowerSeries.X ^ j) = if n = j then p else 0 :=
    fun p j ↦ by rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; split_ifs <;> simp
  have hC1 : ∀ (p : Polynomial ℤ),
      (PowerSeries.coeff n) (PowerSeries.C p * PowerSeries.X) = if n = 1 then p else 0 :=
    fun p ↦ by rw [show PowerSeries.X = (PowerSeries.X : PowerSeries (Polynomial ℤ)) ^ 1 by
      rw [pow_one], hCX]
  match n with
  | 0 => rw [map_add, map_add, PowerSeries.coeff_C, hC1, hCX]; simp [h, hβ1]
  | 1 => rw [map_add, map_add, PowerSeries.coeff_C, hC1, hCX]; simp [h, hβ1, hβ2]; ring
  | 2 => rw [map_add, map_add, PowerSeries.coeff_C, hC1, hCX]; simp [h, hβ1, hβ2, hβ3]; ring
  | m + 3 =>
    rw [map_add, map_add, PowerSeries.coeff_C, hC1, hCX,
      ite_eq_right (show m + 3 ≠ 0 by omega), ite_eq_right (show m + 3 ≠ 1 by omega),
      ite_eq_right (show m + 3 ≠ 2 by omega), add_zero, add_zero]
    simp only [show 1 ≤ m + 3 by omega, show 2 ≤ m + 3 by omega, show 3 ≤ m + 3 by omega,
      ite_true, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
      show m + 3 - 3 = m by omega, h, PowerSeries.coeff_mk,
      show m + 3 + 1 = m + 4 by omega, show m + 2 + 1 = m + 3 by omega,
      show m + 1 + 1 = m + 2 by omega]
    rw [hrec m]; ring

/-- Formal power series generating function for total Poincaré polynomials of path graphs
(`arXiv:2611.17014v2`, Theorem 5.4), in `PowerSeries (Polynomial ℤ)`. -/
theorem pathPoincarePoly_gf (k : Type) [Field k] :
    (1 - PowerSeries.C (1 + Polynomial.X ^ 2 : Polynomial ℤ) * PowerSeries.X -
      PowerSeries.C (Polynomial.X * (1 + Polynomial.X) ^ 2 : Polynomial ℤ) * PowerSeries.X ^ 2) *
      PowerSeries.mk (fun n ↦
        (poincarePoly k (SimpleGraph.pathGraph (n + 1))).map (Nat.castRingHom ℤ)) =
      PowerSeries.C (1 + Polynomial.X : Polynomial ℤ) *
        (1 + PowerSeries.C (Polynomial.X : Polynomial ℤ) * PowerSeries.X) := by
  let b (n : ℕ) : Polynomial ℤ :=
    (poincarePoly k (SimpleGraph.pathGraph n)).map (Nat.castRingHom ℤ)
  let h : PowerSeries (Polynomial ℤ) := PowerSeries.mk (fun n ↦ b (n + 1))
  have hrec : ∀ n, b (n + 3) =
      (1 + Polynomial.X ^ 2) * b (n + 2) + Polynomial.X * (1 + Polynomial.X) ^ 2 * b (n + 1) :=
    fun n ↦ by
      dsimp only [b]
      rw [pathPoincarePoly_rec k (n + 1) (by omega)]
      simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
  have hb1 : b 1 = 1 + Polynomial.X := by
    dsimp only [b]; rw [poincarePoly_pathGraph_eq_rec k 1, pathPolyRec]; simp
  have hb2 : b 2 = 1 + 2 * Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
    dsimp only [b]; rw [poincarePoly_pathGraph_eq_rec k 2, pathPolyRec]
    simp [← Polynomial.C_mul_X_pow_eq_monomial]
  refine PowerSeries.ext fun n ↦ ?_
  have hlhs :
      (PowerSeries.coeff n)
        ((1 - PowerSeries.C (1 + Polynomial.X ^ 2 : Polynomial ℤ) * PowerSeries.X -
          PowerSeries.C (Polynomial.X * (1 + Polynomial.X) ^ 2 : Polynomial ℤ) *
            PowerSeries.X ^ 2) * h) =
      (PowerSeries.coeff n) h -
      (1 + Polynomial.X ^ 2 : Polynomial ℤ) *
        (if 1 ≤ n then (PowerSeries.coeff (n - 1)) h else 0) -
      (Polynomial.X * (1 + Polynomial.X) ^ 2 : Polynomial ℤ) *
        (if 2 ≤ n then (PowerSeries.coeff (n - 2)) h else 0) := by
    simp only [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
    rw [show PowerSeries.X * h = PowerSeries.X ^ 1 * h by rw [pow_one],
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  change (PowerSeries.coeff n) ((1 - _ - _) * h) = _
  rw [hlhs]
  have hCX : ∀ (p : Polynomial ℤ) (j : ℕ),
      (PowerSeries.coeff n) (PowerSeries.C p * PowerSeries.X ^ j) = if n = j then p else 0 :=
    fun p j ↦ by rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; split_ifs <;> simp
  have hC1 : ∀ (p : Polynomial ℤ),
      (PowerSeries.coeff n) (PowerSeries.C p * PowerSeries.X) = if n = 1 then p else 0 :=
    fun p ↦ by rw [show PowerSeries.X = (PowerSeries.X : PowerSeries (Polynomial ℤ)) ^ 1 by
      rw [pow_one], hCX]
  have hrhs_eq :
      PowerSeries.C (1 + Polynomial.X : Polynomial ℤ) *
        (1 + PowerSeries.C (Polynomial.X : Polynomial ℤ) * PowerSeries.X) =
      PowerSeries.C (1 + Polynomial.X : Polynomial ℤ) +
        PowerSeries.C ((1 + Polynomial.X) * Polynomial.X : Polynomial ℤ) * PowerSeries.X := by
    rw [mul_add, mul_one, ← mul_assoc, ← map_mul]
  rw [hrhs_eq]
  match n with
  | 0 => rw [map_add, PowerSeries.coeff_C, hC1]; simp [h, hb1]
  | 1 => rw [map_add, PowerSeries.coeff_C, hC1]; simp [h, hb1, hb2]; ring
  | m + 2 =>
    rw [map_add, PowerSeries.coeff_C, hC1,
      ite_eq_right (show m + 2 ≠ 0 by omega), ite_eq_right (show m + 2 ≠ 1 by omega), add_zero]
    simp only [show 1 ≤ m + 2 by omega, show 2 ≤ m + 2 by omega, ite_true,
      show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, h, PowerSeries.coeff_mk,
      show m + 2 + 1 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega]
    rw [hrec m]; ring

/-! ### Theorem 5.5 — Binet-style algebraic formula -/

/-- Discriminant factor `δ(x) = √((1 + x)^4 + 4x^2)` from `arXiv:2611.17014v2`, Theorem 5.5. -/
noncomputable def pathDelta (x : ℝ) : ℝ :=
  Real.sqrt ((1 + x) ^ 4 + 4 * x ^ 2)

/-- Larger characteristic root `ψ_+(x) = (1 + x^2 + δ(x)) / 2`. -/
noncomputable def pathPsiPlus (x : ℝ) : ℝ :=
  (1 + x ^ 2 + pathDelta x) / 2

/-- Smaller characteristic root `ψ_-(x) = (1 + x^2 - δ(x)) / 2`. -/
noncomputable def pathPsiMinus (x : ℝ) : ℝ :=
  (1 + x ^ 2 - pathDelta x) / 2

/-- Strict positivity of `pathDelta x` for all real `x`. -/
lemma pathDelta_pos (x : ℝ) : 0 < pathDelta x := by
  refine Real.sqrt_pos.mpr ?_
  by_cases h : x = 0
  · subst h; norm_num
  · have : 0 < x ^ 2 := sq_pos_of_ne_zero h
    have : 0 ≤ (1 + x) ^ 4 := by positivity
    linarith

private lemma pathDelta_sq (x : ℝ) : pathDelta x ^ 2 = (1 + x ^ 2) ^ 2 + 4 * x * (1 + x) ^ 2 := by
  rw [pathDelta, Real.sq_sqrt (by positivity)]
  ring

private lemma pathPsiPlus_sq (x : ℝ) :
    pathPsiPlus x ^ 2 = (1 + x ^ 2) * pathPsiPlus x + x * (1 + x) ^ 2 := by
  dsimp only [pathPsiPlus]
  have hd := pathDelta_sq x
  nlinarith

private lemma pathPsiMinus_sq (x : ℝ) :
    pathPsiMinus x ^ 2 = (1 + x ^ 2) * pathPsiMinus x + x * (1 + x) ^ 2 := by
  dsimp only [pathPsiMinus]
  have hd := pathDelta_sq x
  nlinarith

/-- Binet-style algebraic formula for `b_n(x)` (`arXiv:2611.17014v2`, Theorem 5.5). -/
theorem pathPoincarePoly_binet (k : Type) [Field k] (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    ((poincarePoly k (SimpleGraph.pathGraph n)).map (Nat.castRingHom ℝ)).eval x =
      (1 + x) / pathDelta x *
        ((pathPsiPlus x ^ n - pathPsiMinus x ^ n) +
          x * (pathPsiPlus x ^ (n - 1) - pathPsiMinus x ^ (n - 1))) := by
  have hdne : pathDelta x ≠ 0 := (pathDelta_pos x).ne'
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      rw [poincarePoly_pathGraph_eq_rec k 1, pathPolyRec]
      simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_X,
        Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
        pow_one, Nat.sub_self, pow_zero, sub_self, mul_zero, add_zero]
      have hdiff : pathPsiPlus x - pathPsiMinus x = pathDelta x := by
        dsimp only [pathPsiPlus, pathPsiMinus]; ring
      rw [hdiff]; field_simp [hdne]
    | 2 =>
      rw [poincarePoly_pathGraph_eq_rec k 2, pathPolyRec]
      simp only [Polynomial.map_add, Polynomial.map_one, ← Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, show (2 : ℕ) - 1 = 1 by rfl, pow_one]
      have hdiff : pathPsiPlus x - pathPsiMinus x = pathDelta x := by
        dsimp only [pathPsiPlus, pathPsiMinus]; ring
      have hsum : pathPsiPlus x + pathPsiMinus x = 1 + x ^ 2 := by
        dsimp only [pathPsiPlus, pathPsiMinus]; ring
      have hfac : (pathPsiPlus x ^ 2 - pathPsiMinus x ^ 2) +
            x * (pathPsiPlus x - pathPsiMinus x) =
          (pathPsiPlus x - pathPsiMinus x) * (pathPsiPlus x + pathPsiMinus x + x) := by ring
      rw [hfac, hdiff, hsum]
      field_simp [hdne]
      push_cast; ring
    | m + 3 =>
      rw [pathPoincarePoly_rec k (m + 1) (by omega)]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
        Polynomial.eval_pow, Polynomial.eval_X,
        ih (m + 2) (by omega) (by omega), ih (m + 1) (by omega) (by omega)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 - 1 = m + 1 by omega,
        show m + 1 - 1 = m by omega]
      have hp := pathPsiPlus_sq x
      have hm := pathPsiMinus_sq x
      have hpp1 : pathPsiPlus x ^ (m + 3) =
          (1 + x ^ 2) * pathPsiPlus x ^ (m + 2) + x * (1 + x) ^ 2 * pathPsiPlus x ^ (m + 1) := by
        calc pathPsiPlus x ^ (m + 3) = pathPsiPlus x ^ 2 * pathPsiPlus x ^ (m + 1) := by ring
          _ = _ := by rw [hp]; ring
      have hpm1 : pathPsiMinus x ^ (m + 3) =
          (1 + x ^ 2) * pathPsiMinus x ^ (m + 2) + x * (1 + x) ^ 2 * pathPsiMinus x ^ (m + 1) := by
        calc pathPsiMinus x ^ (m + 3) = pathPsiMinus x ^ 2 * pathPsiMinus x ^ (m + 1) := by ring
          _ = _ := by rw [hm]; ring
      have hpp0 : pathPsiPlus x ^ (m + 2) =
          (1 + x ^ 2) * pathPsiPlus x ^ (m + 1) + x * (1 + x) ^ 2 * pathPsiPlus x ^ m := by
        calc pathPsiPlus x ^ (m + 2) = pathPsiPlus x ^ 2 * pathPsiPlus x ^ m := by ring
          _ = _ := by rw [hp]; ring
      have hpm0 : pathPsiMinus x ^ (m + 2) =
          (1 + x ^ 2) * pathPsiMinus x ^ (m + 1) + x * (1 + x) ^ 2 * pathPsiMinus x ^ m := by
        calc pathPsiMinus x ^ (m + 2) = pathPsiMinus x ^ 2 * pathPsiMinus x ^ m := by ring
          _ = _ := by rw [hm]; ring
      rw [hpp1, hpm1, hpp0, hpm0]
      ring

/-! ### Theorem 6.1 asymptotic & Remark 6.2 gap over Tirao's bound -/

private lemma pathTotalBetti_binet_one (k : Type) [Field k] (n : ℕ) (hn : 1 ≤ n) :
    (((poincarePoly k (SimpleGraph.pathGraph n)).eval 1 : ℕ) : ℝ) =
      (5 + 3 * Real.sqrt 5) / 20 * (1 + Real.sqrt 5) ^ n +
      (5 - 3 * Real.sqrt 5) / 20 * (1 - Real.sqrt 5) ^ n := by
  have heval : (((poincarePoly k (SimpleGraph.pathGraph n)).eval 1 : ℕ) : ℝ) =
      ((poincarePoly k (SimpleGraph.pathGraph n)).map (Nat.castRingHom ℝ)).eval 1 := by
    rw [Polynomial.eval_map]; simp [Polynomial.eval₂_at_one]
  rw [heval, pathPoincarePoly_binet k n hn 1]
  have hd1 : pathDelta 1 = 2 * Real.sqrt 5 := by
    rw [pathDelta, show (1 + (1 : ℝ)) ^ 4 + 4 * 1 ^ 2 = 2 ^ 2 * 5 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hp1 : pathPsiPlus 1 = 1 + Real.sqrt 5 := by
    rw [pathPsiPlus, hd1]; ring
  have hm1 : pathPsiMinus 1 = 1 - Real.sqrt 5 := by
    rw [pathPsiMinus, hd1]; ring
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hpn : (1 + Real.sqrt 5) ^ n = (1 + Real.sqrt 5) * (1 + Real.sqrt 5) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hmn : (1 - Real.sqrt 5) ^ n = (1 - Real.sqrt 5) * (1 - Real.sqrt 5) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  rw [hd1, hp1, hm1, hpn, hmn]
  field_simp [hne5]
  have hA : (1 + 1) * (1 + Real.sqrt 5 + 1) * 20 =
      2 * Real.sqrt 5 * ((1 + Real.sqrt 5) * (5 + 3 * Real.sqrt 5)) := by
    calc (1 + 1) * (1 + Real.sqrt 5 + 1) * 20 = 80 + 40 * Real.sqrt 5 := by ring
      _ = 16 * Real.sqrt 5 ^ 2 + 40 * Real.sqrt 5 := by rw [hsq5]; norm_num
      _ = 2 * Real.sqrt 5 * ((1 + Real.sqrt 5) * (5 + 3 * Real.sqrt 5)) := by
        ring_nf; rw [show Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5 by ring, hsq5]; ring
  have hB : -((1 + 1) * (1 - Real.sqrt 5 + 1) * 20) =
      2 * Real.sqrt 5 * ((1 - Real.sqrt 5) * (5 - 3 * Real.sqrt 5)) := by
    calc -((1 + 1) * (1 - Real.sqrt 5 + 1) * 20) = -80 + 40 * Real.sqrt 5 := by ring
      _ = -16 * Real.sqrt 5 ^ 2 + 40 * Real.sqrt 5 := by rw [hsq5]; norm_num
      _ = 2 * Real.sqrt 5 * ((1 - Real.sqrt 5) * (5 - 3 * Real.sqrt 5)) := by
        ring_nf; rw [show Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5 by ring, hsq5]; ring
  linear_combination (1 + Real.sqrt 5) ^ (n - 1) * hA + (1 - Real.sqrt 5) ^ (n - 1) * hB

/-- Asymptotic growth of total Betti numbers of path graphs (`arXiv:2611.17014v2`, Thm. 6.1):
`b(P_n, 1) ~ ((5 + 3 √5) / 20) * (1 + √5)^n`. -/
theorem pathTotalBetti_asymptotic (k : Type) [Field k] :
    Tendsto (fun n : ℕ ↦
      (((poincarePoly k (SimpleGraph.pathGraph n)).eval 1 : ℕ) : ℝ) /
        ((5 + 3 * Real.sqrt 5) / 20 * (1 + Real.sqrt 5) ^ n)) atTop (nhds 1) := by
  have hpos5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hc_pos : 0 < (5 + 3 * Real.sqrt 5) / 20 := by linarith
  have hbase_pos : 0 < 1 + Real.sqrt 5 := by linarith
  have habs : |(1 - Real.sqrt 5) / (1 + Real.sqrt 5)| < 1 := by
    rw [abs_div, abs_of_pos hbase_pos, div_lt_one hbase_pos, abs_lt]
    constructor <;> linarith
  have htend : Tendsto (fun n : ℕ ↦
      1 + ((5 - 3 * Real.sqrt 5) / (5 + 3 * Real.sqrt 5)) *
        ((1 - Real.sqrt 5) / (1 + Real.sqrt 5)) ^ n) atTop (nhds 1) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (h0.const_mul ((5 - 3 * Real.sqrt 5) / (5 + 3 * Real.sqrt 5)))
  refine htend.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [pathTotalBetti_binet_one k n hn]
  have hpow_ne : (1 + Real.sqrt 5) ^ n ≠ 0 := pow_ne_zero n hbase_pos.ne'
  rw [div_pow]
  field_simp [hc_pos.ne', hpow_ne]

/-- The exponential gap constant `(1 + √5) / 2^{3/2}` exceeds `1` (`arXiv:2611.17014v2`,
Remark 6.2). -/
lemma one_lt_path_tirao_gap :
    (1 : ℝ) < (1 + Real.sqrt 5) / (2 : ℝ) ^ ((3 : ℝ) / 2) := by
  have hden_pos : 0 < (2 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  rw [one_lt_div hden_pos]
  have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h5gt2 : (2 : ℝ) < Real.sqrt 5 := by
    have h : (2 : ℝ) ^ 2 < 5 := by norm_num
    exact (Real.lt_sqrt (by norm_num)).mpr h
  have hl : (9 : ℝ) < (1 + Real.sqrt 5) ^ 2 := by nlinarith
  nlinarith

/-- Exponential gap between `b(P_n, 1)` and Tirao's lower bound (`arXiv:2611.17014v2`,
Remark 6.2). -/
theorem pathTotalBetti_tirao_ratio_tendsto (k : Type) [Field k] :
    Tendsto (fun n : ℕ ↦
      ((((poincarePoly k (SimpleGraph.pathGraph n)).eval 1 : ℕ) : ℝ) /
        (2 : ℝ) ^ (n - 1 + (n + 1) / 2)) ^ ((1 : ℝ) / (n : ℝ)))
      atTop (nhds ((1 + Real.sqrt 5) / (2 : ℝ) ^ ((3 : ℝ) / 2))) := by
  have h5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hbase_pos : 0 < 1 + Real.sqrt 5 := by linarith
  have h2_pos : 0 < (2 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hr_pos : 0 < (1 + Real.sqrt 5) / (2 : ℝ) ^ ((3 : ℝ) / 2) := div_pos hbase_pos h2_pos
  have hc_pos : 0 < (5 + 3 * Real.sqrt 5) / 20 := by linarith
  let r : ℝ := (1 + Real.sqrt 5) / (2 : ℝ) ^ ((3 : ℝ) / 2)
  have hconst_rpow : ∀ c : ℝ, 0 < c →
      Tendsto (fun n : ℕ ↦ c ^ ((1 : ℝ) / (n : ℝ))) atTop (nhds 1) := fun c hc ↦ by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) * Real.log c) atTop (nhds 0) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using hdiv.mul_const (Real.log c)
    have hexp : Tendsto (fun n : ℕ ↦ Real.exp ((1 : ℝ) / (n : ℝ) * Real.log c)) atTop (nhds 1) :=
      by simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0
    refine hexp.congr fun n ↦ ?_
    rw [Real.rpow_def_of_pos hc, mul_comm]
  have hlow : Tendsto (fun n : ℕ ↦ ((5 + 3 * Real.sqrt 5) / 40) ^ ((1 : ℝ) / (n : ℝ)) * r)
      atTop (nhds r) := by
    simpa using (hconst_rpow _ (by positivity)).mul_const r
  have hhigh : Tendsto (fun n : ℕ ↦ (3 * ((5 + 3 * Real.sqrt 5) / 20)) ^ ((1 : ℝ) / (n : ℝ)) * r)
      atTop (nhds r) := by
    simpa using (hconst_rpow _ (by positivity)).mul_const r
  have hlow_ev : ∀ᶠ n : ℕ in atTop,
      ((5 + 3 * Real.sqrt 5) / 40) ^ ((1 : ℝ) / (n : ℝ)) * r ≤
        ((((poincarePoly k (SimpleGraph.pathGraph n)).eval 1 : ℕ) : ℝ) /
          (2 : ℝ) ^ (n - 1 + (n + 1) / 2)) ^ ((1 : ℝ) / (n : ℝ)) := by
    filter_upwards [(pathTotalBetti_asymptotic k).eventually
      (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      Filter.eventually_ge_atTop 1] with n hn hge
    have hb_ge : (5 + 3 * Real.sqrt 5) / 40 * (1 + Real.sqrt 5) ^ n ≤
        (((poincarePoly k (SimpleGraph.pathGraph n)).eval 1 : ℕ) : ℝ) := by
      have hden : 0 < (5 + 3 * Real.sqrt 5) / 20 * (1 + Real.sqrt 5) ^ n := by positivity
      have := (le_div_iff₀ hden).mp hn
      linarith
    have hpow_le : (2 : ℝ) ^ (n - 1 + (n + 1) / 2) ≤ ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ n := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((3 : ℝ) / 2)) n,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast (2 : ℝ)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : (2 : ℕ) * (n - 1 + (n + 1) / 2) ≤ 3 * n := by omega
      have hcast : (2 : ℝ) * ((n - 1 + (n + 1) / 2 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast this
      linarith
    have hfrac : (5 + 3 * Real.sqrt 5) / 40 * r ^ n ≤
        (((poincarePoly k (SimpleGraph.pathGraph n)).eval 1 : ℕ) : ℝ) /
          (2 : ℝ) ^ (n - 1 + (n + 1) / 2) := by
      rw [show r ^ n = (1 + Real.sqrt 5) ^ n / ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ n from div_pow _ _ _]
      calc (5 + 3 * Real.sqrt 5) / 40 *
              ((1 + Real.sqrt 5) ^ n / ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ n)
          = (5 + 3 * Real.sqrt 5) / 40 * (1 + Real.sqrt 5) ^ n /
              ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ n := by ring
        _ ≤ (((poincarePoly k (SimpleGraph.pathGraph n)).eval 1 : ℕ) : ℝ) /
              ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ n := by gcongr
        _ ≤ _ := by gcongr
    have hlhs : ((5 + 3 * Real.sqrt 5) / 40) ^ ((1 : ℝ) / (n : ℝ)) * r =
        ((5 + 3 * Real.sqrt 5) / 40 * r ^ n) ^ ((1 : ℝ) / (n : ℝ)) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast r n, ← Real.rpow_mul hr_pos.le,
        mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    rw [hlhs]
    exact Real.rpow_le_rpow (by positivity) hfrac (by positivity)
  have hhigh_ev : ∀ᶠ n : ℕ in atTop,
      ((((poincarePoly k (SimpleGraph.pathGraph n)).eval 1 : ℕ) : ℝ) /
          (2 : ℝ) ^ (n - 1 + (n + 1) / 2)) ^ ((1 : ℝ) / (n : ℝ)) ≤
        (3 * ((5 + 3 * Real.sqrt 5) / 20)) ^ ((1 : ℝ) / (n : ℝ)) * r := by
    filter_upwards [(pathTotalBetti_asymptotic k).eventually
      (Iic_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2)),
      Filter.eventually_ge_atTop 1] with n hn hge
    have hb_le : (((poincarePoly k (SimpleGraph.pathGraph n)).eval 1 : ℕ) : ℝ) ≤
        3 / 2 * ((5 + 3 * Real.sqrt 5) / 20) * (1 + Real.sqrt 5) ^ n := by
      have hden : 0 < (5 + 3 * Real.sqrt 5) / 20 * (1 + Real.sqrt 5) ^ n := by positivity
      have := (div_le_iff₀ hden).mp hn
      linarith
    have hpow_ge : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ n / 2 ≤ (2 : ℝ) ^ (n - 1 + (n + 1) / 2) := by
      have h1 : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ n = (2 : ℝ) ^ ((3 : ℝ) / 2 * n) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [h1, show (2 : ℝ) ^ ((3 : ℝ) / 2 * n) / 2 = (2 : ℝ) ^ ((3 : ℝ) / 2 * n - 1) by
          rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one],
        ← Real.rpow_natCast (2 : ℝ)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : 3 * n ≤ 2 * (n - 1 + (n + 1) / 2) + 2 := by omega
      have hcast : 3 * (n : ℝ) ≤ 2 * ((n - 1 + (n + 1) / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast this
      linarith
    have hfrac : (((poincarePoly k (SimpleGraph.pathGraph n)).eval 1 : ℕ) : ℝ) /
          (2 : ℝ) ^ (n - 1 + (n + 1) / 2) ≤
        3 * ((5 + 3 * Real.sqrt 5) / 20) * r ^ n := by
      rw [show r ^ n = (1 + Real.sqrt 5) ^ n / ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ n from div_pow _ _ _]
      calc (((poincarePoly k (SimpleGraph.pathGraph n)).eval 1 : ℕ) : ℝ) /
              (2 : ℝ) ^ (n - 1 + (n + 1) / 2)
          ≤ (3 / 2 * ((5 + 3 * Real.sqrt 5) / 20) * (1 + Real.sqrt 5) ^ n) /
              (((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ n / 2) := by
            gcongr
        _ = 3 * ((5 + 3 * Real.sqrt 5) / 20) *
              ((1 + Real.sqrt 5) ^ n / ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ n) := by ring
    have hrhs : (3 * ((5 + 3 * Real.sqrt 5) / 20)) ^ ((1 : ℝ) / (n : ℝ)) * r =
        (3 * ((5 + 3 * Real.sqrt 5) / 20) * r ^ n) ^ ((1 : ℝ) / (n : ℝ)) := by
      rw [Real.mul_rpow (mul_nonneg (by norm_num) hc_pos.le) (pow_nonneg hr_pos.le n)]
      congr 1
      rw [← Real.rpow_natCast r n, ← Real.rpow_mul hr_pos.le,
        mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    rw [hrhs]
    exact Real.rpow_le_rpow (by positivity) hfrac (by positivity)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh hlow_ev hhigh_ev

end DaniMainkar
