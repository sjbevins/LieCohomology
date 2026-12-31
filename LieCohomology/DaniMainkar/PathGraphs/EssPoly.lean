/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.DaniMainkar.PathGraphs.EssRecursion

/-!
# Essential Poincaré polynomials for path graphs (Lemmas 4.1, 4.2, Theorem 4.3)

Proves the scalar recurrence, polynomial recurrence, and explicit `Θ_ℓ` formula for
the essential Poincaré polynomial `β(P_n, x)` of Dani–Mainkar nilmanifolds for path graphs
(`arXiv:2611.17014v2`, Section 4):
* `DaniMainkar.pathEssBetti_rec_scalar` (Lemma 4.1)
* `DaniMainkar.essentialPoincarePoly_pathGraph_eq_rec`
* `DaniMainkar.pathEssPoincarePoly_rec` (Lemma 4.2)
* `DaniMainkar.pathEssPoincarePoly_explicit` (Theorem 4.3, Eq. (22))
-/

@[expose] public section

namespace DaniMainkar

/-- Coefficient extraction for `essentialPoincarePoly`. -/
lemma coeff_essentialPoincarePoly (k : Type) [Field k] {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ) :
    (essentialPoincarePoly k G).coeff p = essentialBetti k G p := by
  rw [essentialPoincarePoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hp : p < Fintype.card V + Fintype.card (OrderedEdge G) + 1
  · rw [Finset.sum_eq_single p (fun q _ hq ↦ by simp [hq])
      (fun h ↦ absurd (Finset.mem_range.mpr hp) h)]
    simp
  · rw [essentialBetti_eq_zero_of_lt k G (by omega)]
    exact Finset.sum_eq_zero fun q hq ↦ by
      have hne : q ≠ p := ne_of_lt (by rw [Finset.mem_range] at hq; omega)
      simp [hne]

/-- Degree-0 essential Betti number of a path graph: `1` for `n = 0`, `0` for `n ≥ 1`. -/
lemma essentialBetti_pathGraph_zero_deg (k : Type) [Field k] (n : ℕ) :
    essentialBetti k (SimpleGraph.pathGraph n) 0 = if n = 0 then 1 else 0 := by
  rw [PathGraphs.essentialBetti_pathGraph_eq_finrank_HEss k n 0]
  cases n with
  | zero => simp [PathGraphs.finrank_HEss_zero_zero k]
  | succ m => simp [PathGraphs.finrank_HEss_pos_zero k (Nat.succ_pos m)]

/-- Essential Betti number of `P_n` in degree `p` for `n ≥ 0, p ≥ 1` (with `n = 0` vanishing). -/
lemma essentialBetti_pathGraph_eq_rec_all (k : Type) [Field k] (n p : ℕ) (hp : 1 ≤ p) :
    essentialBetti k (SimpleGraph.pathGraph n) p = pathEssBettiRec n p := by
  cases n with
  | zero =>
    rw [PathGraphs.essentialBetti_pathGraph_eq_finrank_HEss k 0 p]
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
    rw [PathGraphs.finrank_HEss_zero_succ k q]
    simp [pathEssBettiRec]
  | succ m =>
    exact pathEssBetti_eq_rec k (m + 1) p (Nat.succ_pos m) hp

private lemma pathEssBettiRec_ge_two_one (n : ℕ) (hn : 2 ≤ n) :
    pathEssBettiRec n 1 = 0 := by
  match n with
  | 0 | 1 => omega
  | 2 => simp [pathEssBettiRec]
  | _ + 3 => simp [pathEssBettiRec]

private lemma pathEssBettiRec_ge_four_two (n : ℕ) (hn : 4 ≤ n) :
    pathEssBettiRec n 2 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [pathEssBettiRec]

private lemma pathEssBettiRec_ge_five_three (m : ℕ) :
    pathEssBettiRec (m + 5) 3 = 0 := by
  cases m with
  | zero => simp [pathEssBettiRec, pathPQRT]
  | succ j =>
    rw [pathEssBettiRec, show j + 1 + 5 = (j + 3) + 3 by omega,
      show (3 : ℕ) = 0 + 3 by rfl, pathPQRT]
    simp

private lemma coeff_pathEssPolyRec_base (n p : ℕ) (hn : n ≤ 3) :
    (pathEssPolyRec n).coeff p =
      if p = 0 then (if n = 0 then 1 else 0) else pathEssBettiRec n p := by
  match n with
  | 0 =>
    cases p with
    | zero => simp [pathEssPolyRec]
    | succ r => simp [pathEssPolyRec, pathEssBettiRec, Polynomial.coeff_one]
  | 1 =>
    cases p with
    | zero => simp [pathEssPolyRec]
    | succ r =>
      cases r with
      | zero => simp [pathEssPolyRec, pathEssBettiRec]
      | succ r => simp [pathEssPolyRec, pathEssBettiRec, Polynomial.coeff_X]
  | 2 =>
    cases p with
    | zero => simp [pathEssPolyRec]
    | succ r =>
      cases r with
      | zero => simp [pathEssPolyRec, pathEssBettiRec]
      | succ r =>
        cases r with
        | zero => simp [pathEssPolyRec, pathEssBettiRec]
        | succ r =>
          cases r with
          | zero => simp [pathEssPolyRec, pathEssBettiRec]
          | succ r => simp [pathEssPolyRec, pathEssBettiRec]
  | 3 =>
    cases p with
    | zero => simp [pathEssPolyRec]
    | succ r =>
      match r with
      | 0 => simp [pathEssPolyRec, pathEssBettiRec]
      | 1 => simp [pathEssPolyRec, pathEssBettiRec]
      | 2 => simp [pathEssPolyRec, pathEssBettiRec, pathPQRT]
      | 3 => simp [pathEssPolyRec, pathEssBettiRec, pathPQRT]
      | 4 => simp [pathEssPolyRec, pathEssBettiRec, pathPQRT]
      | q + 5 =>
        have hrec : pathEssBettiRec 3 (q + 6) = 0 := by
          rw [pathEssBettiRec, show (3 : ℕ) = 0 + 3 by rfl,
            show q + 6 = (q + 3) + 3 by omega, pathPQRT]
          simp
        simp [pathEssPolyRec, hrec]

private lemma coeff_ess_rec_rhs (a b c : Polynomial ℕ) (p : ℕ) :
    (Polynomial.X ^ 2 * a + Polynomial.X ^ 2 * (3 + Polynomial.X) * b +
      Polynomial.X ^ 2 * (1 + Polynomial.X) * c).coeff p =
      (if 2 ≤ p then a.coeff (p - 2) else 0) +
      3 * (if 2 ≤ p then b.coeff (p - 2) else 0) +
      (if 3 ≤ p then b.coeff (p - 3) else 0) +
      (if 2 ≤ p then c.coeff (p - 2) else 0) +
      (if 3 ≤ p then c.coeff (p - 3) else 0) := by
  have hx2 : ∀ (q : Polynomial ℕ), (Polynomial.X ^ 2 * q).coeff p =
      if 2 ≤ p then q.coeff (p - 2) else 0 := fun q ↦ by
    rw [Polynomial.coeff_X_pow_mul']
  have hx3 : ∀ (q : Polynomial ℕ), (Polynomial.X ^ 3 * q).coeff p =
      if 3 ≤ p then q.coeff (p - 3) else 0 := fun q ↦ by
    rw [Polynomial.coeff_X_pow_mul']
  have hrew : Polynomial.X ^ 2 * a + Polynomial.X ^ 2 * (3 + Polynomial.X) * b +
      Polynomial.X ^ 2 * (1 + Polynomial.X) * c =
      Polynomial.X ^ 2 * a + (3 : Polynomial ℕ) * (Polynomial.X ^ 2 * b) +
        Polynomial.X ^ 3 * b + Polynomial.X ^ 2 * c + Polynomial.X ^ 3 * c := by ring
  rw [hrew]
  simp only [Polynomial.coeff_add, hx2, hx3,
    show (3 : Polynomial ℕ) = Polynomial.C 3 from rfl, Polynomial.coeff_C_mul]

section Theorems

variable (k : Type) [Field k]

/-- Scalar recurrence for essential Betti numbers (`arXiv:2611.17014v2`, Lem. 4.1). -/
theorem pathEssBetti_rec_scalar (n p : ℕ) (hn : 4 ≤ n) (hp : 4 ≤ p) :
    essentialBetti k (SimpleGraph.pathGraph n) p =
      essentialBetti k (SimpleGraph.pathGraph (n - 1)) (p - 2) +
      3 * essentialBetti k (SimpleGraph.pathGraph (n - 2)) (p - 2) +
      essentialBetti k (SimpleGraph.pathGraph (n - 2)) (p - 3) +
      essentialBetti k (SimpleGraph.pathGraph (n - 3)) (p - 2) +
      essentialBetti k (SimpleGraph.pathGraph (n - 3)) (p - 3) := by
  rw [pathEssBetti_eq_rec k n p (by omega) (by omega),
    pathEssBetti_eq_rec k (n - 1) (p - 2) (by omega) (by omega),
    pathEssBetti_eq_rec k (n - 2) (p - 2) (by omega) (by omega),
    pathEssBetti_eq_rec k (n - 2) (p - 3) (by omega) (by omega),
    pathEssBetti_eq_rec k (n - 3) (p - 2) (by omega) (by omega),
    pathEssBetti_eq_rec k (n - 3) (p - 3) (by omega) (by omega)]
  exact PathGraphs.pathEssBettiRec_scalar hn hp

/-- Exact agreement between `essentialPoincarePoly k (SimpleGraph.pathGraph n)` and
`pathEssPolyRec n` for all `n : ℕ` over any field `k`. -/
lemma essentialPoincarePoly_pathGraph_eq_rec (n : ℕ) :
    essentialPoincarePoly k (SimpleGraph.pathGraph n) = pathEssPolyRec n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      ext p
      rw [coeff_essentialPoincarePoly, coeff_pathEssPolyRec_base _ p (by omega)]
      cases p with
      | zero => rw [essentialBetti_pathGraph_zero_deg k _]; simp
      | succ r => exact essentialBetti_pathGraph_eq_rec_all k _ (r + 1) (Nat.succ_pos r)
    | m + 4 =>
      ext p
      rw [coeff_essentialPoincarePoly, pathEssPolyRec, coeff_ess_rec_rhs,
        ← ih (m + 3) (by omega), ← ih (m + 2) (by omega), ← ih (m + 1) (by omega)]
      simp only [coeff_essentialPoincarePoly]
      match p with
      | 0 =>
        rw [essentialBetti_pathGraph_zero_deg k (m + 4)]; simp
      | 1 =>
        rw [pathEssBetti_eq_rec k (m + 4) 1 (by omega) (by omega),
          pathEssBettiRec_ge_two_one (m + 4) (by omega)]
        simp
      | 2 =>
        rw [pathEssBetti_eq_rec k (m + 4) 2 (by omega) (by omega),
          pathEssBettiRec_ge_four_two (m + 4) (by omega),
          essentialBetti_pathGraph_zero_deg k (m + 3),
          essentialBetti_pathGraph_zero_deg k (m + 2),
          essentialBetti_pathGraph_zero_deg k (m + 1)]
        simp
      | 3 =>
        rw [pathEssBetti_eq_rec k (m + 4) 3 (by omega) (by omega),
          essentialBetti_pathGraph_eq_rec_all k (m + 3) 1 (by omega),
          essentialBetti_pathGraph_eq_rec_all k (m + 2) 1 (by omega),
          essentialBetti_pathGraph_eq_rec_all k (m + 1) 1 (by omega),
          essentialBetti_pathGraph_zero_deg k (m + 2),
          essentialBetti_pathGraph_zero_deg k (m + 1)]
        cases m with
        | zero => simp [pathEssBettiRec, pathPQRT]
        | succ j =>
          rw [show j + 1 + 4 = j + 5 by omega, pathEssBettiRec_ge_five_three j,
            pathEssBettiRec_ge_two_one (j + 1 + 3) (by omega),
            pathEssBettiRec_ge_two_one (j + 1 + 2) (by omega),
            pathEssBettiRec_ge_two_one (j + 1 + 1) (by omega)]
          simp
      | q + 4 =>
        have h := pathEssBetti_rec_scalar k (m + 4) (q + 4) (by omega) (by omega)
        simp only [show q + 4 - 2 = q + 2 by omega, show q + 4 - 3 = q + 1 by omega] at h
        simp only [show 2 ≤ q + 4 by omega, show 3 ≤ q + 4 by omega, ite_true,
          show q + 4 - 2 = q + 2 by omega, show q + 4 - 3 = q + 1 by omega]
        exact h

/-- Recurrence for essential Poincaré polynomials of path graphs (`arXiv:2611.17014v2`,
Lem. 4.2). -/
theorem pathEssPoincarePoly_rec (n : ℕ) (hn : 4 ≤ n) :
    essentialPoincarePoly k (SimpleGraph.pathGraph n) =
      Polynomial.X ^ 2 * essentialPoincarePoly k (SimpleGraph.pathGraph (n - 1)) +
      Polynomial.X ^ 2 * (3 + Polynomial.X) *
        essentialPoincarePoly k (SimpleGraph.pathGraph (n - 2)) +
      Polynomial.X ^ 2 * (1 + Polynomial.X) *
        essentialPoincarePoly k (SimpleGraph.pathGraph (n - 3)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [essentialPoincarePoly_pathGraph_eq_rec k (m + 4),
    show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
    show m + 4 - 3 = m + 1 by omega,
    essentialPoincarePoly_pathGraph_eq_rec k (m + 3),
    essentialPoincarePoly_pathGraph_eq_rec k (m + 2),
    essentialPoincarePoly_pathGraph_eq_rec k (m + 1),
    pathEssPolyRec]

private lemma pathEssPolyRec_explicit_aux (n : ℕ) (hn : 2 ≤ n) :
    pathEssPolyRec (n + 1) =
      Polynomial.X * thetaPoly n +
      2 * Polynomial.X ^ 2 * thetaPoly (n - 1) +
      Polynomial.X ^ 2 * (1 + Polynomial.X) * thetaPoly (n - 2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 => omega
    | 2 =>
      rw [pathEssPolyRec, PathGraphs.thetaPoly_two, PathGraphs.thetaPoly_one,
        PathGraphs.thetaPoly_zero]
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_one, map_ofNat]
      ring
    | 3 =>
      rw [pathEssPolyRec, PathGraphs.thetaPoly_add_three 0, PathGraphs.thetaPoly_two,
        PathGraphs.thetaPoly_one, PathGraphs.thetaPoly_zero]
      simp only [pathEssPolyRec, ← Polynomial.C_mul_X_pow_eq_monomial, map_one, map_ofNat]
      ring
    | 4 =>
      rw [pathEssPolyRec, PathGraphs.thetaPoly_add_three 1, PathGraphs.thetaPoly_add_three 0,
        PathGraphs.thetaPoly_two, PathGraphs.thetaPoly_one, PathGraphs.thetaPoly_zero]
      simp only [pathEssPolyRec, ← Polynomial.C_mul_X_pow_eq_monomial, map_one, map_ofNat]
      ring
    | m + 5 =>
      rw [show m + 5 + 1 = (m + 2) + 4 by omega, pathEssPolyRec,
        show m + 2 + 3 = (m + 4) + 1 by omega, show m + 2 + 2 = (m + 3) + 1 by omega,
        show m + 2 + 1 = (m + 2) + 1 by omega,
        ih (m + 4) (by omega) (by omega),
        ih (m + 3) (by omega) (by omega),
        ih (m + 2) (by omega) (by omega)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
        show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
        show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
        show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
      rw [PathGraphs.thetaPoly_add_three (m + 2),
        PathGraphs.thetaPoly_add_three (m + 1),
        PathGraphs.thetaPoly_add_three m]
      ring

/-- Explicit formula for essential Poincaré polynomials of path graphs (`arXiv:2611.17014v2`,
Thm. 4.3, Eq. (22)). -/
theorem pathEssPoincarePoly_explicit (n : ℕ) (hn : 3 ≤ n) :
    essentialPoincarePoly k (SimpleGraph.pathGraph (n + 1)) =
      Polynomial.X * thetaPoly n +
      2 * Polynomial.X ^ 2 * thetaPoly (n - 1) +
      Polynomial.X ^ 2 * (1 + Polynomial.X) * thetaPoly (n - 2) := by
  rw [essentialPoincarePoly_pathGraph_eq_rec k (n + 1)]
  exact pathEssPolyRec_explicit_aux n (by omega)

end Theorems

end DaniMainkar
