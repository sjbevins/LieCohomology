/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.Compute.AtlasCerts.SmallCerts
public import LieCohomology.DaniMainkar.Literature.DisjointUnion
public import LieCohomology.DaniMainkar.Literature.StarEssential
public import LieCohomology.DaniMainkar.Literature.StarGraphs
public import LieCohomology.DaniMainkar.PathGraphs.TotalPoly

/-!
# Verified Betti vectors for the 16 family-derived Atlas graphs

Together with `SmallCerts` (`K₃, Paw, C₄, Diamond`), `K4Cert` (`K₄`), and `C5HouseFull`
(`C₅, House`), this module completes all **23** graphs in the interactive wiki Atlas:

* Edgeless (`K₁, 2K₁, 3K₁, 4K₁`) via `bettiNumber_bot`
* Paths (`P₂, P₃, P₄, P₅, P₆`) via `poincarePoly_pathGraph_eq_rec`
* Stars (`S₃, S₄`) via `bettiNumber_starGraph`
* Disjoint unions (`P₂+K₁, P₂+2K₁, 2P₂, P₃+K₁, K₃+K₁`) via `bettiNumber_sumGraph`
-/

@[expose] public section

namespace LieCohomology.Compute.AtlasCerts

open DaniMainkar DaniMainkar.Literature

private lemma coeff_poincare_eq_betti (k : Type) [Field k] {V : Type} [Fintype V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ) :
    (poincarePoly k G).coeff p = bettiNumber k G p := by
  unfold poincarePoly
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  by_cases hp : p < Fintype.card V + Fintype.card (OrderedEdge G) + 1
  · rw [Finset.sum_eq_single p (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_range.mpr hp) h)]
    simp
  · rw [bettiNumber_eq_zero_of_lt k G (by omega)]
    exact Finset.sum_eq_zero fun j hj ↦ by
      simp [ne_of_lt (by rw [Finset.mem_range] at hj; omega : j < p)]

private lemma pathGraph_betti_eq (k : Type) [Field k] (n p : ℕ) :
    bettiNumber k (SimpleGraph.pathGraph n) p = (pathPolyRec n).coeff p := by
  rw [← coeff_poincare_eq_betti, poincarePoly_pathGraph_eq_rec k n]

/-! ### Edgeless graphs: `K₁, 2K₁, 3K₁, 4K₁` -/

/-- Exact Betti vector of `K₁`: `[1, 1]`. -/
theorem bettiNumber_k1 (k : Type) [Field k] (p : ℕ) :
    bettiNumber k (⊥ : SimpleGraph (Fin 1)) p = [1, 1].getD p 0 := by
  rw [bettiNumber_bot k (V := Fin 1) p, Fintype.card_fin]
  match p with
  | 0 => decide | 1 => decide
  | p + 2 => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < p + 2)]

/-- Exact Betti vector of `2K₁`: `[1, 2, 1]`. -/
theorem bettiNumber_2k1 (k : Type) [Field k] (p : ℕ) :
    bettiNumber k (⊥ : SimpleGraph (Fin 2)) p = [1, 2, 1].getD p 0 := by
  rw [bettiNumber_bot k (V := Fin 2) p, Fintype.card_fin]
  match p with
  | 0 => decide | 1 => decide | 2 => decide
  | p + 3 => simp [Nat.choose_eq_zero_of_lt (by omega : 2 < p + 3)]

/-- Exact Betti vector of `3K₁`: `[1, 3, 3, 1]`. -/
theorem bettiNumber_3k1 (k : Type) [Field k] (p : ℕ) :
    bettiNumber k (⊥ : SimpleGraph (Fin 3)) p = [1, 3, 3, 1].getD p 0 := by
  rw [bettiNumber_bot k (V := Fin 3) p, Fintype.card_fin]
  match p with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide
  | p + 4 => simp [Nat.choose_eq_zero_of_lt (by omega : 3 < p + 4)]

/-- Exact Betti vector of `4K₁`: `[1, 4, 6, 4, 1]`. -/
theorem bettiNumber_4k1 (k : Type) [Field k] (p : ℕ) :
    bettiNumber k (⊥ : SimpleGraph (Fin 4)) p = [1, 4, 6, 4, 1].getD p 0 := by
  rw [bettiNumber_bot k (V := Fin 4) p, Fintype.card_fin]
  match p with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide
  | p + 5 => simp [Nat.choose_eq_zero_of_lt (by omega : 4 < p + 5)]

/-! ### Path graphs: `P₂, P₃, P₄, P₅, P₆` -/

private lemma pathPoly_coeff_eq_getD (n : ℕ) (cs : List ℕ)
    (heq : pathPolyRec n = ∑ i ∈ Finset.range cs.length, Polynomial.monomial i (cs.getD i 0))
    (p : ℕ) : (pathPolyRec n).coeff p = cs.getD p 0 := by
  rw [heq, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  by_cases hp : p < cs.length
  · rw [Finset.sum_eq_single p (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_range.mpr hp) h)]
    simp
  · rw [Finset.sum_eq_zero fun j hj ↦ by
      simp [ne_of_lt (by rw [Finset.mem_range] at hj; omega : j < p)]]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : cs.length ≤ p)]

private lemma pathPolyRec_two_eq :
    pathPolyRec 2 =
      ∑ i ∈ Finset.range [1, 2, 2, 1].length, Polynomial.monomial i ([1, 2, 2, 1].getD i 0) := by
  simp only [pathPolyRec, List.length_cons, List.length_nil, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add, List.getD_cons_zero, List.getD_cons_succ,
    ← Polynomial.C_mul_X_pow_eq_monomial]
  simp

private lemma pathPolyRec_three_eq :
    pathPolyRec 3 =
      ∑ i ∈ Finset.range [1, 3, 6, 6, 3, 1].length,
        Polynomial.monomial i ([1, 3, 6, 6, 3, 1].getD i 0) := by
  rw [show (3 : ℕ) = 0 + 3 from rfl, pathPolyRec, pathPolyRec_two_eq]
  simp only [pathPolyRec, List.length_cons, List.length_nil, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add, List.getD_cons_zero, List.getD_cons_succ,
    ← Polynomial.C_mul_X_pow_eq_monomial]
  simp; ring

private lemma pathPolyRec_four_eq :
    pathPolyRec 4 =
      ∑ i ∈ Finset.range [1, 4, 11, 16, 16, 11, 4, 1].length,
        Polynomial.monomial i ([1, 4, 11, 16, 16, 11, 4, 1].getD i 0) := by
  rw [show (4 : ℕ) = 1 + 3 from rfl, pathPolyRec, pathPolyRec_three_eq, pathPolyRec_two_eq]
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add, List.getD_cons_zero, List.getD_cons_succ,
    ← Polynomial.C_mul_X_pow_eq_monomial]
  simp; ring

private lemma pathPolyRec_five_eq :
    pathPolyRec 5 =
      ∑ i ∈ Finset.range [1, 5, 17, 33, 48, 48, 33, 17, 5, 1].length,
        Polynomial.monomial i ([1, 5, 17, 33, 48, 48, 33, 17, 5, 1].getD i 0) := by
  rw [show (5 : ℕ) = 2 + 3 from rfl, pathPolyRec, pathPolyRec_four_eq, pathPolyRec_three_eq]
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add, List.getD_cons_zero, List.getD_cons_succ,
    ← Polynomial.C_mul_X_pow_eq_monomial]
  simp; ring

private lemma pathPolyRec_six_eq :
    pathPolyRec 6 =
      ∑ i ∈ Finset.range [1, 6, 24, 58, 107, 140, 140, 107, 58, 24, 6, 1].length,
        Polynomial.monomial i
          ([1, 6, 24, 58, 107, 140, 140, 107, 58, 24, 6, 1].getD i 0) := by
  rw [show (6 : ℕ) = 3 + 3 from rfl, pathPolyRec, pathPolyRec_five_eq, pathPolyRec_four_eq]
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add, List.getD_cons_zero, List.getD_cons_succ,
    ← Polynomial.C_mul_X_pow_eq_monomial]
  simp; ring

/-- Exact Betti vector of `P₂ = K₂`: `[1, 2, 2, 1]`. -/
theorem bettiNumber_p2 (k : Type) [Field k] (p : ℕ) :
    bettiNumber k (SimpleGraph.pathGraph 2) p = [1, 2, 2, 1].getD p 0 := by
  rw [pathGraph_betti_eq]; exact pathPoly_coeff_eq_getD 2 _ pathPolyRec_two_eq p

/-- Exact Betti vector of `P₃ = S₂`: `[1, 3, 6, 6, 3, 1]`. -/
theorem bettiNumber_p3 (k : Type) [Field k] (p : ℕ) :
    bettiNumber k (SimpleGraph.pathGraph 3) p = [1, 3, 6, 6, 3, 1].getD p 0 := by
  rw [pathGraph_betti_eq]; exact pathPoly_coeff_eq_getD 3 _ pathPolyRec_three_eq p

/-- Exact Betti vector of `P₄`: `[1, 4, 11, 16, 16, 11, 4, 1]`. -/
theorem bettiNumber_p4 (k : Type) [Field k] (p : ℕ) :
    bettiNumber k (SimpleGraph.pathGraph 4) p = [1, 4, 11, 16, 16, 11, 4, 1].getD p 0 := by
  rw [pathGraph_betti_eq]; exact pathPoly_coeff_eq_getD 4 _ pathPolyRec_four_eq p

/-- Exact Betti vector of `P₅`: `[1, 5, 17, 33, 48, 48, 33, 17, 5, 1]`. -/
theorem bettiNumber_p5 (k : Type) [Field k] (p : ℕ) :
    bettiNumber k (SimpleGraph.pathGraph 5) p =
      [1, 5, 17, 33, 48, 48, 33, 17, 5, 1].getD p 0 := by
  rw [pathGraph_betti_eq]; exact pathPoly_coeff_eq_getD 5 _ pathPolyRec_five_eq p

/-- Exact Betti vector of `P₆`: `[1, 6, 24, 58, 107, 140, 140, 107, 58, 24, 6, 1]`. -/
theorem bettiNumber_p6 (k : Type) [Field k] (p : ℕ) :
    bettiNumber k (SimpleGraph.pathGraph 6) p =
      [1, 6, 24, 58, 107, 140, 140, 107, 58, 24, 6, 1].getD p 0 := by
  rw [pathGraph_betti_eq]; exact pathPoly_coeff_eq_getD 6 _ pathPolyRec_six_eq p

/-! ### Star graphs: `S₃, S₄` -/

/-- Exact Betti vector of `S₃ = K_{1,3}`: `[1, 4, 12, 18, 18, 12, 4, 1]`. -/
theorem bettiNumber_s3 (k : Type) [Field k] [CharZero k] (p : ℕ) :
    bettiNumber k (starGraph 3) p = [1, 4, 12, 18, 18, 12, 4, 1].getD p 0 := by
  rw [bettiNumber_starGraph k 3 p]
  match p with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | p + 8 =>
    rw [Nat.choose_eq_zero_of_lt (by omega : 3 < (p + 8) / 2), mul_zero]
    simp [List.getD_eq_getElem?_getD]

/-- Exact Betti vector of `S₄ = K_{1,4}`: `[1, 5, 20, 40, 60, 60, 40, 20, 5, 1]`. -/
theorem bettiNumber_s4 (k : Type) [Field k] [CharZero k] (p : ℕ) :
    bettiNumber k (starGraph 4) p = [1, 5, 20, 40, 60, 60, 40, 20, 5, 1].getD p 0 := by
  rw [bettiNumber_starGraph k 4 p]
  match p with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
  | p + 10 =>
    rw [Nat.choose_eq_zero_of_lt (by omega : 4 < (p + 10) / 2), mul_zero]
    simp [List.getD_eq_getElem?_getD]

/-! ### Disjoint unions: `P₂+K₁, P₂+2K₁, 2P₂, P₃+K₁, K₃+K₁` -/

/-- Exact Betti vector of `P₂ + K₁`: `[1, 3, 4, 3, 1]`. -/
theorem bettiNumber_p2_k1 (k : Type) [Field k] (p : ℕ) :
    bettiNumber k (sumGraph (SimpleGraph.pathGraph 2) (⊥ : SimpleGraph (Fin 1))) p =
      [1, 3, 4, 3, 1].getD p 0 := by
  rw [bettiNumber_sumGraph k _ _ p]
  simp_rw [bettiNumber_p2, bettiNumber_k1]
  match p with
  | 0 | 1 | 2 | 3 | 4 => decide
  | p + 5 =>
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have := Finset.mem_range.mp hi
    by_cases h4 : 4 ≤ i
    · simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simpa using h4 : [1, 2, 2, 1].length ≤ i)]
    · simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp; omega : [1, 1].length ≤ p + 5 - i)]

/-- Exact Betti vector of `P₂ + 2K₁`: `[1, 4, 7, 7, 4, 1]`. -/
theorem bettiNumber_p2_2k1 (k : Type) [Field k] (p : ℕ) :
    bettiNumber k (sumGraph (SimpleGraph.pathGraph 2) (⊥ : SimpleGraph (Fin 2))) p =
      [1, 4, 7, 7, 4, 1].getD p 0 := by
  rw [bettiNumber_sumGraph k _ _ p]
  simp_rw [bettiNumber_p2, bettiNumber_2k1]
  match p with
  | 0 | 1 | 2 | 3 | 4 | 5 => decide
  | p + 6 =>
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have := Finset.mem_range.mp hi
    by_cases h4 : 4 ≤ i
    · simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simpa using h4 : [1, 2, 2, 1].length ≤ i)]
    · simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp; omega : [1, 2, 1].length ≤ p + 6 - i)]

/-- Exact Betti vector of `2P₂`: `[1, 4, 8, 10, 8, 4, 1]`. -/
theorem bettiNumber_2p2 (k : Type) [Field k] (p : ℕ) :
    bettiNumber k (sumGraph (SimpleGraph.pathGraph 2) (SimpleGraph.pathGraph 2)) p =
      [1, 4, 8, 10, 8, 4, 1].getD p 0 := by
  rw [bettiNumber_sumGraph k _ _ p]
  simp_rw [bettiNumber_p2]
  match p with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide
  | p + 7 =>
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have := Finset.mem_range.mp hi
    by_cases h4 : 4 ≤ i
    · simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simpa using h4 : [1, 2, 2, 1].length ≤ i)]
    · simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp; omega : [1, 2, 2, 1].length ≤ p + 7 - i)]

/-- Exact Betti vector of `P₃ + K₁`: `[1, 4, 9, 12, 9, 4, 1]`. -/
theorem bettiNumber_p3_k1 (k : Type) [Field k] (p : ℕ) :
    bettiNumber k (sumGraph (SimpleGraph.pathGraph 3) (⊥ : SimpleGraph (Fin 1))) p =
      [1, 4, 9, 12, 9, 4, 1].getD p 0 := by
  rw [bettiNumber_sumGraph k _ _ p]
  simp_rw [bettiNumber_p3, bettiNumber_k1]
  match p with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide
  | p + 7 =>
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have := Finset.mem_range.mp hi
    by_cases h6 : 6 ≤ i
    · simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simpa using h6 : [1, 3, 6, 6, 3, 1].length ≤ i)]
    · simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp; omega : [1, 1].length ≤ p + 7 - i)]

/-- Exact Betti vector of `K₃ + K₁`: `[1, 4, 11, 20, 20, 11, 4, 1]`. -/
theorem bettiNumber_k3_k1 (k : Type) [Field k] (p : ℕ) :
    bettiNumber k (sumGraph k3Graph (⊥ : SimpleGraph (Fin 1))) p =
      [1, 4, 11, 20, 20, 11, 4, 1].getD p 0 := by
  rw [bettiNumber_sumGraph k _ _ p]
  simp_rw [bettiNumber_k3, bettiNumber_k1]
  match p with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | p + 8 =>
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have := Finset.mem_range.mp hi
    by_cases h7 : 7 ≤ i
    · simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simpa using h7 : [1, 3, 8, 12, 8, 3, 1].length ≤ i)]
    · simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp; omega : [1, 1].length ≤ p + 8 - i)]

end LieCohomology.Compute.AtlasCerts
