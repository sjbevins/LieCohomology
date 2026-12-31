/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.Compute.AtlasCerts.Helper
public import LieCohomology.Compute.AtlasCerts.K4CertData

/-!
# Verified Betti numbers for K₄

Discharges the pure-`ℤ` multidegree rank certificates in `K4CertData` using `decide +kernel`
(zero extra axioms) and proves the exact Betti vector of `K₄` over any `[Field k] [CharZero k]`:
`[1, 4, 20, 56, 84, 90, 84, 56, 20, 4, 1]`.
-/

@[expose] public section

namespace LieCohomology.Compute.AtlasCerts

open DaniMainkar DaniMainkar.Literature LieCohomology.Compute

/-- Edge list of the complete graph `K₄`. -/
def k4Edges : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- The complete graph `K₄` on 4 vertices. -/
abbrev k4Graph : SimpleGraph (Fin 4) := graphOfEdges 4 k4Edges

lemma check_k4Edges : checkEdges 4 k4Edges = true := by decide

theorem k4Cert3_ok : verifyGraphDegreeCerts 4 k4Edges 3 false k4Cert3 45 = true := by
  decide +kernel

theorem k4Cert4_ok : verifyGraphDegreeCerts 4 k4Edges 4 false k4Cert4 81 = true := by
  decide +kernel

/-- Exact Betti vector of `K₄`: `[1, 4, 20, 56, 84, 90, 84, 56, 20, 4, 1]`. -/
theorem bettiNumber_k4 (k : Type) [Field k] [CharZero k] (p : ℕ) :
    bettiNumber k k4Graph p = [1, 4, 20, 56, 84, 90, 84, 56, 20, 4, 1].getD p 0 := by
  have hb0 : bettiNumber k k4Graph 0 = 1 := bettiNumber_zero k k4Graph
  have hb1 : bettiNumber k k4Graph 1 = 4 := by simpa using bettiNumber_one k k4Graph
  have hb2 : bettiNumber k k4Graph 2 = 20 := by
    have h := bettiNumber_two k k4Graph
    have ht : (k4Graph.cliqueFinset 3).card = 4 := by decide
    have hdeg : ∑ v : Fin 4, (k4Graph.degree v) ^ 2 = 36 := by decide
    rw [Fintype.card_fin, ht, hdeg] at h; omega
  have hr2 := rank_dm_two_eq k check_k4Edges 20 hb2
  have hr3 : (ceDiffMatrix (dmStructConst k k4Graph) 3).rank = 45 :=
    rank_dmDiffMatrix_eq_of_natCerts k4Graph k4Edges
      (edgesMatchGraph_of_check check_k4Edges) 3 k4Cert3 45 k4Cert3_ok
  have hr4 : (ceDiffMatrix (dmStructConst k k4Graph) 4).rank = 81 :=
    rank_dmDiffMatrix_eq_of_natCerts k4Graph k4Edges
      (edgesMatchGraph_of_check check_k4Edges) 4 k4Cert4 81 k4Cert4_ok
  have hb3 : bettiNumber k k4Graph 3 = 56 := by
    rw [bettiNumber_eq_dm_ranks k check_k4Edges 3]
    dsimp only
    rw [hr3, hr2]
    change (4 + 6).choose 3 - 45 - ((4 + 6).choose 2 - 20 - 6) = 56; decide
  have hb4 : bettiNumber k k4Graph 4 = 84 := by
    rw [bettiNumber_eq_dm_ranks k check_k4Edges 4]
    dsimp only
    rw [hr4, hr3]
    change (4 + 6).choose 4 - 81 - 45 = 84; decide
  have hb10 : bettiNumber k k4Graph 10 = 1 :=
    (bettiNumber_dual_graphOfEdges k check_k4Edges (p := 0) (by decide)).trans hb0
  have hb9 : bettiNumber k k4Graph 9 = 4 :=
    (bettiNumber_dual_graphOfEdges k check_k4Edges (p := 1) (by decide)).trans hb1
  have hb8 : bettiNumber k k4Graph 8 = 20 :=
    (bettiNumber_dual_graphOfEdges k check_k4Edges (p := 2) (by decide)).trans hb2
  have hb7 : bettiNumber k k4Graph 7 = 56 :=
    (bettiNumber_dual_graphOfEdges k check_k4Edges (p := 3) (by decide)).trans hb3
  have hb6 : bettiNumber k k4Graph 6 = 84 :=
    (bettiNumber_dual_graphOfEdges k check_k4Edges (p := 4) (by decide)).trans hb4
  have hb5 : bettiNumber k k4Graph 5 = 90 := by
    have he := betti_euler_zero k check_k4Edges
    have he' : ∑ p ∈ Finset.range 11, ((-1 : ℤ) ^ p * (bettiNumber k k4Graph p : ℤ)) = 0 := by
      rw [show (4 + k4Edges.length + 1) = 11 from rfl] at he; exact he
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at he'
    rw [hb0, hb1, hb2, hb3, hb4, hb6, hb7, hb8, hb9, hb10] at he'
    norm_num at he'; omega
  match p with
  | 0 => exact hb0 | 1 => exact hb1 | 2 => exact hb2 | 3 => exact hb3 | 4 => exact hb4
  | 5 => exact hb5 | 6 => exact hb6 | 7 => exact hb7 | 8 => exact hb8 | 9 => exact hb9
  | 10 => exact hb10
  | p + 11 =>
    have h0 := bettiNumber_eq_zero_of_lt k k4Graph (p := p + 11) (by
      rw [Fintype.card_fin, show Fintype.card (OrderedEdge k4Graph) = 6 from by
        rw [Fintype.card_congr (edgeOrderIso k4Graph k4Edges
          (edgesMatchGraph_of_check check_k4Edges)).symm, Fintype.card_fin]; rfl]; omega)
    simp [h0]

end LieCohomology.Compute.AtlasCerts
