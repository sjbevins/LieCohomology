/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.Compute.AtlasCerts.Helper
public import LieCohomology.Compute.AtlasCerts.SmallCertData

/-!
# Verified Betti numbers for K₃, Paw, C₄, and Diamond

Discharges the pure-`ℤ` multidegree rank certificates in `SmallCertData` using `decide +kernel`
(zero extra axioms) and proves the exact Betti vectors over any `[Field k] [CharZero k]`.
-/

@[expose] public section

namespace LieCohomology.Compute.AtlasCerts

open DaniMainkar DaniMainkar.Literature LieCohomology.Compute

/-! ### Graph definitions and edge checks -/

/-- Edge list of the complete graph `K₃`. -/
def k3Edges : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2)]

/-- The triangle graph `K₃ = C₃`. -/
abbrev k3Graph : SimpleGraph (Fin 3) := graphOfEdges 3 k3Edges

/-- Edge list of the Paw graph. -/
def pawEdges : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2), (2, 3)]

/-- The Paw graph on 4 vertices (triangle with pendant edge). -/
abbrev pawGraph : SimpleGraph (Fin 4) := graphOfEdges 4 pawEdges

/-- Edge list of the 4-cycle `C₄`. -/
def c4Edges : List (ℕ × ℕ) := [(0, 1), (0, 3), (1, 2), (2, 3)]

/-- The 4-cycle graph `C₄ = K_{2,2}`. -/
abbrev c4Graph : SimpleGraph (Fin 4) := graphOfEdges 4 c4Edges

/-- Edge list of the Diamond graph `K₄ - e`. -/
def diamondEdges : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)]

/-- The Diamond graph `K₄ - e` on 4 vertices. -/
abbrev diamondGraph : SimpleGraph (Fin 4) := graphOfEdges 4 diamondEdges

lemma check_k3Edges : checkEdges 3 k3Edges = true := by decide
lemma check_pawEdges : checkEdges 4 pawEdges = true := by decide
lemma check_c4Edges : checkEdges 4 c4Edges = true := by decide
lemma check_diamondEdges : checkEdges 4 diamondEdges = true := by decide

/-! ### Kernel-verified rank certificates (`decide +kernel`) -/

theorem pawCert3_ok : verifyGraphDegreeCerts 4 pawEdges 3 false pawCert3 20 = true := by
  decide +kernel

theorem c4Cert3_ok : verifyGraphDegreeCerts 4 c4Edges 3 false c4Cert3 21 = true := by
  decide +kernel

theorem diamondCert3_ok :
    verifyGraphDegreeCerts 4 diamondEdges 3 false diamondCert3 31 = true := by
  decide +kernel

theorem diamondCert4_ok :
    verifyGraphDegreeCerts 4 diamondEdges 4 false diamondCert4 46 = true := by
  decide +kernel

/-! ### Exact Betti numbers of `K₃` (0 certificates needed!) -/

/-- Exact Betti vector of `K₃`: `[1, 3, 8, 12, 8, 3, 1]`. -/
theorem bettiNumber_k3 (k : Type) [Field k] (p : ℕ) :
    bettiNumber k k3Graph p = [1, 3, 8, 12, 8, 3, 1].getD p 0 := by
  have hb0 : bettiNumber k k3Graph 0 = 1 := bettiNumber_zero k k3Graph
  have hb1 : bettiNumber k k3Graph 1 = 3 := by simpa using bettiNumber_one k k3Graph
  have hb2 : bettiNumber k k3Graph 2 = 8 := by
    have h := bettiNumber_two k k3Graph
    have ht : (k3Graph.cliqueFinset 3).card = 1 := by decide
    have hdeg : ∑ v : Fin 3, (k3Graph.degree v) ^ 2 = 12 := by decide
    rw [Fintype.card_fin, ht, hdeg] at h; omega
  have hb6 : bettiNumber k k3Graph 6 = 1 :=
    (bettiNumber_dual_graphOfEdges k check_k3Edges (p := 0) (by decide)).trans hb0
  have hb5 : bettiNumber k k3Graph 5 = 3 :=
    (bettiNumber_dual_graphOfEdges k check_k3Edges (p := 1) (by decide)).trans hb1
  have hb4 : bettiNumber k k3Graph 4 = 8 :=
    (bettiNumber_dual_graphOfEdges k check_k3Edges (p := 2) (by decide)).trans hb2
  have hb3 : bettiNumber k k3Graph 3 = 12 := by
    have he := betti_euler_zero k check_k3Edges
    simp only [k3Edges, List.length_cons, List.length_nil, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add] at he
    change (1 : ℤ) * bettiNumber k k3Graph 0 + (-1) * bettiNumber k k3Graph 1 +
      1 * bettiNumber k k3Graph 2 + (-1) * bettiNumber k k3Graph 3 +
      1 * bettiNumber k k3Graph 4 + (-1) * bettiNumber k k3Graph 5 +
      1 * bettiNumber k k3Graph 6 = 0 at he
    rw [hb0, hb1, hb2, hb4, hb5, hb6] at he; omega
  match p with
  | 0 => exact hb0 | 1 => exact hb1 | 2 => exact hb2 | 3 => exact hb3
  | 4 => exact hb4 | 5 => exact hb5 | 6 => exact hb6
  | p + 7 =>
    have h0 := bettiNumber_eq_zero_of_lt k k3Graph (p := p + 7) (by
      rw [Fintype.card_fin, show Fintype.card (OrderedEdge k3Graph) = 3 from by
        rw [Fintype.card_congr (edgeOrderIso k3Graph k3Edges
          (edgesMatchGraph_of_check check_k3Edges)).symm, Fintype.card_fin]; rfl]; omega)
    simp [h0]

/-! ### Exact Betti numbers of `Paw` -/

/-- Exact Betti vector of `Paw`: `[1, 4, 14, 26, 30, 26, 14, 4, 1]`. -/
theorem bettiNumber_paw (k : Type) [Field k] [CharZero k] (p : ℕ) :
    bettiNumber k pawGraph p = [1, 4, 14, 26, 30, 26, 14, 4, 1].getD p 0 := by
  have hb0 : bettiNumber k pawGraph 0 = 1 := bettiNumber_zero k pawGraph
  have hb1 : bettiNumber k pawGraph 1 = 4 := by simpa using bettiNumber_one k pawGraph
  have hb2 : bettiNumber k pawGraph 2 = 14 := by
    have h := bettiNumber_two k pawGraph
    have ht : (pawGraph.cliqueFinset 3).card = 1 := by decide
    have hdeg : ∑ v : Fin 4, (pawGraph.degree v) ^ 2 = 18 := by decide
    rw [Fintype.card_fin, ht, hdeg] at h; omega
  have hr2 := rank_dm_two_eq k check_pawEdges 14 hb2
  have hr3 : (ceDiffMatrix (dmStructConst k pawGraph) 3).rank = 20 :=
    rank_dmDiffMatrix_eq_of_natCerts pawGraph pawEdges
      (edgesMatchGraph_of_check check_pawEdges) 3 pawCert3 20 pawCert3_ok
  have hb3 : bettiNumber k pawGraph 3 = 26 := by
    rw [bettiNumber_eq_dm_ranks k check_pawEdges 3]
    dsimp only
    rw [hr3, hr2]
    change (4 + 4).choose 3 - 20 - ((4 + 4).choose 2 - 14 - 4) = 26; decide
  have hb8 : bettiNumber k pawGraph 8 = 1 :=
    (bettiNumber_dual_graphOfEdges k check_pawEdges (p := 0) (by decide)).trans hb0
  have hb7 : bettiNumber k pawGraph 7 = 4 :=
    (bettiNumber_dual_graphOfEdges k check_pawEdges (p := 1) (by decide)).trans hb1
  have hb6 : bettiNumber k pawGraph 6 = 14 :=
    (bettiNumber_dual_graphOfEdges k check_pawEdges (p := 2) (by decide)).trans hb2
  have hb5 : bettiNumber k pawGraph 5 = 26 :=
    (bettiNumber_dual_graphOfEdges k check_pawEdges (p := 3) (by decide)).trans hb3
  have hb4 : bettiNumber k pawGraph 4 = 30 := by
    have he := betti_euler_zero k check_pawEdges
    have he' : ∑ p ∈ Finset.range 9, ((-1 : ℤ) ^ p * (bettiNumber k pawGraph p : ℤ)) = 0 := by
      rw [show (4 + pawEdges.length + 1) = 9 from rfl] at he; exact he
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at he'
    rw [hb0, hb1, hb2, hb3, hb5, hb6, hb7, hb8] at he'
    norm_num at he'; omega
  match p with
  | 0 => exact hb0 | 1 => exact hb1 | 2 => exact hb2 | 3 => exact hb3
  | 4 => exact hb4 | 5 => exact hb5 | 6 => exact hb6 | 7 => exact hb7 | 8 => exact hb8
  | p + 9 =>
    have h0 := bettiNumber_eq_zero_of_lt k pawGraph (p := p + 9) (by
      rw [Fintype.card_fin, show Fintype.card (OrderedEdge pawGraph) = 4 from by
        rw [Fintype.card_congr (edgeOrderIso pawGraph pawEdges
          (edgesMatchGraph_of_check check_pawEdges)).symm, Fintype.card_fin]; rfl]; omega)
    simp [h0]

/-! ### Exact Betti numbers of `C₄` -/

/-- Exact Betti vector of `C₄`: `[1, 4, 14, 25, 28, 25, 14, 4, 1]`. -/
theorem bettiNumber_c4 (k : Type) [Field k] [CharZero k] (p : ℕ) :
    bettiNumber k c4Graph p = [1, 4, 14, 25, 28, 25, 14, 4, 1].getD p 0 := by
  have hb0 : bettiNumber k c4Graph 0 = 1 := bettiNumber_zero k c4Graph
  have hb1 : bettiNumber k c4Graph 1 = 4 := by simpa using bettiNumber_one k c4Graph
  have hb2 : bettiNumber k c4Graph 2 = 14 := by
    have h := bettiNumber_two k c4Graph
    have ht : (c4Graph.cliqueFinset 3).card = 0 := by decide
    have hdeg : ∑ v : Fin 4, (c4Graph.degree v) ^ 2 = 16 := by decide
    rw [Fintype.card_fin, ht, hdeg] at h; omega
  have hr2 := rank_dm_two_eq k check_c4Edges 14 hb2
  have hr3 : (ceDiffMatrix (dmStructConst k c4Graph) 3).rank = 21 :=
    rank_dmDiffMatrix_eq_of_natCerts c4Graph c4Edges
      (edgesMatchGraph_of_check check_c4Edges) 3 c4Cert3 21 c4Cert3_ok
  have hb3 : bettiNumber k c4Graph 3 = 25 := by
    rw [bettiNumber_eq_dm_ranks k check_c4Edges 3]
    dsimp only
    rw [hr3, hr2]
    change (4 + 4).choose 3 - 21 - ((4 + 4).choose 2 - 14 - 4) = 25; decide
  have hb8 : bettiNumber k c4Graph 8 = 1 :=
    (bettiNumber_dual_graphOfEdges k check_c4Edges (p := 0) (by decide)).trans hb0
  have hb7 : bettiNumber k c4Graph 7 = 4 :=
    (bettiNumber_dual_graphOfEdges k check_c4Edges (p := 1) (by decide)).trans hb1
  have hb6 : bettiNumber k c4Graph 6 = 14 :=
    (bettiNumber_dual_graphOfEdges k check_c4Edges (p := 2) (by decide)).trans hb2
  have hb5 : bettiNumber k c4Graph 5 = 25 :=
    (bettiNumber_dual_graphOfEdges k check_c4Edges (p := 3) (by decide)).trans hb3
  have hb4 : bettiNumber k c4Graph 4 = 28 := by
    have he := betti_euler_zero k check_c4Edges
    have he' : ∑ p ∈ Finset.range 9, ((-1 : ℤ) ^ p * (bettiNumber k c4Graph p : ℤ)) = 0 := by
      rw [show (4 + c4Edges.length + 1) = 9 from rfl] at he; exact he
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at he'
    rw [hb0, hb1, hb2, hb3, hb5, hb6, hb7, hb8] at he'
    norm_num at he'; omega
  match p with
  | 0 => exact hb0 | 1 => exact hb1 | 2 => exact hb2 | 3 => exact hb3
  | 4 => exact hb4 | 5 => exact hb5 | 6 => exact hb6 | 7 => exact hb7 | 8 => exact hb8
  | p + 9 =>
    have h0 := bettiNumber_eq_zero_of_lt k c4Graph (p := p + 9) (by
      rw [Fintype.card_fin, show Fintype.card (OrderedEdge c4Graph) = 4 from by
        rw [Fintype.card_congr (edgeOrderIso c4Graph c4Edges
          (edgesMatchGraph_of_check check_c4Edges)).symm, Fintype.card_fin]; rfl]; omega)
    simp [h0]

/-! ### Exact Betti numbers of `Diamond` -/

/-- Exact Betti vector of `Diamond`: `[1, 4, 17, 39, 49, 49, 39, 17, 4, 1]`. -/
theorem bettiNumber_diamond (k : Type) [Field k] [CharZero k] (p : ℕ) :
    bettiNumber k diamondGraph p = [1, 4, 17, 39, 49, 49, 39, 17, 4, 1].getD p 0 := by
  have hb0 : bettiNumber k diamondGraph 0 = 1 := bettiNumber_zero k diamondGraph
  have hb1 : bettiNumber k diamondGraph 1 = 4 := by simpa using bettiNumber_one k diamondGraph
  have hb2 : bettiNumber k diamondGraph 2 = 17 := by
    have h := bettiNumber_two k diamondGraph
    have ht : (diamondGraph.cliqueFinset 3).card = 2 := by decide
    have hdeg : ∑ v : Fin 4, (diamondGraph.degree v) ^ 2 = 26 := by decide
    rw [Fintype.card_fin, ht, hdeg] at h; omega
  have hr2 := rank_dm_two_eq k check_diamondEdges 17 hb2
  have hr3 : (ceDiffMatrix (dmStructConst k diamondGraph) 3).rank = 31 :=
    rank_dmDiffMatrix_eq_of_natCerts diamondGraph diamondEdges
      (edgesMatchGraph_of_check check_diamondEdges) 3 diamondCert3 31 diamondCert3_ok
  have hr4 : (ceDiffMatrix (dmStructConst k diamondGraph) 4).rank = 46 :=
    rank_dmDiffMatrix_eq_of_natCerts diamondGraph diamondEdges
      (edgesMatchGraph_of_check check_diamondEdges) 4 diamondCert4 46 diamondCert4_ok
  have hb3 : bettiNumber k diamondGraph 3 = 39 := by
    rw [bettiNumber_eq_dm_ranks k check_diamondEdges 3]
    dsimp only
    rw [hr3, hr2]
    change (4 + 5).choose 3 - 31 - ((4 + 5).choose 2 - 17 - 5) = 39; decide
  have hb4 : bettiNumber k diamondGraph 4 = 49 := by
    rw [bettiNumber_eq_dm_ranks k check_diamondEdges 4]
    dsimp only
    rw [hr4, hr3]
    change (4 + 5).choose 4 - 46 - 31 = 49; decide
  have hb9 : bettiNumber k diamondGraph 9 = 1 :=
    (bettiNumber_dual_graphOfEdges k check_diamondEdges (p := 0) (by decide)).trans hb0
  have hb8 : bettiNumber k diamondGraph 8 = 4 :=
    (bettiNumber_dual_graphOfEdges k check_diamondEdges (p := 1) (by decide)).trans hb1
  have hb7 : bettiNumber k diamondGraph 7 = 17 :=
    (bettiNumber_dual_graphOfEdges k check_diamondEdges (p := 2) (by decide)).trans hb2
  have hb6 : bettiNumber k diamondGraph 6 = 39 :=
    (bettiNumber_dual_graphOfEdges k check_diamondEdges (p := 3) (by decide)).trans hb3
  have hb5 : bettiNumber k diamondGraph 5 = 49 :=
    (bettiNumber_dual_graphOfEdges k check_diamondEdges (p := 4) (by decide)).trans hb4
  match p with
  | 0 => exact hb0 | 1 => exact hb1 | 2 => exact hb2 | 3 => exact hb3 | 4 => exact hb4
  | 5 => exact hb5 | 6 => exact hb6 | 7 => exact hb7 | 8 => exact hb8 | 9 => exact hb9
  | p + 10 =>
    have h0 := bettiNumber_eq_zero_of_lt k diamondGraph (p := p + 10) (by
      rw [Fintype.card_fin, show Fintype.card (OrderedEdge diamondGraph) = 5 from by
        rw [Fintype.card_congr (edgeOrderIso diamondGraph diamondEdges
          (edgesMatchGraph_of_check check_diamondEdges)).symm, Fintype.card_fin]; rfl]; omega)
    simp [h0]

end LieCohomology.Compute.AtlasCerts
