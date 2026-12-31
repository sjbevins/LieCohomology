/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.Compute.AtlasCerts.Helper
public import LieCohomology.Compute.AtlasCerts.C5CertData
public import LieCohomology.Compute.AtlasCerts.HouseCertData

/-!
# Kernel-verified essential rank certificates for C₅ and House

Discharges all pure-`ℤ` essential multidegree rank certificates for `C₅` and `House` using
`decide +kernel` (zero extra axioms), establishing the exact essential Betti numbers `β_3, β_4`
for `C₅` and `β_3, β_4, β_5` for `House` over any `[Field k] [CharZero k]`.
-/

@[expose] public section

namespace LieCohomology.Compute.AtlasCerts

open DaniMainkar DaniMainkar.Literature LieCohomology.Compute

/-- Edge list of the 5-cycle `C₅`. -/
def c5Edges : List (ℕ × ℕ) := [(0, 1), (0, 4), (1, 2), (2, 3), (3, 4)]

/-- The 5-cycle graph `C₅`. -/
abbrev c5Graph : SimpleGraph (Fin 5) := graphOfEdges 5 c5Edges

/-- Edge list of the House graph. -/
def houseEdges : List (ℕ × ℕ) := [(0, 1), (0, 3), (1, 2), (2, 3), (2, 4), (3, 4)]

/-- The House graph on 5 vertices (`C₄` glued to `K₃` along an edge). -/
abbrev houseGraph : SimpleGraph (Fin 5) := graphOfEdges 5 houseEdges

lemma check_c5Edges : checkEdges 5 c5Edges = true := by decide
lemma check_houseEdges : checkEdges 5 houseEdges = true := by decide

theorem c5EssCert3_ok : verifyGraphDegreeCerts 5 c5Edges 3 true c5EssCert3 9 = true := by
  decide +kernel

theorem c5EssCert4_ok : verifyGraphDegreeCerts 5 c5Edges 4 true c5EssCert4 46 = true := by
  decide +kernel

theorem houseEssCert3_ok :
    verifyGraphDegreeCerts 5 houseEdges 3 true houseEssCert3 12 = true := by
  decide +kernel

theorem houseEssCert4_ok :
    verifyGraphDegreeCerts 5 houseEdges 4 true houseEssCert4 72 = true := by
  decide +kernel

theorem houseEssCert5_ok :
    verifyGraphDegreeCerts 5 houseEdges 5 true houseEssCert5 126 = true := by
  decide +kernel

/-- Exact essential Betti number `β_3(C₅) = 1` over any `[Field k] [CharZero k]`. -/
theorem essentialBetti_c5_three (k : Type) [Field k] [CharZero k] :
    essentialBetti k c5Graph 3 = 1 := by
  rw [essentialBetti_eq_ess_ranks k check_c5Edges 3]
  have hr3 : (essDiffMatrixOf c5Graph (Equiv.refl (Fin 5 ⊕ₗ OrderedEdge c5Graph))
      (dmStructConst k c5Graph) 3).rank = 9 :=
    rank_essDiffMatrix_eq_of_natCerts c5Graph c5Edges
      (edgesMatchGraph_of_check check_c5Edges) 3 c5EssCert3 9 c5EssCert3_ok
  have hr2 : (essDiffMatrixOf c5Graph (Equiv.refl (Fin 5 ⊕ₗ OrderedEdge c5Graph))
      (dmStructConst k c5Graph) 2).rank = 0 := by
    have h0 : ((natSublistsLen 2 (List.range (5 + c5Edges.length))).filter
        (fun s ↦ (natMdeg 5 c5Edges s).all (· ≥ 1))).length = 0 := by decide
    have hcard := card_essIdxOf_eq_nat check_c5Edges 2
    rw [h0] at hcard
    have he := Fintype.card_eq_zero_iff.mp hcard
    have hm : essDiffMatrixOf c5Graph (Equiv.refl (Fin 5 ⊕ₗ OrderedEdge c5Graph))
        (dmStructConst k c5Graph) 2 = 0 := by
      ext _ j; exact he.elim j
    rw [hm, Matrix.rank_zero]
  have hlen : ((natSublistsLen 3 (List.range (5 + c5Edges.length))).filter
      (fun s ↦ (natMdeg 5 c5Edges s).all (· ≥ 1))).length = 10 := by decide +kernel
  rw [hlen, hr3]
  change 10 - 9 - (essDiffMatrixOf c5Graph (Equiv.refl (Fin 5 ⊕ₗ OrderedEdge c5Graph))
    (dmStructConst k c5Graph) 2).rank = 1
  rw [hr2]

/-- Exact essential Betti number `β_4(C₅) = 10` over any `[Field k] [CharZero k]`. -/
theorem essentialBetti_c5_four (k : Type) [Field k] [CharZero k] :
    essentialBetti k c5Graph 4 = 10 := by
  rw [essentialBetti_eq_ess_ranks k check_c5Edges 4]
  have hr3 : (essDiffMatrixOf c5Graph (Equiv.refl (Fin 5 ⊕ₗ OrderedEdge c5Graph))
      (dmStructConst k c5Graph) 3).rank = 9 :=
    rank_essDiffMatrix_eq_of_natCerts c5Graph c5Edges
      (edgesMatchGraph_of_check check_c5Edges) 3 c5EssCert3 9 c5EssCert3_ok
  have hr4 : (essDiffMatrixOf c5Graph (Equiv.refl (Fin 5 ⊕ₗ OrderedEdge c5Graph))
      (dmStructConst k c5Graph) 4).rank = 46 :=
    rank_essDiffMatrix_eq_of_natCerts c5Graph c5Edges
      (edgesMatchGraph_of_check check_c5Edges) 4 c5EssCert4 46 c5EssCert4_ok
  have hlen : ((natSublistsLen 4 (List.range (5 + c5Edges.length))).filter
      (fun s ↦ (natMdeg 5 c5Edges s).all (· ≥ 1))).length = 65 := by decide +kernel
  rw [hlen, hr4]
  change 65 - 46 - (essDiffMatrixOf c5Graph (Equiv.refl (Fin 5 ⊕ₗ OrderedEdge c5Graph))
    (dmStructConst k c5Graph) 3).rank = 10
  rw [hr3]

/-- Exact essential Betti number `β_3(House) = 1` over any `[Field k] [CharZero k]`. -/
theorem essentialBetti_house_three (k : Type) [Field k] [CharZero k] :
    essentialBetti k houseGraph 3 = 1 := by
  rw [essentialBetti_eq_ess_ranks k check_houseEdges 3]
  have hr3 : (essDiffMatrixOf houseGraph (Equiv.refl (Fin 5 ⊕ₗ OrderedEdge houseGraph))
      (dmStructConst k houseGraph) 3).rank = 12 :=
    rank_essDiffMatrix_eq_of_natCerts houseGraph houseEdges
      (edgesMatchGraph_of_check check_houseEdges) 3 houseEssCert3 12 houseEssCert3_ok
  have hr2 : (essDiffMatrixOf houseGraph (Equiv.refl (Fin 5 ⊕ₗ OrderedEdge houseGraph))
      (dmStructConst k houseGraph) 2).rank = 0 := by
    have h0 : ((natSublistsLen 2 (List.range (5 + houseEdges.length))).filter
        (fun s ↦ (natMdeg 5 houseEdges s).all (· ≥ 1))).length = 0 := by decide
    have hcard := card_essIdxOf_eq_nat check_houseEdges 2
    rw [h0] at hcard
    have he := Fintype.card_eq_zero_iff.mp hcard
    have hm : essDiffMatrixOf houseGraph (Equiv.refl (Fin 5 ⊕ₗ OrderedEdge houseGraph))
        (dmStructConst k houseGraph) 2 = 0 := by
      ext _ j; exact he.elim j
    rw [hm, Matrix.rank_zero]
  have hlen : ((natSublistsLen 3 (List.range (5 + houseEdges.length))).filter
      (fun s ↦ (natMdeg 5 houseEdges s).all (· ≥ 1))).length = 13 := by decide +kernel
  rw [hlen, hr3]
  change 13 - 12 - (essDiffMatrixOf houseGraph (Equiv.refl (Fin 5 ⊕ₗ OrderedEdge houseGraph))
    (dmStructConst k houseGraph) 2).rank = 1
  rw [hr2]

/-- Exact essential Betti number `β_4(House) = 14` over any `[Field k] [CharZero k]`. -/
theorem essentialBetti_house_four (k : Type) [Field k] [CharZero k] :
    essentialBetti k houseGraph 4 = 14 := by
  rw [essentialBetti_eq_ess_ranks k check_houseEdges 4]
  have hr3 : (essDiffMatrixOf houseGraph (Equiv.refl (Fin 5 ⊕ₗ OrderedEdge houseGraph))
      (dmStructConst k houseGraph) 3).rank = 12 :=
    rank_essDiffMatrix_eq_of_natCerts houseGraph houseEdges
      (edgesMatchGraph_of_check check_houseEdges) 3 houseEssCert3 12 houseEssCert3_ok
  have hr4 : (essDiffMatrixOf houseGraph (Equiv.refl (Fin 5 ⊕ₗ OrderedEdge houseGraph))
      (dmStructConst k houseGraph) 4).rank = 72 :=
    rank_essDiffMatrix_eq_of_natCerts houseGraph houseEdges
      (edgesMatchGraph_of_check check_houseEdges) 4 houseEssCert4 72 houseEssCert4_ok
  have hlen : ((natSublistsLen 4 (List.range (5 + houseEdges.length))).filter
      (fun s ↦ (natMdeg 5 houseEdges s).all (· ≥ 1))).length = 98 := by decide +kernel
  rw [hlen, hr4]
  change 98 - 72 - (essDiffMatrixOf houseGraph (Equiv.refl (Fin 5 ⊕ₗ OrderedEdge houseGraph))
    (dmStructConst k houseGraph) 3).rank = 14
  rw [hr3]

/-- Exact essential Betti number `β_5(House) = 66` over any `[Field k] [CharZero k]`. -/
theorem essentialBetti_house_five (k : Type) [Field k] [CharZero k] :
    essentialBetti k houseGraph 5 = 66 := by
  rw [essentialBetti_eq_ess_ranks k check_houseEdges 5]
  have hr4 : (essDiffMatrixOf houseGraph (Equiv.refl (Fin 5 ⊕ₗ OrderedEdge houseGraph))
      (dmStructConst k houseGraph) 4).rank = 72 :=
    rank_essDiffMatrix_eq_of_natCerts houseGraph houseEdges
      (edgesMatchGraph_of_check check_houseEdges) 4 houseEssCert4 72 houseEssCert4_ok
  have hr5 : (essDiffMatrixOf houseGraph (Equiv.refl (Fin 5 ⊕ₗ OrderedEdge houseGraph))
      (dmStructConst k houseGraph) 5).rank = 126 :=
    rank_essDiffMatrix_eq_of_natCerts houseGraph houseEdges
      (edgesMatchGraph_of_check check_houseEdges) 5 houseEssCert5 126 houseEssCert5_ok
  have hlen : ((natSublistsLen 5 (List.range (5 + houseEdges.length))).filter
      (fun s ↦ (natMdeg 5 houseEdges s).all (· ≥ 1))).length = 264 := by decide +kernel
  rw [hlen, hr5]
  change 264 - 126 - (essDiffMatrixOf houseGraph (Equiv.refl (Fin 5 ⊕ₗ OrderedEdge houseGraph))
    (dmStructConst k houseGraph) 4).rank = 66
  rw [hr4]

end LieCohomology.Compute.AtlasCerts
