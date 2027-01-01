/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import LieCohomology.Hypergraph.Basic
public import LieCohomology.Hypergraph.Cohomology
public import LieCohomology.Hypergraph.ConeKernel
public import LieCohomology.Hypergraph.ConstTerm
public import LieCohomology.Hypergraph.DisjointUnionSign
public import LieCohomology.Hypergraph.DisjointUnion
public import LieCohomology.Hypergraph.ExactSeq
public import LieCohomology.Hypergraph.GradedCohom
public import LieCohomology.Hypergraph.GraphBridge
public import LieCohomology.Hypergraph.LowDegree
public import LieCohomology.Hypergraph.MaurerCartan
public import LieCohomology.Hypergraph.MaurerCartanOps
public import LieCohomology.Hypergraph.PointwiseOps
public import LieCohomology.Hypergraph.Rigidity
public import LieCohomology.Hypergraph.RigidityDeriv
public import LieCohomology.Hypergraph.SingleEdge
public import LieCohomology.Hypergraph.SingletonCohom
public import LieCohomology.Hypergraph.SliceComplex
public import LieCohomology.Hypergraph.Symplectic

/-!
# Hypergraph `L_∞`-algebras (Aldi–Bevins 2024)

Hub module re-exporting all formalization modules for Aldi–Bevins (2024),
*Cohomology of hypergraphs and `L_∞`-algebras* (`arXiv:2212.13608`, *JPAA* 228(6), 107593):

* `Basic`, `RigidityDeriv`, `Rigidity`: hypergraph `L_∞`-algebras `L(G)` and Theorem 7
  (`L_∞`-rigidity up to hypergraph isomorphism).
* `Symplectic`: Theorem 13 (symplectic structures iff `|V| + |E|` is even and `G` admits an SDR).
* `MaurerCartan`, `MaurerCartanOps`, `PointwiseOps`: Maurer–Cartan cochain complex
  `C^•(L(G))`, differential `d`, vertex-deletion operators `Δ_v`, `θ_v`, `φ_v`, and pointwise
  formulas.
* `GraphBridge`: bridge identifying `hyperBetti` of a `2`-uniform graph with Lie algebra
  cohomology `bettiNumber`.
* `GradedCohom`, `ExactSeq`, `ConeKernel`, `ConstTerm`, `SliceComplex`, `Cohomology`,
  `SingletonCohom`: deleted-vertex exact sequence (Lemma 13), constant-term projection, slice
  decomposition, Theorem 16 (finite-dimensionality), Example 22 (deleting an isolated `1`-edge),
  and Proposition 27 (`b_1(G)`).
* `LowDegree`: Proposition 20 (`b_0(G) = 1`), Proposition 25 (`b_i(G) = C(|V|, i)` for `i < N`),
  corrected Proposition 28 / Erratum #3 (`b_N(G)`), and Example 29 (`K_n^{(r)}`).
* `SingleEdge`: Example 21 (single-edge hypergraphs `e_m`, even and odd `m`).
* `DisjointUnionSign`, `DisjointUnion`: disjoint union Künneth formula `hyperBetti_disjointUnion`
  for hypergraphs without `1`-edges and Example 30
  (`hyperBetti_two_ofSimpleGraph_eq_pouseeleTirao`).
-/
