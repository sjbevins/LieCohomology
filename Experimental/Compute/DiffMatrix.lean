/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Experimental.DaniMainkar.Grading
public import LieCohomology.ForMathlib.Algebra.Lie.Cohomology.CartanMagic
public import LieCohomology.ForMathlib.LinearAlgebra.Matrix.RankCert
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.Sum.Order

/-!
# Explicit differential matrices and Betti-number bridge

Expresses the scalar Chevalley–Eilenberg differential `ceDifferential` in the ordered basis of
`p`-cochains indexed by `p`-element subsets (`CochainIdx I p`), specializes to weight-blocked
`{-1, 0, 1}` matrices for `DaniMainkar R G`, and connects cohomology dimensions to matrix ranks
(ready to be certified via `Matrix.rank_eq_of_cert`).
-/

@[expose] public section

universe u v

namespace LieCohomology.Compute

section DiffMatrix

/-- Canonical lexicographic linear order on `DaniMainkar.OrderedEdge G`. -/
instance orderedEdgeLinearOrder {V : Type v} [LinearOrder V] (G : SimpleGraph V) :
    LinearOrder (DaniMainkar.OrderedEdge G) :=
  LinearOrder.lift' (fun e ↦ toLex e.1) fun _ _ h ↦ Subtype.ext (toLex.injective h)

/-- Canonical `Fintype` instance on the linearly ordered sum `V ⊕ₗ DaniMainkar.OrderedEdge G`. -/
instance lexSumFintype {α β : Type v} [Fintype α] [Fintype β] : Fintype (α ⊕ₗ β) :=
  Fintype.ofEquiv (α ⊕ β) toLex

variable {R : Type u} [CommRing R] {I : Type v} [Fintype I] [LinearOrder I]

/-- The basis index type for `p`-cochains: subsets of `I` of cardinality `p`. -/
abbrev CochainIdx (I : Type v) [Fintype I] (p : ℕ) : Type v :=
  { s : Finset I // s.card = p }

/-- Explicit Chevalley–Eilenberg differential matrix `D_p` for trivial coefficients `R`,
given structure constants `c i j k` representing `⁅e_i, e_j⁆ = ∑ k, c i j k • e_k`.
Rows are indexed by `(p + 1)`-subsets `T` and columns by `p`-subsets `S`. -/
def ceDiffMatrix (c : I → I → I → R) (p : ℕ) :
    Matrix (CochainIdx I (p + 1)) (CochainIdx I p) R :=
  fun T S ↦
    let ts := T.1.sort (· ≤ ·)
    -- Sum over pairs `a < b` in `ts` and `k ∈ S` such that `S \ {k} = T \ {a, b}`.
    (List.finRange (ts.length)).foldl (fun acc ia ↦
      (List.finRange (ts.length)).foldl (fun acc' ib ↦
        if _ : ia.val < ib.val then
          let a := ts[ia]
          let b := ts[ib]
          let rest := (T.1.erase a).erase b
          if rest ⊆ S.1 then
            let sDiff := S.1 \ rest
            acc' + sDiff.sum fun k ↦
              -- Sign from removing `a, b` and inserting `k` in sorted order in `S`.
              (-1 : R) ^ (ia.val + ib.val) *
              (-1 : R) ^ ((S.1.filter (· < k)).card) *
              c a b k
          else acc'
        else acc') acc) 0

/-- Weight of a subset of the linearly ordered basis `V ⊕ₗ DaniMainkar.OrderedEdge G`. -/
def subsetWeightLex {V : Type v} [LinearOrder V] (G : SimpleGraph V)
    (S : Finset (V ⊕ₗ DaniMainkar.OrderedEdge G)) : ℕ :=
  S.sum fun x ↦ DaniMainkar.genWeight G (ofLex x)

/-- For `DaniMainkar R G`, the weight-`w` block of `D_p` has entries in `{-1, 0, 1}`. -/
def dmDiffMatrix {V : Type v} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p w : ℕ) :
    Matrix
      { T : CochainIdx (V ⊕ₗ DaniMainkar.OrderedEdge G) (p + 1) //
        subsetWeightLex G T.1 = w }
      { S : CochainIdx (V ⊕ₗ DaniMainkar.OrderedEdge G) p //
        subsetWeightLex G S.1 = w }
      ℤ :=
  fun T S ↦
    ceDiffMatrix (fun i j k ↦
      match ofLex i, ofLex j, ofLex k with
      | Sum.inl a, Sum.inl b, Sum.inr e =>
        if a = e.1.1 ∧ b = e.1.2 then 1
        else if a = e.1.2 ∧ b = e.1.1 then -1
        else 0
      | _, _, _ => 0) p T.1 S.1

/-- The basis of `p`-cochains (with trivial scalar coefficients) induced by a basis `b` of `L`,
indexed by `p`-element subsets `CochainIdx I p`. -/
noncomputable def cochainBasis {L : Type v} [LieRing L] [LieAlgebra R L]
    (b : Module.Basis I R L) (p : ℕ) :
    Module.Basis (CochainIdx I p) R
      (LieModule.Cohomology.cochain R L (TrivialLieModule R L R) p) := by
  -- Hint: send a `p`-subset `S` to the exterior product of dual coordinates `b.coord i` for
  -- `i ∈ S` (in increasing order).
  sorry

/-- Bridge theorem: `ceDiffMatrix` represents `ceDifferential` in the ordered basis of
`p`-cochains induced by a basis of `L`. -/
theorem ceDiffMatrix_toLin_eq {L : Type v} [LieRing L] [LieAlgebra R L]
    (b : Module.Basis I R L) (c : I → I → I → R)
    (hc : ∀ i j k, b.repr ⁅b i, b j⁆ k = c i j k) (p : ℕ) :
    Matrix.toLin (cochainBasis b p) (cochainBasis b (p + 1)) (ceDiffMatrix c p) =
      LieModule.Cohomology.ceDifferential R L (TrivialLieModule R L R) p := by
  -- Hint: compare both linear maps on `cochainBasis b p S`, evaluating on the sorted tuple of
  -- each `T : CochainIdx I (p + 1)`.
  sorry

/-- Exact Betti number formula over a field `k`:
`dim_k H^p(L, k) = choose d p - rank D_p - rank D_{p-1}` (with `D_{-1} = 0`). -/
theorem finrank_cohomology_eq {k : Type u} [Field k] {L : Type u} [LieRing L] [LieAlgebra k L]
    {I₀ : Type u} [Fintype I₀] [LinearOrder I₀]
    (b : Module.Basis I₀ k L) (c : I₀ → I₀ → I₀ → k)
    (hc : ∀ i j l, b.repr ⁅b i, b j⁆ l = c i j l) (p : ℕ) :
    let dp := (ceDiffMatrix c p).rank
    let dm := match p with | 0 => 0 | q + 1 => (ceDiffMatrix c q).rank
    Module.finrank k (LieModule.Cohomology.ceCohomology k L (TrivialLieModule k L k) p) =
      Nat.choose (Fintype.card I₀) p - dp - dm := by
  -- Hint: use rank-nullity on `ceDifferential p`, `ceDiffMatrix_toLin_eq`, and
  -- `Matrix.rank_eq_finrank_range_toLin`.
  sorry

end DiffMatrix

end LieCohomology.Compute
