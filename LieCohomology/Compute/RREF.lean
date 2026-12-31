/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Bevins, LieCohomology Authors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Rat.Defs

/-!
# Computable Gauss–Jordan RREF and cohomology exploration helpers

Fast `#eval` linear algebra over `ℚ` and `ZMod p` for exploring Betti numbers, Poincaré
polynomials, explicit cocycle bases, coboundary reduction, and Dixmier connecting matrices `θ_X`,
plus emitting rank certificates `(L, R, U, V)` for zero-extra-axiom kernel verification via
`Matrix.rank_eq_of_cert`.
-/

@[expose] public section

universe u

namespace LieCohomology.Compute

/-- Result of computable reduced row echelon form over a field `k` (e.g. `ℚ` or `ZMod p`). -/
structure RREFResult (k : Type u) where
  /-- Matrix in reduced row echelon form (row-major `Array`). -/
  matrix : Array (Array k)
  /-- Indices of pivot columns in strictly increasing order. -/
  pivots : Array Nat
  /-- Cumulative row-operation matrix `P` satisfying `P * M = matrix`. -/
  transform : Array (Array k)
  deriving Repr

/-- Identity matrix of size `m × m` as a row-major `Array`. -/
def initId {k : Type u} [Field k] (m : Nat) : Array (Array k) :=
  (Array.range m).map fun i ↦ (Array.range m).map fun j ↦ if i == j then 1 else 0

/-- Swap rows `i` and `j` of a row-major matrix if both indices are in bounds. -/
def swapRows {k : Type u} (A : Array (Array k)) (i j : Nat) : Array (Array k) :=
  if i == j then A
  else if hi : i < A.size then
    if hj : j < A.size then
      let ri := A[i]
      let rj := A[j]
      (A.set i rj hi).set j ri (by simpa [Array.size_set] using hj)
    else A
  else A

/-- Multiply row `i` of a row-major matrix by `c`. -/
def scaleRow {k : Type u} [Field k] (A : Array (Array k)) (i : Nat) (c : k) :
    Array (Array k) :=
  if hi : i < A.size then A.set i (A[i].map (c * ·)) hi else A

/-- Add `c` times row `src` to row `dst` of a row-major matrix. -/
def addScaledRow {k : Type u} [Field k] (A : Array (Array k)) (dst src : Nat) (c : k) :
    Array (Array k) :=
  if hdst : dst < A.size then
    if hsrc : src < A.size then
      let rd := A[dst]
      let rs := A[src]
      let rd' := (Array.range rd.size).map fun j ↦ rd.getD j 0 + c * rs.getD j 0
      A.set dst rd' hdst
    else A
  else A

/-- Find the first row `≥ startRow` with a nonzero entry in column `col`. -/
def findPivotRow {k : Type u} [Field k] [DecidableEq k]
    (A : Array (Array k)) (startRow col : Nat) : Option Nat :=
  (List.range (A.size - startRow)).findSome? fun d ↦
    let i := startRow + d
    if (A.getD i #[]).getD col 0 != 0 then some i else none

/-- Multiply a row-major matrix by a column vector. -/
def matVecMul {k : Type u} [Field k] (A : Array (Array k)) (v : Array k) : Array k :=
  A.map fun row ↦
    (List.range row.size).foldl (fun acc j ↦ acc + row.getD j 0 * v.getD j 0) 0

/-- Computable Gauss–Jordan RREF over any decidable field `k` (intended for `#eval` over `ℚ`
and `ZMod p`). -/
def rref {k : Type u} [Field k] [DecidableEq k] (M : Array (Array k)) : RREFResult k :=
  let m := M.size
  let n := if h : 0 < m then M[0].size else 0
  let (mat, tr, pivs, _) :=
    (List.range n).foldl (fun (st : Array (Array k) × Array (Array k) × Array Nat × Nat) col ↦
      let (curA, curP, pivs, r) := st
      if r ≥ m then st
      else match findPivotRow curA r col with
      | none => st
      | some p =>
        let curA1 := swapRows curA r p
        let curP1 := swapRows curP r p
        let piv := (curA1.getD r #[]).getD col 0
        let inv := piv⁻¹
        let curA2 := scaleRow curA1 r inv
        let curP2 := scaleRow curP1 r inv
        let (curA3, curP3) :=
          (List.range m).foldl (fun (acc : Array (Array k) × Array (Array k)) i ↦
            if i == r then acc
            else
              let fac := (acc.1.getD i #[]).getD col 0
              if fac == 0 then acc
              else (addScaledRow acc.1 i r (-fac), addScaledRow acc.2 i r (-fac)))
            (curA2, curP2)
        (curA3, curP3, pivs.push col, r + 1))
      (M, initId m, #[], 0)
  ⟨mat, pivs, tr⟩

/-- From `rref M`, emit the rank certificate `(r, L, R, U, V)` for kernel verification via
`Matrix.rank_eq_of_cert`. -/
def computeRankCert {k : Type u} [Field k] [DecidableEq k] (M : Array (Array k)) :
    Nat × Array (Array k) × Array (Array k) × Array (Array k) × Array (Array k) :=
  let res := rref M
  let r := res.pivots.size
  let n := if h : 0 < M.size then M[0].size else 0
  let L := M.map fun row ↦ res.pivots.map fun c ↦ row.getD c 0
  let R := res.matrix.extract 0 r
  let U := res.transform.extract 0 r
  let V := (Array.range n).map fun i ↦ res.pivots.map fun c ↦ if i == c then 1 else 0
  (r, L, R, U, V)

/-- Compute the Betti numbers `[b_0, b_1, ..., b_d]` via `#eval` from structure constants. -/
def bettiNumbers {k : Type u} [Field k] [DecidableEq k]
    (dim : Nat) (diffMat : Nat → Array (Array k)) : Array Nat :=
  let ranks := (Array.range (dim + 1)).map fun p ↦ (rref (diffMat p)).pivots.size
  (Array.range (dim + 1)).map fun p ↦
    let dm := if p == 0 then 0 else ranks.getD (p - 1) 0
    Nat.choose dim p - ranks.getD p 0 - dm

/-- Convert an array of Betti numbers `[b_0, b_1, ...]` into a `Polynomial ℕ`. -/
noncomputable def poincarePoly (betti : Array Nat) : Polynomial ℕ :=
  (List.finRange betti.size).foldl
    (fun acc i ↦ acc + Polynomial.monomial i.val betti[i]) 0

/-- Compute the explicit matrix of the Dixmier connecting map `θ_X = L_X` on `H^p(I, k)`
in terms of cohomology basis representatives returned by `rref`. -/
def dixmierThetaMatrix {k : Type u} [Field k] [DecidableEq k]
    (lieDerivMat : Array (Array k))
    (diffPrev : Array (Array k))
    (cocycleBasis : Array (Array k)) : Array (Array k) :=
  let cCols := cocycleBasis.size
  if cCols == 0 then #[]
  else
    let m := diffPrev.size
    let bCols := if h : 0 < m then diffPrev[0].size else 0
    let aug := (Array.range m).map fun i ↦
      (diffPrev.getD i #[]) ++ (cocycleBasis.map fun v ↦ v.getD i 0)
    let res := rref aug
    let cols := cocycleBasis.map fun v ↦
      let y := matVecMul res.transform (matVecMul lieDerivMat v)
      (Array.range cCols).map fun j ↦
        let targetCol := bCols + j
        match (List.range res.pivots.size).find? fun r ↦ res.pivots.getD r 0 == targetCol with
        | some r => y.getD r 0
        | none => 0
    (Array.range cCols).map fun i ↦ cols.map fun col ↦ col.getD i 0

end LieCohomology.Compute
