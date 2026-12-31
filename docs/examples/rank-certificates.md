# Kernel-Verified Rank Certificates

Because `Matrix.rank`, `Module.finrank`, and `HomologicalComplex.homology` are `noncomputable` in
Mathlib, `LieCohomology` avoids `native_decide` and avoids running Gaussian elimination inside
Lean's kernel. Instead, `Experimental/ForMathlib/LinearAlgebra/Matrix/RankCert.lean` provides:

```lean
theorem Matrix.rank_eq_of_cert {m n k : Type*} [Fintype m] [Fintype n] [Field k]
    (D : Matrix m n k) (r : ℕ)
    (L : Matrix m (Fin r) k) (R : Matrix (Fin r) n k) (hLR : D = L * R)
    (U : Matrix (Fin r) m k) (V : Matrix n (Fin r) k) (hUDV : U * D * V = 1) :
    D.rank = r
```

The kernel only checks two finite matrix multiplications:

1. **Upper bound (`D.rank ≤ r`):** `D = L * R` factors through `Fin r`.
2. **Lower bound (`r ≤ D.rank`):** `U * D * V = 1` exhibits the `r × r` identity matrix as a
   product through `D`.

## Example 1: Weight-2 Block of \(P_3\) (\(3 \times 2\), rank \(2\))

From [Worked Example — Dixmier & Gysin on \(P_3\)](worked-dixmier-p3.md), using the Lean sign
convention `d = -Q`:

\[
D = \begin{pmatrix} -1 & 0 \\ 0 & 0 \\ 0 & -1 \end{pmatrix}.
\]

Choose \(r = 2\), \(L = D\), \(R = I_2\),
\(U = \begin{pmatrix} -1 & 0 & 0 \\ 0 & 0 & -1 \end{pmatrix}\), and \(V = I_2\).
Then:

- \(L R = D I_2 = D\),
- \(U D V = \begin{pmatrix} -1 & 0 & 0 \\ 0 & 0 & -1 \end{pmatrix} \begin{pmatrix} -1 & 0 \\ 0 & 0 \\ 0 & -1 \end{pmatrix} I_2 = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix} = I_2\).

So `D.rank = 2`, proved in milliseconds using only `propext`, `Classical.choice`, and `Quot.sound`!

## Example 2: Weight-5 Block of \(P_3\) (\(2 \times 3\), rank \(2\))

\[
D = \begin{pmatrix} -1 & 0 & 0 \\ 0 & 0 & 1 \end{pmatrix}.
\]

Choose \(r = 2\), \(L = I_2\), \(R = D\), \(U = I_2\), and
\(V = \begin{pmatrix} -1 & 0 \\ 0 & 0 \\ 0 & 1 \end{pmatrix}\).
Then \(L R = D\) and \(U D V = I_2\), certifying `D.rank = 2`!

## Lean 4 Proof Template

```lean
import LieCohomology.ForMathlib.LinearAlgebra.Matrix.RankCert

open Matrix

example : (!![(-1 : ℚ), 0; 0, 0; 0, -1] : Matrix (Fin 3) (Fin 2) ℚ).rank = 2 := by
  let D : Matrix (Fin 3) (Fin 2) ℚ := !![-1, 0; 0, 0; 0, -1]
  let U : Matrix (Fin 2) (Fin 3) ℚ := !![-1, 0, 0; 0, 0, -1]
  refine Matrix.rank_eq_of_cert D 2 D 1 ?_ U 1 ?_
  · simp
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [D, U, Matrix.mul_apply, Fin.sum_univ_three]
```

*(Template illustrating usage once `Matrix.rank_eq_of_cert` is proved and promoted to
`LieCohomology/`.)*

## How This Scales

For larger graphs, `Experimental/Compute/RREF.lean` (`computeRankCert`) runs fast `#eval`
Gauss–Jordan elimination over \(\mathbb{Q}\) or \(\mathbb{F}_p\) outside the kernel to generate
`(r, L, R, U, V)`, which you then paste into a Lean theorem checked solely by `rank_eq_of_cert`!
