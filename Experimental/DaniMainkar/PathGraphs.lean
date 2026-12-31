/-
Copyright (c) 2026 LieCohomology Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LieCohomology.DaniMainkar.Essential
public import LieCohomology.DaniMainkar.ExactSeqs
public import LieCohomology.DaniMainkar.Examples
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Nat.Fib.Basic

/-!
# Poincaré polynomials of Dani–Mainkar nilmanifolds for path graphs

Formalization scaffold for Aldi, Bevins, Chatzitheodoridis, Da Silva, Frias, and Mejía Gómez,
*Poincaré polynomials of nilmanifolds associated with path graphs* (`arXiv:2611.17014v2`, 2026).

Includes computable definitions of the coupled 4-tuple recursion `(p, q, r, t)` (Thm. 3.10),
the essential and total Poincaré polynomial recursions (Lemmas 4.2 & 5.3), and the explicit
`Θ_ℓ` and `Ψ_ℓ` polynomial formulas (Thms. 4.3 & 5.4), ready for `#eval` verification against
Tables 1–6 of the paper.
-/

@[expose] public section

universe u

namespace DaniMainkar

section Computable

/-- Coupled 4-tuple recurrence `(p_{n,k}, q_{n,k}, r_{n,k}, t_{n,k})` from `arXiv:2611.17014v2`,
Theorem 3.10 (Tables 1–4). Terminates structurally on `n`. -/
def pathPQRT : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 0, _ => (0, 0, 0, 0)
  | _, 0 => (0, 0, 0, 0)
  | 1, 1 => (1, 0, 0, 0)
  | 1, _ => (0, 0, 0, 0)
  | 2, 2 => (0, 0, 1, 1)
  | 2, 3 => (0, 1, 0, 0)
  | 2, _ => (0, 0, 0, 0)
  | 3, 2 => (0, 0, 0, 1)
  | _ + 3, 1 => (0, 0, 0, 0)
  | _ + 3, 2 => (0, 0, 0, 0)
  | n + 3, k + 3 =>
    let (p₁₁, q₁₁, r₁₁, t₁₁) := pathPQRT (n + 2) (k + 2)
    let (p₁₂, q₁₂, r₁₂, t₁₂) := pathPQRT (n + 2) (k + 1)
    let (p₂₁, q₂₁, _r₂₁, _t₂₁) := pathPQRT (n + 1) (k + 2)
    let (p₂₂, q₂₂, r₂₂, t₂₂) := pathPQRT (n + 1) (k + 1)
    let p := r₁₁ + t₁₁
    let q := p₁₂ + p₂₂ + q₁₂ + q₂₂ + r₁₂
    let r := r₂₂ + t₁₂ + t₂₂
    let t := p₁₁ + p₂₁ + q₁₁ + q₂₁ + r₁₁
    (p, q, r, t)
termination_by n _ => n

/-- Essential Betti number `β_k(P_n)` computed via Theorem 3.10 of `arXiv:2611.17014v2`. -/
def pathEssBettiRec (n k : ℕ) : ℕ :=
  let (p, q, r, t) := pathPQRT n k
  p + q + r + t

/-- Essential Poincaré polynomial `β(P_n, x)` via Lemma 4.2 of `arXiv:2611.17014v2`. -/
noncomputable def pathEssPolyRec : ℕ → Polynomial ℕ
  | 0 => 1
  | 1 => Polynomial.X
  | 2 => Polynomial.monomial 2 2 + Polynomial.monomial 3 1
  | 3 =>
    Polynomial.monomial 2 1 + Polynomial.monomial 3 4 +
      Polynomial.monomial 4 3 + Polynomial.monomial 5 1
  | n + 4 =>
    Polynomial.X ^ 2 * pathEssPolyRec (n + 3) +
      Polynomial.X ^ 2 * (3 + Polynomial.X) * pathEssPolyRec (n + 2) +
      Polynomial.X ^ 2 * (1 + Polynomial.X) * pathEssPolyRec (n + 1)

/-- Total Poincaré polynomial `b(P_n, x)` via Lemma 5.3 of `arXiv:2611.17014v2`. -/
noncomputable def pathPolyRec : ℕ → Polynomial ℕ
  | 0 => 1
  | 1 => 1 + Polynomial.X
  | 2 => 1 + Polynomial.monomial 1 2 + Polynomial.monomial 2 2 + Polynomial.monomial 3 1
  | n + 3 =>
    (1 + Polynomial.X ^ 2) * pathPolyRec (n + 2) +
      Polynomial.X * (1 + Polynomial.X) ^ 2 * pathPolyRec (n + 1)

/-- Auxiliary polynomial `Θ_ℓ(x)` from `arXiv:2611.17014v2`, Theorem 4.3 (Eq. (21)). -/
noncomputable def thetaPoly (ℓ : ℕ) : Polynomial ℕ :=
  ∑ n ∈ Finset.range (ℓ + 1),
    ∑ m ∈ Finset.range (n + 1),
      ∑ k ∈ Finset.range (m + 1),
        if n + m + k = ℓ then
          Polynomial.C (Nat.choose n m * Nat.choose m k) *
            Polynomial.X ^ (2 * n) * (3 + Polynomial.X) ^ (m - k) * (1 + Polynomial.X) ^ k
        else 0

/-- Auxiliary polynomial `Ψ_ℓ(x)` from `arXiv:2611.17014v2`, Theorem 5.4. -/
noncomputable def psiPoly (ℓ : ℕ) : Polynomial ℕ :=
  ∑ n ∈ Finset.Icc ((ℓ + 1) / 2) ℓ,
    Polynomial.C (Nat.choose n (2 * n - ℓ)) *
      Polynomial.X ^ (ℓ - n) *
      (1 + Polynomial.X ^ 2) ^ (2 * n - ℓ) *
      (1 + Polynomial.X) ^ (2 * (ℓ - n))

end Computable

section Theorems

variable (k : Type) [Field k]

/-- Recursive formula for essential Betti numbers of path graphs (`arXiv:2611.17014v2`,
Thm. 3.10). -/
theorem pathEssBetti_eq_rec (n p : ℕ) (hn : 1 ≤ n) (hp : 1 ≤ p) :
    essentialBetti k (SimpleGraph.pathGraph n) p = pathEssBettiRec n p := by
  -- Hint: decompose `ℋ_n^p` via the Dixmier sequence (`vertexDeletedSplitting`) and track the
  -- four subspaces corresponding to `p_{n,k}`, `q_{n,k}`, `r_{n,k}`, and `t_{n,k}`.
  sorry

/-- Scalar recurrence for essential Betti numbers (`arXiv:2611.17014v2`, Lem. 4.1). -/
theorem pathEssBetti_rec_scalar (n p : ℕ) (hn : 4 ≤ n) (hp : 4 ≤ p) :
    essentialBetti k (SimpleGraph.pathGraph n) p =
      essentialBetti k (SimpleGraph.pathGraph (n - 1)) (p - 2) +
      3 * essentialBetti k (SimpleGraph.pathGraph (n - 2)) (p - 2) +
      essentialBetti k (SimpleGraph.pathGraph (n - 2)) (p - 3) +
      essentialBetti k (SimpleGraph.pathGraph (n - 3)) (p - 2) +
      essentialBetti k (SimpleGraph.pathGraph (n - 3)) (p - 3) := by
  -- Hint: eliminate `p, q, t` in terms of `r` using commuting shift operators on Theorem 3.10.
  sorry

/-- Recurrence for essential Poincaré polynomials of path graphs (`arXiv:2611.17014v2`,
Lem. 4.2). -/
theorem pathEssPoincarePoly_rec (n : ℕ) (hn : 4 ≤ n) :
    essentialPoincarePoly k (SimpleGraph.pathGraph n) =
      Polynomial.X ^ 2 * essentialPoincarePoly k (SimpleGraph.pathGraph (n - 1)) +
      Polynomial.X ^ 2 * (3 + Polynomial.X) *
        essentialPoincarePoly k (SimpleGraph.pathGraph (n - 2)) +
      Polynomial.X ^ 2 * (1 + Polynomial.X) *
        essentialPoincarePoly k (SimpleGraph.pathGraph (n - 3)) := by
  -- Hint: sum `pathEssBetti_rec_scalar` over `p` with weight `X^p`.
  sorry

/-- Explicit formula for essential Poincaré polynomials of path graphs (`arXiv:2611.17014v2`,
Thm. 4.3, Eq. (22)). -/
theorem pathEssPoincarePoly_explicit (n : ℕ) (hn : 3 ≤ n) :
    essentialPoincarePoly k (SimpleGraph.pathGraph (n + 1)) =
      Polynomial.X * thetaPoly n +
      2 * Polynomial.X ^ 2 * thetaPoly (n - 1) +
      Polynomial.X ^ 2 * (1 + Polynomial.X) * thetaPoly (n - 2) := by
  -- Hint: extract the coefficient of `t^n` from the rational generating function
  -- `(x + 2 x^2 t + x^2 (1 + x) t^2) / (1 - x^2 t - x^2 (3 + x) t^2 - x^2 (1 + x) t^3)`.
  sorry

/-- Convolution recurrence relating `b(P_n, x)` and `β(P_m, x)` (`arXiv:2611.17014v2`,
Lem. 5.2). -/
theorem pathPoincarePoly_convolution (n : ℕ) (hn : 2 ≤ n) :
    poincarePoly k (SimpleGraph.pathGraph n) =
      essentialPoincarePoly k (SimpleGraph.pathGraph n) +
      ∑ j ∈ Finset.Icc 1 n,
        essentialPoincarePoly k (SimpleGraph.pathGraph (n - j)) *
          poincarePoly k (SimpleGraph.pathGraph (j - 1)) := by
  -- Hint: partition induced subgraphs of `P_n` by whether they contain vertex `n` and, if so, by
  -- the maximal connected component `{j + 1, ..., n}` containing `n`.
  sorry

/-- Recurrence for total Poincaré polynomials of path graphs (`arXiv:2611.17014v2`,
Lem. 5.3). -/
theorem pathPoincarePoly_rec (n : ℕ) (hn : 1 ≤ n) :
    poincarePoly k (SimpleGraph.pathGraph (n + 2)) =
      (1 + Polynomial.X ^ 2) * poincarePoly k (SimpleGraph.pathGraph (n + 1)) +
      Polynomial.X * (1 + Polynomial.X) ^ 2 * poincarePoly k (SimpleGraph.pathGraph n) := by
  -- Hint: combine `pathPoincarePoly_convolution` with `pathEssPoincarePoly_rec`; the trailing
  -- `γ₁` and `γ₂` terms cancel identically from `β₁, β₂, β₃`.
  sorry

/-- Explicit formula for total Poincaré polynomials of path graphs (`arXiv:2611.17014v2`,
Thm. 5.4). -/
theorem pathPoincarePoly_explicit (n : ℕ) (hn : 1 ≤ n) :
    poincarePoly k (SimpleGraph.pathGraph (n + 1)) =
      (1 + Polynomial.X) * (psiPoly n + Polynomial.X * psiPoly (n - 1)) := by
  -- Hint: expand the generating function
  -- `(1 + x)(1 + x t) / (1 - (1 + x^2) t - x (1 + x)^2 t^2)` using `psiPoly`.
  sorry

/-- Strict unimodality of the Betti numbers of `N(P_n)` (`arXiv:2611.17014v2`, Prop. 5.6):
`b_{p-1}(P_n) < b_p(P_n)` for `1 ≤ p ≤ n - 1`. -/
theorem pathBetti_unimodal (n p : ℕ) (hp₁ : 1 ≤ p) (hp₂ : p ≤ n - 1) :
    bettiNumber k (SimpleGraph.pathGraph n) (p - 1) <
      bettiNumber k (SimpleGraph.pathGraph n) p := by
  -- Hint: strong induction on `n` using the positive recurrence for `Δ_{n,k} = b_{n,k} - b_{n,k-1}`
  -- deduced from `pathPoincarePoly_rec`, with base cases `n ≤ 5` and `k ≤ 3`.
  sorry

/-- Exact total cohomology dimension of `N(P_n)` (`arXiv:2611.17014v2`, Thm. 6.1):
`b(P_n, 1) = 2^{n-1} * F_{n+2}`, where `F_0 = 0, F_1 = 1` (`Nat.fib`). -/
theorem pathTotalBetti_eq_fib (n : ℕ) (hn : 1 ≤ n) :
    (poincarePoly k (SimpleGraph.pathGraph n)).eval 1 = 2 ^ (n - 1) * Nat.fib (n + 2) := by
  -- Hint: evaluate `pathPoincarePoly_rec` at `X = 1` to get `t_{n+2} = 2 t_{n+1} + 4 t_n`, and
  -- verify `2^{n-1} * Nat.fib (n + 2)` satisfies the same recurrence and initial values `2, 6`.
  sorry

/-- Sharp diameter lower bound on total cohomology (`arXiv:2611.17014v2`, Cor. 6.3):
for every finite simple graph `G` with finite diameter,
`b(G, 1) ≥ 2^{diam G} * F_{diam G + 3}`. -/
theorem totalBetti_ge_diam_fib {V : Type} [Fintype V] [LinearOrder V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hd : G.Connected) :
    2 ^ G.diam * Nat.fib (G.diam + 3) ≤ (poincarePoly k G).eval 1 := by
  -- Hint: realize a shortest path of length `G.diam` as an induced copy of
  -- `SimpleGraph.pathGraph (G.diam + 1)`, then combine `bettiNumber_mono_of_induce` with
  -- `pathTotalBetti_eq_fib`.
  sorry

end Theorems

end DaniMainkar
