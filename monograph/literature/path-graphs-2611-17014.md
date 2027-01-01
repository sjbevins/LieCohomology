---
title: Path Graphs (arXiv:2611.17014v2)
description: Complete companion guide to the verified Lean 4 formalization of path-graph Poincaré polynomials over any field k.
---

This page is a structured companion to **Aldi, Bevins, Chatzitheodoridis, Da Silva, Frias, and Mejía Gómez**, *Poincaré polynomials of nilmanifolds associated with path graphs*, [`arXiv:2611.17014v2`](https://arxiv.org/abs/2611.17014), and its **verified Lean 4 formalization** in `LieCohomology/DaniMainkar/PathGraphs.lean` (15 submodules: `Defs`, `Exterior`, `Diff`, `TopSplit`, `Bridge`, `Operators`, `EssDixmier`, `OperatorRelations`, `OpDInjective`, `EssRecursion`, `EssPoly`, `TotalPoly`, `Arocha`, `Asymptotics`, and `SaddlePoint`).

All **17 formalized theorems** below (100% of `arXiv:2611.17014v2`, including Phase 1's Cor. 4.4, Prop. 5.1/Arocha, rational generating functions, Thm. 5.5, Thm. 6.1 asymptotic, Rem. 6.2, and Phase 5's Thm. 6.4 saddle-point asymptotics) compile with **zero `sorry`**, **standard axioms only**, and hold over an **arbitrary field `k`** (no `[CharZero k]` hypothesis required).

## 1. Strategy Overview

Direct computation of $H^\bullet(\mathcal{N}(P_n))$ scales exponentially because $\dim \mathcal{C}^\bullet(P_n) = 2^{2n - 1}$. Instead, the paper exploits two facts:

1. Every induced subgraph of $P_n$ is a **disjoint union of smaller paths**.
2. By ABGGLP (2025) Thm. 20, $b(P_n, x)$ is completely determined by $\beta(P_m, x)$ ($m \le n$) via $\beta(G_1 + G_2, x) = \beta(G_1, x)\beta(G_2, x)$.

## 2. Cohomology Operators (§2.3)

With $H_n^k := H^k(P_n)$ and $H_0^\bullet := \operatorname{span}([1])$:

| Operator | Signature | Formula | Role |
|---|---|---|---|
| $I_n$ | $H_{n-1}^\bullet \to H_n^\bullet$ | $[\omega] \mapsto [\omega]$ | Inclusion (monic) |
| $A_n$ | $H_{n-1}^\bullet \to H_n^{\bullet+1}$ | $[\omega] \mapsto [x_n^* \omega]$ | Wedge with new vertex ($A_n A_{n-1} = 0$) |
| $B_n$ | $H_{n-1}^\bullet \to H_n^{\bullet+2}$ | $[\omega] \mapsto [x_n^* x_{n-1,n}^* \omega]$ | Wedge with new vertex & edge (monic) |
| $D_n$ | $H_{n-1}^\bullet \to H_n^{\bullet+2}$ | $[\omega] \mapsto [x_{n-1,n}^* x_{n-1}^* \omega]$ | Auxiliary ($A_{n+1} B_n = D_{n+1} I_n A_n$) |
| $C_n$ | $\kappa_{n-1} \to H_n^{\bullet+1}$ | $[\omega] \mapsto [x_n^* \eta + x_{n-1,n}^* \omega]$ | **Triple Massey product** $\langle x_n^*, x_{n-1}^*, \omega \rangle$ |

## 3. Essential Betti Recursion (§3)

:::theorem{id="pg-thm310" kind="Theorem" title="Coupled (p, q, r, t) Essential Recursion" citation="Thm. 3.10" status="verified" hypothesis="any Field k" leanDecl="pathPQRT, pathEssBettiRec, pathEssBetti_eq_rec" leanFile="DaniMainkar/PathGraphs/EssRecursion.lean"}
For all $n \ge 1$ and $k \ge 1$, $\beta_k(P_n) = p_{n,k} + q_{n,k} + r_{n,k} + t_{n,k}$, where for $n, k \ge 3$:

$$
\begin{aligned}
p_{n,k} &= r_{n-1,k-1} + t_{n-1,k-1}, \\
q_{n,k} &= p_{n-1,k-2} + p_{n-2,k-2} + q_{n-1,k-2} + q_{n-2,k-2} + r_{n-1,k-2}, \\
r_{n,k} &= r_{n-2,k-2} + t_{n-1,k-2} + t_{n-2,k-2}, \\
t_{n,k} &= p_{n-1,k-1} + p_{n-2,k-1} + q_{n-1,k-1} + q_{n-2,k-1} + r_{n-1,k-1}
\end{aligned}
$$

with initial values $p_{1,1} = 1$, $r_{2,2} = 1$, $t_{2,2} = 1$, $t_{3,2} = 1$, $q_{2,3} = 1$.
:::

### Verified Table of Essential Betti Numbers βₖ(Pₙ) (Table 5)

| $n \setminus k$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **1** | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| **2** | 0 | 2 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| **3** | 0 | 1 | 4 | 3 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| **4** | 0 | 0 | 1 | 8 | 9 | 4 | 1 | 0 | 0 | 0 | 0 |
| **5** | 0 | 0 | 0 | 5 | 17 | 22 | 15 | 5 | 1 | 0 | 0 |
| **6** | 0 | 0 | 0 | 1 | 8 | 37 | 56 | 44 | 22 | 6 | 1 |

## 4. Essential & Total Poincaré Polynomials (§4–§5)

:::theorem{kind="Lemma" title="Scalar & Polynomial Essential Recursions" citation="Lem. 4.1 & Lem. 4.2" status="verified" hypothesis="any Field k" leanDecl="pathEssBetti_rec_scalar, pathEssPolyRec, pathEssPoincarePoly_rec" leanFile="DaniMainkar/PathGraphs/EssPoly.lean"}
For $n \ge 4$:

$$
\beta_n(x) = x^2 \beta_{n-1}(x) + x^2(3 + x)\beta_{n-2}(x) + x^2(1 + x)\beta_{n-3}(x).
$$
:::

:::theorem{id="pg-thm43" kind="Theorem" title="Explicit Essential Poincaré Polynomial" citation="Thm. 4.3" status="verified" hypothesis="any Field k" leanDecl="thetaPoly, pathEssPoincarePoly_explicit" leanFile="DaniMainkar/PathGraphs/EssPoly.lean"}
For all $n \ge 3$:

$$
\beta_{n+1}(x) = x\Theta_n(x) + 2x^2 \Theta_{n-1}(x) + x^2(1+x)\Theta_{n-2}(x).
$$
:::

:::theorem{kind="Lemma" title="Convolution & Total Polynomial Recursion" citation="Lem. 5.2 & Lem. 5.3" status="verified" hypothesis="any Field k" leanDecl="pathPoincarePoly_convolution, pathPolyRec, pathPoincarePoly_rec" leanFile="DaniMainkar/PathGraphs/TotalPoly.lean"}
For $n \ge 2$, $b_n(x) = \beta_n(x) + \sum_{j=1}^n \beta_{n-j}(x) b_{j-1}(x)$. For $n \ge 1$:

$$
b_{n+2}(x) = (1 + x^2) b_{n+1}(x) + x(1 + x)^2 b_n(x).
$$
:::

:::theorem{id="pg-thm54" kind="Theorem" title="Explicit Total Poincaré Polynomial" citation="Thm. 5.4" status="verified" hypothesis="any Field k" leanDecl="psiPoly, pathPoincarePoly_explicit" leanFile="DaniMainkar/PathGraphs/TotalPoly.lean"}
For all $n \ge 1$:

$$
b_{n+1}(x) = (1 + x)\bigl(\Psi_n(x) + x\Psi_{n-1}(x)\bigr).
$$
:::

:::theorem{id="pg-prop56" kind="Proposition" title="Strict Unimodality" citation="Prop. 5.6" status="verified" hypothesis="any Field k" leanDecl="pathBetti_unimodal" leanFile="DaniMainkar/PathGraphs/TotalPoly.lean"}
For all $n$ and $1 \le p \le n - 1$, $b_{n, p-1} < b_{n, p}$.
:::

## 5. Total Cohomology, Diameter Bound, & Remaining Results (§6)

<!-- widget: PathAsymptoticsChart -->

:::theorem{id="pg-thm61" kind="Theorem" title="Exact Fibonacci Formula" citation="Thm. 6.1" status="verified" hypothesis="any Field k" leanDecl="pathTotalBetti_eq_fib" leanFile="DaniMainkar/PathGraphs/TotalPoly.lean"}
For all $n \ge 1$, $b(P_n, 1) = 2^{n-1} F_{n+2}$ (where $F_0 = 0, F_1 = 1$).
:::

:::theorem{id="pg-cor63" kind="Corollary" title="Sharp Diameter Lower Bound" citation="Cor. 6.3" status="verified" hypothesis="any Field k" leanDecl="totalBetti_ge_diam_fib" leanFile="DaniMainkar/PathGraphs/TotalPoly.lean"}
For every finite connected simple graph $G$,

$$
b(G, 1) \ge 2^{\operatorname{diam}(G)} F_{\operatorname{diam}(G) + 3}.
$$
:::

:::theorem{id="plan-cor44" kind="Corollary" title="Order of Vanishing of Essential Polynomials" citation="Cor. 4.4" status="verified" hypothesis="any Field k" leanDecl="pathEssPoincarePoly_vanishing_order" leanFile="DaniMainkar/PathGraphs/Asymptotics.lean"}
$\beta_{3r+1}(x) = x^{2r+1} + \cdots$, $\beta_{3r+2}(x) = (3r+2)x^{2r+2} + \cdots$, $\beta_{3r+3}(x) = x^{2r+2} + \cdots$.
:::

:::theorem{id="plan-prop51" kind="Proposition" title="Arocha Independent-Set Composition Formula" citation="Prop. 5.1 · Arocha (1984)" status="verified" hypothesis="any Field k" leanDecl="card_indepSet_pathGraph, pathPoincarePoly_eq_sum_runs" leanFile="DaniMainkar/PathGraphs/Arocha.lean"}
The number of $k$-element independent sets of $P_n$ is $s_k(P_n) = \binom{n-k+1}{k}$, and $b_n(x)$ decomposes as the sum over valid path compositions of products of essential polynomials $\beta(P_{n_i}, x)$.
:::

:::theorem{kind="Theorem" title="Rational Generating Functions" citation="Thm. 4.3 (GF) & Thm. 5.4 (GF)" status="verified" hypothesis="any Field k" leanDecl="pathEssPoincarePoly_gf, pathPoincarePoly_gf" leanFile="DaniMainkar/PathGraphs/Asymptotics.lean"}
As formal power series in $k⟦t⟧$:

$$
\sum_{n \ge 1} \beta_n(x) t^n = \frac{xt + (2x^2 + x^3)t^2 - x^3 t^3}{1 - x^2 t - x^2(3+x)t^2 - x^2(1+x)t^3}, \qquad
\sum_{n \ge 0} b_n(x) t^n = \frac{1 + xt}{1 - (1+x^2)t - x(1+x)^2 t^2}.
$$
:::

:::theorem{id="plan-thm55" kind="Theorem" title="Binet-Style Radical Formula" citation="Thm. 5.5" status="verified" hypothesis="any Field k (evaluated in ℝ)" leanDecl="pathPoincarePoly_binet" leanFile="DaniMainkar/PathGraphs/Asymptotics.lean"}
With $\delta(x) = \sqrt{(1+x)^4 + 4x^2}$ and $\psi_\pm(x) = \frac{1}{2}\bigl((1+x^2) \pm \delta(x)\bigr)$:

$$
b_n(x) = \frac{1+x}{\delta(x)}\bigl((\psi_+^n - \psi_-^n) + x(\psi_+^{n-1} - \psi_-^{n-1})\bigr).
$$
:::

:::theorem{kind="Theorem" title="Asymptotic Growth & Tirao Gap" citation="Thm. 6.1 (Asymp.) & Rem. 6.2" status="verified" hypothesis="any Field k (evaluated in ℝ)" leanDecl="pathTotalBetti_asymptotic, one_lt_path_tirao_gap, pathTotalBetti_tirao_ratio_tendsto" leanFile="DaniMainkar/PathGraphs/Asymptotics.lean"}
As $n \to \infty$, $b(P_n, 1) \sim \frac{5 + 3\sqrt{5}}{20}(1 + \sqrt{5})^n$. Compared to Tirao's lower bound $2^{n - 1 + \lfloor (n+1)/2 \rfloor}$, the $n$-th root ratio converges to $\frac{1+\sqrt{5}}{2^{3/2}} \approx 1.14 > 1$, demonstrating an exponential gap.
:::

:::theorem{kind="Theorem" title="Saddle-Point Asymptotics" citation="Thm. 6.4" status="verified" hypothesis="any Field k (real Fourier–Laplace proof)" leanDecl="pathBetti_fourier_integral, pathBetti_saddlePoint_scaled, pathBetti_saddlePoint_asymptotic" leanFile="DaniMainkar/PathGraphs/SaddlePoint.lean"}
For any fixed $k \ge 0$, as $n \to \infty$,

$$
b_{n+k}(P_n) \sim \sqrt{\frac{5 + 3\sqrt{5}}{40\pi n}}\, (1 + \sqrt{5})^n.
$$
:::
