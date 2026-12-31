# Companion Guide: Path Graphs (`arXiv:2611.17014v2`)

This page is a structured navigation guide to **Aldi, Bevins, Chatzitheodoridis, Da Silva, Frias,
and Mejía Gómez**, *Poincaré polynomials of nilmanifolds associated with path graphs*,
[`arXiv:2611.17014v2`](https://arxiv.org/abs/2611.17014) (updated Dec 5, 2026), and its verified
Lean 4 formalization in `LieCohomology/DaniMainkar/PathGraphs.lean` (backed by 12 submodules under
`PathGraphs/`: `Defs`, `Exterior`, `Diff`, `TopSplit`, `Bridge`, `Operators`, `EssDixmier`,
`OperatorRelations`, `OpDInjective`, `EssRecursion`, `EssPoly`, and `TotalPoly`). All formalized
theorems hold over an arbitrary `[Field k]` (no `[CharZero k]` hypothesis required).

## 1. Strategy Overview

Direct computation of \(H^\bullet(\mathcal{N}(P_n))\) scales exponentially because
\(\dim \mathcal{C}^\bullet(P_n) = 2^{2n - 1}\). Instead, the paper exploits two facts:

1. Every induced subgraph of a path graph \(P_n\) is a **disjoint union of smaller paths**.
2. By ABGGLP (2025) Thm. 20, \(b(P_n, x)\) is completely determined by the essential Poincaré
   polynomials \(\beta(P_m, x)\) (\(m \le n\)) via disjoint-union multiplicativity
   \(\beta(G_1 + G_2, x) = \beta(G_1, x)\beta(G_2, x)\).

So the problem reduces to computing \(\beta_k(P_n)\) recursively by peeling vertex \(n\) off \(P_n\)
using the Dixmier exact sequence.

## 2. Cohomology Operators (§2.3)

With \(H_n^k := H^k(P_n)\) and \(H_0^\bullet := \operatorname{span}([1])\):

| Operator | Signature | Formula | Role |
|---|---|---|---|
| \(I_n\) | \(H_{n-1}^\bullet \to H_n^\bullet\) | \([\omega] \mapsto [\omega]\) | Inclusion (monic) |
| \(A_n\) | \(H_{n-1}^\bullet \to H_n^{\bullet+1}\) | \([\omega] \mapsto [x_n^* \omega]\) | Wedge with new vertex (`A_n A_{n-1} = 0`) |
| \(B_n\) | \(H_{n-1}^\bullet \to H_n^{\bullet+2}\) | \([\omega] \mapsto [x_n^* x_{n-1,n}^* \omega]\) | Wedge with new vertex & edge (monic) |
| \(D_n\) | \(H_{n-1}^\bullet \to H_n^{\bullet+2}\) | \([\omega] \mapsto [x_{n-1,n}^* x_{n-1}^* \omega]\) | Auxiliary (`A_{n+1} B_n = D_{n+1} I_n A_n`) |
| \(C_n\) | \(\kappa_{n-1} \to H_n^{\bullet+1}\) | \([\omega] \mapsto [x_n^* \eta + x_{n-1,n}^* \omega]\) | **Triple Massey product** \(\langle x_n^*, x_{n-1}^*, \omega \rangle\) where \(x_{n-1}^* \omega = Q(-\eta)\) |

Here \(\kappa_n := \ker(x_n^* \cdot : H_n^\bullet \to H_n^\bullet)\), \(\mathcal{K}_n^k := \mathcal{H}_n^k \cap \kappa_n^k\), and \(\widetilde{\mathcal{K}}_n^k := \mathcal{H}_n^k \cap \kappa_{n+1}^k\).

## 3. Dixmier Decompositions (§3)

- **Lemma 3.1 (Total):** For \(n \ge 2\),
  \[
  H_n^k \cong I_n(H_{n-1}^k) \oplus A_n(H_{n-1}^{k-1}) \oplus B_n(H_{n-1}^{k-2}) \oplus C_n(\kappa_{n-1}^{k-1}).
  \]
- **Lemma 3.2 (Essential):** For \(n \ge 2\),
  \[
  \mathcal{H}_n^k \cong A_n(\mathcal{H}_{n-1}^{k-1})
  \oplus B_n\bigl(\mathcal{H}_{n-1}^{k-2} \oplus I_{n-1}(\mathcal{H}_{n-2}^{k-2})\bigr)
  \oplus C_n\bigl(\mathcal{K}_{n-1}^{k-1} \oplus I_{n-1}(\widetilde{\mathcal{K}}_{n-2}^{k-1})\bigr).
  \]

(See [Worked Example — Dixmier on \(P_3\)](../examples/worked-dixmier-p3.md) for every single basis
element worked out explicitly!)

## 4. Coupled 4-Tuple Recursion (Theorem 3.10)

Split \(\beta_k(P_n) = p_{n,k} + q_{n,k} + r_{n,k} + t_{n,k}\), tracking the four subspaces of
Lemma 3.2 according to whether \(B_n\) lands in \(\ker(A_{n+1})\):

\[
\begin{aligned}
p_{n,k} &= r_{n-1,k-1} + t_{n-1,k-1}, \\
q_{n,k} &= p_{n-1,k-2} + p_{n-2,k-2} + q_{n-1,k-2} + q_{n-2,k-2} + r_{n-1,k-2}, \\
r_{n,k} &= r_{n-2,k-2} + t_{n-1,k-2} + t_{n-2,k-2}, \\
t_{n,k} &= p_{n-1,k-1} + p_{n-2,k-1} + q_{n-1,k-1} + q_{n-2,k-1} + r_{n-1,k-1}
\end{aligned}
\]
for \(n, k \ge 3\), with initial values \(p_{1,1} = 1\), \(r_{2,2} = 1\), \(t_{2,2} = 1\),
\(t_{3,2} = 1\), \(q_{2,3} = 1\) (all other boundary entries \(0\)).

### Verified Table of Essential Betti Numbers \(\beta_k(P_n)\) (Paper Table 5)

| \(n \setminus k\) | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **1** | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| **2** | 0 | 2 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| **3** | 0 | 1 | 4 | 3 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| **4** | 0 | 0 | 1 | 8 | 9 | 4 | 1 | 0 | 0 | 0 | 0 |
| **5** | 0 | 0 | 0 | 5 | 17 | 22 | 15 | 5 | 1 | 0 | 0 |
| **6** | 0 | 0 | 0 | 1 | 8 | 37 | 56 | 44 | 22 | 6 | 1 |

**Lean:** `DaniMainkar.pathPQRT` and `DaniMainkar.pathEssBettiRec` are fully computable in
`LieCohomology/DaniMainkar/PathGraphs/Defs.lean` (re-exported by `PathGraphs.lean`) and match
every entry of Table 5! Theorem 3.10 is proved in `EssRecursion.lean` as
`DaniMainkar.pathEssBetti_eq_rec`.

## 5. Essential & Total Poincaré Polynomials (§4–§5)

- **Lemma 4.2 (Essential recursion, \(n \ge 4\)):**
  \[
  \beta_n(x) = x^2 \beta_{n-1}(x) + x^2(3 + x)\beta_{n-2}(x) + x^2(1 + x)\beta_{n-3}(x).
  \]
- **Theorem 4.3 (Essential generating function & explicit form):**
  \[
  \sum_{n=0}^\infty \beta_{n+1}(x) t^n = \frac{x + 2x^2 t + x^2(1+x)t^2}{1 - x^2 t - x^2(3+x)t^2 - x^2(1+x)t^3},
  \]
  and \(\beta_{n+1}(x) = x \Theta_n(x) + 2x^2 \Theta_{n-1}(x) + x^2(1+x)\Theta_{n-2}(x)\).
- **Corollary 4.4 (Order of vanishing):**
  \(\beta_{3r+1}(x) = x^{2r+1} + \cdots\), \(\beta_{3r+2}(x) = (3r+2)x^{2r+2} + \cdots\),
  \(\beta_{3r+3}(x) = x^{2r+2} + \cdots\).
- **Lemma 5.3 (Total recursion, \(n \ge 1\)):**
  \[
  b_{n+2}(x) = (1 + x^2) b_{n+1}(x) + x(1 + x)^2 b_n(x).
  \]
- **Theorem 5.4 (Total generating function & explicit form):**
  \[
  \sum_{n=0}^\infty b_{n+1}(x) t^n = \frac{(1+x)(1+xt)}{1 - (1+x^2)t - x(1+x)^2 t^2},
  \qquad b_{n+1}(x) = (1+x)\bigl(\Psi_n(x) + x\Psi_{n-1}(x)\bigr).
  \]
- **Theorem 5.5 (Binet-style algebraic formula):** With \(\delta(x) = \sqrt{(1+x)^4 + 4x^2}\) and
  \(\psi_\pm(x) = \tfrac{1}{2}(1 + x^2 \pm \delta(x))\),
  \[
  b_n(x) = \frac{1+x}{\delta(x)}\Bigl(\bigl(\psi_+(x)^n - \psi_-(x)^n\bigr) + x\bigl(\psi_+(x)^{n-1} - \psi_-(x)^{n-1}\bigr)\Bigr).
  \]
- **Proposition 5.6 (Strict unimodality):** \(b_{n, p-1} < b_{n, p}\) for \(1 \le p \le n - 1\).

## 6. Exact Total Cohomology, Diameter Bound, & Asymptotics (§6)

- **Theorem 6.1:** \(b(P_n, 1) = 2^{n-1} F_{n+2} \sim \frac{5 + 3\sqrt{5}}{20}(1 + \sqrt{5})^n\)
  (where \(F_0 = 0, F_1 = 1\)).
- **Remark 6.2:** Strictly beats Tirao's lower bound \(2^{n - 1 + \lfloor (n+1)/2 \rfloor}\) by an
  exponential factor \(\bigl(\frac{1 + \sqrt{5}}{2^{3/2}}\bigr)^n \approx 1.14^n\).
- **Corollary 6.3:** For every finite simple graph \(G\),
  \[
  \dim H^\bullet(\mathcal{N}(G)) \ge 2^{\operatorname{diam}(G)} F_{\operatorname{diam}(G) + 3}.
  \]
- **Theorem 6.4 (Saddle-point asymptotics):** For any fixed \(k \ge 0\), as \(n \to \infty\),
  \[
  b_{n+k}(P_n) \sim \sqrt{\frac{5 + 3\sqrt{5}}{40\pi n}} (1 + \sqrt{5})^n.
  \]
