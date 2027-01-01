# Worked Example — Heisenberg P₂

> Exported from [`monograph/examples/worked-heisenberg-p2.md`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/monograph/examples/worked-heisenberg-p2.md)  
> Online: [https://sjbevins.github.io/LieCohomology/examples/worked-heisenberg-p2/](https://sjbevins.github.io/LieCohomology/examples/worked-heisenberg-p2/)  
> Lean `v4.38.0-rc2` · Mathlib `7faef73f` · 109 modules · 2,908 declarations · 0 `sorry`

The path graph $P_2$ has 2 vertices and 1 edge: $V = \{1, 2\}$, $E = \{\{1, 2\}\}$. Its Dani–Mainkar Lie algebra $\mathcal{L}(P_2)$ is the **3-dimensional Heisenberg Lie algebra** $\mathfrak{h}_3$.

[Open $P_2$ in Interactive Explorer →](https://sjbevins.github.io/LieCohomology/examples/explorer/?preset=P2)

## 1. Lie Algebra Structure

Basis (ordered as `Lex (V ⊕ OrderedEdge G)`): $x_1, x_2$ (weight 1) and $x_{1,2}$ (weight 2). The only nonzero bracket (up to skew-symmetry) is

$$
[x_1, x_2] = x_{1,2}.
$$

## 2. Chevalley–Eilenberg Differential (`d = -Q`)

| Degree $p$ | Weight $w$ | Basis | $Q(\alpha)$ | $d(\alpha) = -Q(\alpha)$ |
|---:|---:|---|---|---|
| 0 | 0 | $1$ | $0$ | $0$ |
| 1 | 1 | $x_1^*,\; x_2^*$ | $0,\; 0$ | $0,\; 0$ |
| 1 | 2 | $x_{1,2}^*$ | $x_1^* x_2^*$ | $-x_1^* x_2^*$ |
| 2 | 2 | $x_1^* x_2^*$ | $0$ | $0$ |
| 2 | 3 | $x_1^* x_{1,2}^*,\; x_2^* x_{1,2}^*$ | $0,\; 0$ | $0,\; 0$ |
| 3 | 4 | $x_1^* x_2^* x_{1,2}^*$ | $0$ | $0$ |

The only nonzero differential block is the $1 \times 1$ matrix $D_{1,2} = (-1) : C^{1,2} \to C^{2,2}$, killing $x_{1,2}^*$ and rendering $x_1^* x_2^*$ exact.

## 3. Cohomology Basis & Bigraded Table

| $p \setminus w$ | 0 | 1 | 2 | 3 | 4 | $b_p(P_2)$ | $\beta_p(P_2)$ | Representatives |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **0** | **1** | · | · | · | · | 1 | 0 | $1$ (support $\varnothing$) |
| **1** | · | **2** | · | · | · | 2 | 0 | $x_1^*$ ($\{1\}$), $x_2^*$ ($\{2\}$) |
| **2** | · | · | · | **2** | · | 2 | 2 | $x_1^* x_{1,2}^*,\; x_2^* x_{1,2}^*$ (support $\{1,2\}$) |
| **3** | · | · | · | · | **1** | 1 | 1 | $x_1^* x_2^* x_{1,2}^*$ (support $\{1,2\}$) |

- **Poincaré polynomial:** $b(P_2, x) = 1 + 2x + 2x^2 + x^3$ (total $6 = 2^1 F_4$).
- **Essential Poincaré polynomial:** $\beta(P_2, x) = 2x^2 + x^3$.
- **Induced-subgraph check (ABGGLP Thm. 20):**

$$
b(P_2, x) = \underbrace{1}_{\varnothing} + \underbrace{2x}_{\{1\},\,\{2\}} + \underbrace{2x^2 + x^3}_{\{1, 2\}} = 1 + 2x + 2x^2 + x^3.
$$

- **Euler characteristics:** $b(P_2, -1) = 1 - 2 + 2 - 1 = 0$; $\beta(P_2, -1) = 2 - 1 = 1 = (-1)^2$.
- **Symplectic?** No — $\dim \mathcal{L}(P_2) = 3$ is odd.

## 4. Check Against `pathPQRT` & Lean

> *Interactive component `ExactSequenceDiagram` — explore live at [https://sjbevins.github.io/LieCohomology/examples/worked-heisenberg-p2/](https://sjbevins.github.io/LieCohomology/examples/worked-heisenberg-p2/).*

In `LieCohomology/DaniMainkar/PathGraphs/Defs.lean` (re-exported by `PathGraphs.lean`):

- `pathPQRT 2 2 = (0, 0, 1, 1)` $\implies \beta_2(P_2) = 2$.
- `pathPQRT 2 3 = (0, 1, 0, 0)` $\implies \beta_3(P_2) = 1$.
- In `LieCohomology/DaniMainkar/Examples.lean`: `DaniMainkar.pathGraphAlg ℚ 2`.
