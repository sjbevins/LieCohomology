# Worked Example — Dixmier & Gysin on P₃

> Exported from [`monograph/examples/worked-dixmier-p3.md`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/monograph/examples/worked-dixmier-p3.md)  
> Online: [https://sjbevins.github.io/LieCohomology/examples/worked-dixmier-p3/](https://sjbevins.github.io/LieCohomology/examples/worked-dixmier-p3/)  
> Lean `v4.38.0-rc2` · Mathlib `7faef73f` · 109 modules · 2,908 declarations · 0 `sorry`

The path graph $P_3$ (equivalently the star $S_2$) has vertices $\{1, 2, 3\}$ and edges $\{1, 2\}, \{2, 3\}$. Its Dani–Mainkar algebra $\mathcal{L}(P_3)$ has dimension **5** with ordered basis $x_1, x_2, x_3$ (weight 1) and $x_{1,2}, x_{2,3}$ (weight 2), and brackets $[x_1, x_2] = x_{1,2}$, $[x_2, x_3] = x_{2,3}$.

[Open $P_3$ in Interactive Explorer →](https://sjbevins.github.io/LieCohomology/examples/explorer/?preset=P3)

## 1. Complete Bigraded Cohomology Table of P₃

| $p \setminus w$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | $b_p(P_3)$ | $\beta_p(P_3)$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **0** | **1** | · | · | · | · | · | · | · | 1 | 0 |
| **1** | · | **3** | · | · | · | · | · | · | 3 | 0 |
| **2** | · | · | **1** | **5** | · | · | · | · | 6 | 1 |
| **3** | · | · | · | · | **5** | **1** | · | · | 6 | 4 |
| **4** | · | · | · | · | · | · | **3** | · | 3 | 3 |
| **5** | · | · | · | · | · | · | · | **1** | 1 | 1 |

- $b(P_3, x) = 1 + 3x + 6x^2 + 6x^3 + 3x^4 + x^5$ (total **20** $= 2^2 F_5$).
- $\beta(P_3, x) = x^2 + 4x^3 + 3x^4 + x^5$ (`pathEssBettiRec 3` gives `[0, 1, 4, 3, 1]`).
- $H^{2,2}(P_3) = \mathbb{Q} \cdot [x_1^* x_3^*]$ comes from the **non-edge** $\{1, 3\}$.

## 2. All Nonzero Weight-Block Differential Matrices (Q-convention)

Every matrix below has entries in $\{-1, 0, 1\}$ (Lean's `ceDiffMatrix` gives $-Q$):

- **Weight $w = 2$:** $Q_{1,2} : \operatorname{span}(x_{1,2}^*, x_{2,3}^*) \to \operatorname{span}(x_1^* x_2^*, x_1^* x_3^*, x_2^* x_3^*)$:

$$
Q_{1,2} = \begin{pmatrix} 1 & 0 \\ 0 & 0 \\ 0 & 1 \end{pmatrix}, \qquad \operatorname{rank} = 2.
$$

Hence $H^{1,2} = 0$ and $\dim H^{2,2} = 3 - 2 = 1$ (spanned by $[x_1^* x_3^*]$).

- **Weight $w = 3$:** $Q_{2,3} : C^{2,3} \to \operatorname{span}(x_1^* x_2^* x_3^*)$:

$$
Q_{2,3} = \begin{pmatrix} 0 & -1 & 0 & 0 & -1 & 0 \end{pmatrix}, \qquad \operatorname{rank} = 1.
$$

Hence $\dim H^{2,3} = 6 - 1 = 5$ and $H^{3,3} = 0$. The non-trivial cocycle $x_1^* x_{2,3}^* + x_{1,2}^* x_3^*$ lies in $\ker Q_{2,3}$.

- **Weight $w = 4$:** $Q_{2,4} : \operatorname{span}(x_{1,2}^* x_{2,3}^*) \to C^{3,4}$ (6-dim), sending $x_{1,2}^* x_{2,3}^* \mapsto x_1^* x_2^* x_{2,3}^* - x_2^* x_3^* x_{1,2}^*$: rank $1$, giving $\dim H^{3,4} = 5$.

- **Weight $w = 5$:** $Q_{3,5} : \operatorname{span}(x_1^* x_{1,2}^* x_{2,3}^*, x_2^* x_{1,2}^* x_{2,3}^*, x_3^* x_{1,2}^* x_{2,3}^*) \to \operatorname{span}(x_1^* x_2^* x_3^* x_{1,2}^*, x_1^* x_2^* x_3^* x_{2,3}^*)$:

$$
Q_{3,5} = \begin{pmatrix} 1 & 0 & 0 \\ 0 & 0 & -1 \end{pmatrix}, \qquad \operatorname{rank} = 2.
$$

Hence $\dim H^{3,5} = 1$ (spanned by $[x_2^* x_{1,2}^* x_{2,3}^*]$) and $H^{4,5} = 0$.

See [Kernel Rank Certificates](https://sjbevins.github.io/LieCohomology/examples/rank-certificates/) for Lean 4 certificate proofs for $Q_{1,2}$ and $Q_{3,5}$.

## 3. Dixmier Exact Sequence (Peeling Vertex 3)

> *Interactive component `ExactSequenceDiagram` — explore live at [https://sjbevins.github.io/LieCohomology/examples/worked-dixmier-p3/](https://sjbevins.github.io/LieCohomology/examples/worked-dixmier-p3/).*

Let $I = \operatorname{span}(x_1, x_2, x_{1,2}, x_{2,3})$ be `vertexDeletedIdeal R (pathGraph 3) 2`, with $X = x_3$. Then $I \cong \mathcal{L}(P_2) \oplus \mathbb{Q} x_{2,3}$ and $\mathcal{D}^\bullet \cong \mathcal{C}^\bullet(P_2) \oplus x_{2,3}^* \mathcal{C}^\bullet(P_2)$ with differential $D(\theta + x_{2,3}^*\omega) = Q(\theta) - x_{2,3}^* Q(\omega)$.

The Dixmier connecting map is $\delta(\theta + x_{2,3}^*\omega) = x_2^* \omega$. Because $x_2^* x_1^* = Q(-x_{1,2}^*)$ is exact, $[x_1^*] \in \kappa_2^1 = \ker(x_2^* \cdot : H^1(P_2) \to H^2(P_2))$, producing the first **triple Massey product** class:

$$
C_3(A_1([1])) = C_3([x_1^*]) = [x_3^* x_{1,2}^* + x_{2,3}^* x_1^*] \in \mathcal{H}^{2,3}(P_3).
$$

Every class in $\mathcal{H}^\bullet(P_3)$ is accounted for:

- $\mathcal{H}_3^2 = \operatorname{span}(C_3 A_1([1]))$ (dim 1)
- $\mathcal{H}_3^3$ (dim 4):

  $$
  \mathcal{H}_3^3 = \operatorname{span}\bigl(A_3 B_2([1]),\; A_3 C_2 A_1([1]),\; B_3 A_1([1]),\; C_3 B_2([1])\bigr)
  $$

- $\mathcal{H}_3^4$ (dim 3):

  $$
  \mathcal{H}_3^4 = \operatorname{span}\bigl(A_3 B_2 A_1([1]),\; B_3 B_2([1]),\; B_3 C_2 A_1([1])\bigr)
  $$

- $\mathcal{H}_3^5 = \operatorname{span}(B_3 B_2 A_1([1]))$ (dim 1)

## 4. Gysin Exact Sequence (Deleting Edge {2, 3})

> *Interactive component `ExactSequenceDiagram` — explore live at [https://sjbevins.github.io/LieCohomology/examples/worked-dixmier-p3/](https://sjbevins.github.io/LieCohomology/examples/worked-dixmier-p3/).*

Quotienting by $I = \mathbb{Q} x_{2,3}$ gives $\mathcal{L}(P_3)/\langle x_{2,3} \rangle \cong \mathcal{L}(P_2 + K_1)$, which has Betti numbers $(1, 3, 4, 3, 1)$ and extension 2-cocycle $\omega = x_2^* x_3^*$:

$$
\cdots \to H^{p-2}(P_2 + K_1) \xrightarrow{-\smile [x_2^* x_3^*]} H^p(P_2 + K_1) \xrightarrow{\pi^*} H^p(P_3) \xrightarrow{\iota_{x_{2,3}}} H^{p-1}(P_2 + K_1) \to \cdots
$$

In degree $p = 2$:
- $H^0 \to H^2$ has rank **1**, leaving $\operatorname{coker} = 4 - 1 = 3$.
- $H^1 \to H^3$ kills $[x_2^*], [x_3^*]$ and maps $[x_1^*] \mapsto [x_1^* x_2^* x_3^*] = Q(x_{1,2}^* x_3^*) = 0$, leaving $\ker = 3$.
- Hence $b_2(P_3) = 3 + 3 = \mathbf{6}$.
