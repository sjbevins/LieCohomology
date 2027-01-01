---
title: Dani–Mainkar & Essential Cohomology
description: Dani–Mainkar (2005), Pouseele–Tirao (2009), Mainkar (2015), Aldi–Bevins (2024), ABGGLP (2025), and AGGHK (2026).
---

This page synthesizes the modern graph-theoretic literature leading directly to [Path Graphs (`arXiv:2611.17014v2`)](/LieCohomology/literature/path-graphs-2611-17014/).

## Dani–Mainkar (2005) & Mainkar (2015)

- **Dani–Mainkar (2005):** Associates to every finite simple graph $G = (V, E)$ the 2-step nilpotent Lie algebra $\mathcal{L}(G)$ spanned by vertices $x_i$ and edges $x_{i,j}$ ($i < j, \{i, j\} \in E$) with $[x_i, x_j] = x_{i,j}$. Formalized in `DaniMainkar/Basic.lean` (`DaniMainkar`, `lowerCentralSeries_two_eq_bot`, `isoEquiv`, `lift`) and `DaniMainkar/Grading.lean`.

:::theorem{id="mainkar-rigidity" kind="Theorem" title="Graph Isomorphism Rigidity" citation="Mainkar 2015; Aldi–Bevins 2024" status="verified" hypothesis="any Field k" leanDecl="iso_iff_lieEquiv" leanFile="DaniMainkar/Literature/Rigidity.lean"}
Two finite simple graphs are isomorphic if and only if their Dani–Mainkar Lie algebras are isomorphic:

$$
G \cong H \iff \mathcal{L}(G) \cong \mathcal{L}(H).
$$

Strengthened from characteristic $0$ to **every field $k$** via the derivation-algebra twin-class block structure (`RigidityDeriv.lean`).
:::

## Pouseele–Tirao (2009) — Symplectic Criterion & b₂(G)

:::theorem{id="symplectic-sdr" kind="Theorem" title="Symplectic Criterion" citation="Pouseele–Tirao 2009; Aldi–Bevins 2024 Thm. 13" status="verified" hypothesis="any Field k" leanDecl="hasSymplecticForm_iff" leanFile="DaniMainkar/Literature/Symplectic.lean"}
$\mathcal{L}(G)$ admits a symplectic form (closed non-degenerate 2-cochain) if and only if $|V(G)| + |E(G)|$ is even and $G$ admits a **system of distinct representatives** selecting one endpoint from each edge. (Equivalence with per-component $|E(C)| \le |V(C)|$ via Hall's theorem is scheduled in Phase 1.)
:::

:::theorem{kind="Theorem" title="Low-Degree Betti Numbers b₀, b₁, b₂" citation="Pouseele–Tirao 2009; ABGGLP 2025 Thm. 26" status="verified" hypothesis="any Field k" leanDecl="bettiNumber_zero, bettiNumber_one, bettiNumber_two" leanFile="DaniMainkar/Literature/LowDegree.lean"}
$$
b_0(G) = 1, \qquad b_1(G) = |V(G)|, \qquad 2b_2(G) + 2t_3(G) = |V|(|V| - 1) + \sum_{v \in V} (\deg v)^2,
$$

where $t_3(G)$ is the number of triangles ($K_3$ cliques) in $G$. Stated in multiplied-by-2 form to remain exact in `ℕ` over every field $k$.
:::

## Aldi–Bevins (2024) — Hypergraphs & 2-Step Nilpotent L∞-Algebras

- **Reference:** *J. Pure Appl. Algebra* **228**(6) (2024), 107593 ([`arXiv:2212.13608`](https://arxiv.org/abs/2212.13608)).
- **Formalized ($N = 2$ graph case):** rigidity (`iso_iff_lieEquiv`), SDR symplectic criterion (`hasSymplecticForm_iff`), $b_0(G) = 1$, $b_1(G) = |V|$, and $b_2(G)$ over any field $k$.
- **Formalized (Wave 9 — general simple hypergraphs):** finite simple hypergraphs (including $1$-edges), 2-step nilpotent $L_\infty$-algebras, Maurer–Cartan complex & Graph Bridge, $L_\infty$-rigidity (Thm. 7), SDR symplectic theorem (Thm. 13) + Example 9, deleted-vertex exact sequence (Lem. 13), finite-dimensionality (Thm. 16), Props. 20/25/27, **corrected Prop. 28 (Erratum #3)**, and Examples 21/22/29. See the full companion page [Hypergraphs & $L_\infty$-Algebras (Aldi–Bevins 2024)](/LieCohomology/literature/hypergraphs-aldi-bevins/).

## ABGGLP (2025) — Essential Cohomology & Induced-Subgraph Decomposition

- **Reference:** M. Aldi, A. Butler, J. Gardiner, D. Grandini, M. Lichtenwalner, K. Pan, *JPAA* **229**(1) (2025), 107838 ([`arXiv:2402.14188`](https://arxiv.org/abs/2402.14188)).

:::theorem{kind="Theorem" title="Induced-Subgraph Decomposition" citation="ABGGLP 2025 Def. 15 & Thm. 20" status="verified" hypothesis="Field k" leanDecl="supportCochain, essentialCohomology, bettiNumber_eq_sum_essential, poincarePoly_eq_sum_essential" leanFile="DaniMainkar/Essential.lean"}
Because the differential preserves vertex support $S \subseteq V(G)$, the complex decomposes as $\mathcal{C}^\bullet(G) = \bigoplus_{S \subseteq V} \mathcal{C}^\bullet(G, S)$, yielding

$$
b_p(G) = \sum_{S \subseteq V(G)} \beta_p(G[S]),
\qquad
b(G, x) = \sum_{S \subseteq V(G)} \beta(G[S], x),
$$

together with disjoint-union multiplicativity $\beta(G_1 + G_2, x) = \beta(G_1, x)\beta(G_2, x)$, monotonicity $b_p(G[S]) \le b_p(G)$, and Euler characteristics $b(G, -1) = 0$ ($V \ne \varnothing$) and $\beta(G, -1) = (-1)^{|V|}$.
:::

:::theorem{id="abgglp-star-diag" kind="Lemma" title="Essential Diagonal of Star Graphs" citation="ABGGLP 2025" status="verified" hypothesis="CharZero k₀" leanDecl="essentialBetti_starGraph_diag" leanFile="DaniMainkar/Literature/StarGraphs.lean"}
For every $n \ge 1$, $\beta_n(S_n) = \binom{n}{\lfloor n/2 \rfloor} - 1$.
:::

:::theorem{id="abgglp-star-all" kind="Theorem" title="Full Essential Betti Numbers of Star Graphs" citation="ABGGLP 2025 §4" status="verified" hypothesis="CharZero k₀" leanDecl="starEssFormula, essentialBetti_starGraph" leanFile="DaniMainkar/Literature/StarEssential.lean"}
Complete closed form for every $\beta_p(S_n)$ across all $n$ and $p$, plus the diagonal specialization $\beta_n(S_n) = \binom{n}{\lfloor n/2 \rfloor} - 1$ (`essentialBetti_starGraph_diag` in `StarGraphs.lean`).
:::

:::theorem{kind="Theorem" title="23-Subgraph Formula for b₃(G) & Exact b₃(Kₙ)" citation="ABGGLP 2025 Thm. 5, Table 1 & Rem. 21" status="verified" hypothesis="CharZero k (vanishing: any Field k)" leanDecl="essentialBetti_three_eq_zero_of_six_le, bettiNumber_three_eq_sum_23, bettiNumber_three_top" leanFile="DaniMainkar/Literature/DegreeThree.lean"}
Over any field $k$, $\beta_3(G) = 0$ for all $|V(G)| \ge 6$. Over any characteristic-zero field, $b_3(G)$ is an exact weighted count of the 23 canonical induced subgraphs with $|V| \le 5$, yielding

$$
b_3(K_n) = \binom{n}{2} + 9\binom{n}{3} + 14\binom{n}{4} + 6\binom{n}{5}.
$$

**Erratum corrected:** ABGGLP (2025) line 911 prints `26` for $\beta_3(K_4)$; kernel-verified Lean certificates establish the exact value **$\beta_3(K_4) = 14$**.
:::

:::theorem{kind="Theorem" title="GGI Solvable Graph Lie Algebras & Cohomology" citation="ABGGLP 2025 Prop. 10 & Thm. (isothm)" status="verified" hypothesis="CharZero k₀" leanDecl="GGISolvable, ggi_isSolvable, ceCohomologyGgiIsoSumGraph, finrank_ceCohomology_ggi" leanFile="DaniMainkar/Literature/GraphSolvableCohomology.lean"}
The Grantcharov–Grantcharov–Iliev solvable extension $\mathcal{L}(G, \Sigma)$ admits an ascending codimension-1 ideal chain (`GraphSolvableChain.lean`), and its Chevalley–Eilenberg cohomology reduces via a Cartan-magic weight-space contracting homotopy to the residual graph plus an abelian torus:

$$
H^n(\mathcal{L}(G, \Sigma), k_0) \cong H^n(\mathcal{L}(\tilde G + |\Sigma| K_1), k_0),
\qquad
\dim H^n = \sum_{i=0}^n b_i(\tilde G)\binom{|\Sigma|}{n - i}.
$$

**Erratum corrected:** ABGGLP eq. (48) prints $\binom{|\Sigma|}{l}$ instead of the Künneth convolution factor $\binom{|\Sigma|}{n - l}$.
:::

## AGGHK (2026a, 2026b) — Independence Polynomials & Lower Bounds

- **References:** M. Aldi, T. Gabrielsen, D. Grandini, J. Harris, K. Kelley, *Ars Combin.* **169** (2026), 3–18; *JPAA* **230**(7) (2026), 108169 ([`arXiv:2504.19836`](https://arxiv.org/abs/2504.19836)).

:::theorem{id="agghk-2026b-base" kind="Theorem" title="Basic Cohomology & Independence Polynomial of 2-Step Algebras" citation="AGGHK 2026b" status="verified" hypothesis="any Field k" leanDecl="basicCohomology, basicBetti, lieIndepPoly, basicBetti_lower_bound_twoStep" leanFile="DaniMainkar/Literature/AGGHKBase.lean"}
Let $H^p_{\mathrm{basic}}(L) \subseteq H^p(L, k)$ be the image of $\Lambda^p(L/[L,L])^*$ under pullback along the abelianization quotient, and set $I(L, x) = \sum_{p=0}^{\dim L} b_p^{\mathrm{basic}}(L)\, x^p$. Then $I(L, 1) \le \sum_p \dim_k H^p(L, k)$, and for every 2-step nilpotent $L$ with $m = \dim(L/[L,L])$ and $z = \dim[L,L]$,

$$
\binom{m}{p} \le b_p^{\mathrm{basic}}(L) + \begin{cases} 0 & p < 2, \\ z \binom{m}{p-2} & p \ge 2. \end{cases}
$$
:::

:::theorem{id="agghk-2026b-graph" kind="Theorem" title="Graph Independence Polynomial Equality" citation="AGGHK 2026b" status="verified" hypothesis="any Field k" leanDecl="basicBetti_daniMainkar_eq_card_indepSet, lieIndepPoly_daniMainkar_eq, graphIndepPoly_eval_one_le_poincarePoly" leanFile="DaniMainkar/Literature/AGGHK.lean"}
For every finite simple graph $G$ and every field $k$, $b_p^{\mathrm{basic}}(\mathcal{L}(G))$ equals the number $s_p(G)$ of independent sets of size $p$ in $G$, so

$$
I(\mathcal{L}(G), x) = I(G, x),
\qquad
I(G, 1) \le b(G, 1).
$$
:::

## Classical Families: Cycles Cₙ and Complete Graphs Kₙ

:::theorem{kind="Theorem" title="Cycles Cₙ — Peeling Squeeze, Low-Degree & Symplectic Structure" citation="Classical Families" status="verified" hypothesis="any Field k" leanDecl="bettiNumber_cycleGraph_ge_pathGraph, bettiNumber_cycleGraph_le_gysin_pathGraph, totalBetti_cycleGraph_bounds, bettiNumber_cycleGraph_two, hasSymplecticForm_cycleGraph" leanFile="DaniMainkar/Literature/ClassicalFamilies.lean"}
Deleting the last vertex of $C_{n+3}$ gives $P_{n+2}$, while deleting the wrap-around edge gives $P_{n+3}$, yielding the Gysin edge-peeling bounds and two-sided Fibonacci squeeze:

$$
b_p(P_{n+2}) \le b_p(C_{n+3}),
\qquad
b_{p+1}(C_{n+3}) \le b_{p+1}(P_{n+3}) + b_p(P_{n+3}),
$$

$$
2^{n+1} F_{n+4} \le b(C_{n+3}, 1) \le 2^{n+3} F_{n+5}.
$$

In addition, $b_0(C_n) = 1$, $b_1(C_n) = n$, $2b_2(C_n) = n(n+3)$ for $n \ge 4$, $\mathcal{L}(C_n)$ is symplectic for all $n \ge 3$, and `poincarePoly_cycleGraph_ess_decomp` isolates $\beta(C_n, x)$ from its forest of proper induced subgraphs.
:::

:::theorem{kind="Theorem" title="Complete Graphs Kₙ (Free 2-Step Nilpotent Lie Algebras)" citation="Classical Families; ABGGLP 2025; Sigg 1996" status="verified" hypothesis="any Field k (b₃: CharZero k)" leanDecl="completeGraph_finrank, bettiNumber_completeGraph_two, bettiNumber_completeGraph_three, hasSymplecticForm_completeGraph_iff, lieIndepPoly_completeGraph" leanFile="DaniMainkar/Literature/ClassicalFamilies.lean"}
For the free 2-step nilpotent Lie algebra $\mathcal{L}(K_n)$ of dimension $n + \binom{n}{2}$:

$$
b_0(K_n) = 1,\quad
b_1(K_n) = n,\quad
3b_2(K_n) = n(n-1)(n+1),
$$

$$
\mathcal{L}(K_n) \text{ symplectic} \iff n = 0 \lor n = 3,
\qquad
I(\mathcal{L}(K_n), x) = 1 + nx.
$$

In characteristic $0$, `bettiNumber_completeGraph_three` wraps `bettiNumber_three_top` with exact $\beta_3(K_4) = 14$.
:::
