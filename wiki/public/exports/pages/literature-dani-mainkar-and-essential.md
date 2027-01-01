# Dani–Mainkar & Essential Cohomology

> Exported from [`monograph/literature/dani-mainkar-and-essential.md`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/monograph/literature/dani-mainkar-and-essential.md)  
> Online: [https://sjbevins.github.io/LieCohomology/literature/dani-mainkar-and-essential/](https://sjbevins.github.io/LieCohomology/literature/dani-mainkar-and-essential/)  
> Lean `v4.38.0-rc2` · Mathlib `7faef73f` · 109 modules · 2,908 declarations · 0 `sorry`

This page synthesizes the modern graph-theoretic literature leading directly to [Path Graphs (`arXiv:2611.17014v2`)](https://sjbevins.github.io/LieCohomology/literature/path-graphs-2611-17014/).

## Dani–Mainkar (2005) & Mainkar (2015)

- **Dani–Mainkar (2005):** Associates to every finite simple graph $G = (V, E)$ the 2-step nilpotent Lie algebra $\mathcal{L}(G)$ spanned by vertices $x_i$ and edges $x_{i,j}$ ($i < j, \{i, j\} \in E$) with $[x_i, x_j] = x_{i,j}$. Formalized in `DaniMainkar/Basic.lean` (`DaniMainkar`, `lowerCentralSeries_two_eq_bot`, `isoEquiv`, `lift`) and `DaniMainkar/Grading.lean`.

> **Theorem — Graph Isomorphism Rigidity** (Mainkar 2015; Aldi–Bevins 2024)  
> *Status: verified · Hypothesis: any Field k*
>
> Two finite simple graphs are isomorphic if and only if their Dani–Mainkar Lie algebras are isomorphic:
>
> $$
> G \cong H \iff \mathcal{L}(G) \cong \mathcal{L}(H).
> $$
>
> Strengthened from characteristic $0$ to **every field $k$** via the derivation-algebra twin-class block structure (`RigidityDeriv.lean`).
>
> *Lean: `iso_iff_lieEquiv` — [`LieCohomology/DaniMainkar/Literature/Rigidity.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/Literature/Rigidity.lean)*

## Pouseele–Tirao (2009) — Symplectic Criterion & b₂(G)

> **Theorem — Symplectic Criterion** (Pouseele–Tirao 2009; Aldi–Bevins 2024 Thm. 13)  
> *Status: verified · Hypothesis: any Field k*
>
> $\mathcal{L}(G)$ admits a symplectic form (closed non-degenerate 2-cochain) if and only if $|V(G)| + |E(G)|$ is even and $G$ admits a **system of distinct representatives** selecting one endpoint from each edge. (Equivalence with per-component $|E(C)| \le |V(C)|$ via Hall's theorem is scheduled in Phase 1.)
>
> *Lean: `hasSymplecticForm_iff` — [`LieCohomology/DaniMainkar/Literature/Symplectic.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/Literature/Symplectic.lean)*

> **Theorem — Low-Degree Betti Numbers b₀, b₁, b₂** (Pouseele–Tirao 2009; ABGGLP 2025 Thm. 26)  
> *Status: verified · Hypothesis: any Field k*
>
> $$
> b_0(G) = 1, \qquad b_1(G) = |V(G)|, \qquad 2b_2(G) + 2t_3(G) = |V|(|V| - 1) + \sum_{v \in V} (\deg v)^2,
> $$
>
> where $t_3(G)$ is the number of triangles ($K_3$ cliques) in $G$. Stated in multiplied-by-2 form to remain exact in `ℕ` over every field $k$.
>
> *Lean: `bettiNumber_zero, bettiNumber_one, bettiNumber_two` — [`LieCohomology/DaniMainkar/Literature/LowDegree.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/Literature/LowDegree.lean)*

## Aldi–Bevins (2024) — Hypergraphs & 2-Step Nilpotent L∞-Algebras

- **Reference:** *J. Pure Appl. Algebra* **228**(6) (2024), 107593 ([`arXiv:2212.13608`](https://arxiv.org/abs/2212.13608)).
- **Formalized ($N = 2$ graph case):** rigidity (`iso_iff_lieEquiv`), SDR symplectic criterion (`hasSymplecticForm_iff`), $b_0(G) = 1$, $b_1(G) = |V|$, and $b_2(G)$ over any field $k$.
- **Formalized (Wave 9 — general simple hypergraphs):** finite simple hypergraphs (including $1$-edges), 2-step nilpotent $L_\infty$-algebras, Maurer–Cartan complex & Graph Bridge, $L_\infty$-rigidity (Thm. 7), SDR symplectic theorem (Thm. 13) + Example 9, deleted-vertex exact sequence (Lem. 13), finite-dimensionality (Thm. 16), Props. 20/25/27, **corrected Prop. 28 (Erratum #3)**, and Examples 21/22/29. See the full companion page [Hypergraphs & $L_\infty$-Algebras (Aldi–Bevins 2024)](https://sjbevins.github.io/LieCohomology/literature/hypergraphs-aldi-bevins/).

## ABGGLP (2025) — Essential Cohomology & Induced-Subgraph Decomposition

- **Reference:** M. Aldi, A. Butler, J. Gardiner, D. Grandini, M. Lichtenwalner, K. Pan, *JPAA* **229**(1) (2025), 107838 ([`arXiv:2402.14188`](https://arxiv.org/abs/2402.14188)).

> **Theorem — Induced-Subgraph Decomposition** (ABGGLP 2025 Def. 15 & Thm. 20)  
> *Status: verified · Hypothesis: Field k*
>
> Because the differential preserves vertex support $S \subseteq V(G)$, the complex decomposes as $\mathcal{C}^\bullet(G) = \bigoplus_{S \subseteq V} \mathcal{C}^\bullet(G, S)$, yielding
>
> $$
> b_p(G) = \sum_{S \subseteq V(G)} \beta_p(G[S]),
> \qquad
> b(G, x) = \sum_{S \subseteq V(G)} \beta(G[S], x),
> $$
>
> together with disjoint-union multiplicativity $\beta(G_1 + G_2, x) = \beta(G_1, x)\beta(G_2, x)$, monotonicity $b_p(G[S]) \le b_p(G)$, and Euler characteristics $b(G, -1) = 0$ ($V \ne \varnothing$) and $\beta(G, -1) = (-1)^{|V|}$.
>
> *Lean: `supportCochain, essentialCohomology, bettiNumber_eq_sum_essential, poincarePoly_eq_sum_essential` — [`LieCohomology/DaniMainkar/Essential.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/Essential.lean)*

> **Lemma — Essential Diagonal of Star Graphs** (ABGGLP 2025)  
> *Status: verified · Hypothesis: CharZero k₀*
>
> For every $n \ge 1$, $\beta_n(S_n) = \binom{n}{\lfloor n/2 \rfloor} - 1$.
>
> *Lean: `essentialBetti_starGraph_diag` — [`LieCohomology/DaniMainkar/Literature/StarGraphs.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/Literature/StarGraphs.lean)*

> **Theorem — Full Essential Betti Numbers of Star Graphs** (ABGGLP 2025 §4)  
> *Status: verified · Hypothesis: CharZero k₀*
>
> Complete closed form for every $\beta_p(S_n)$ across all $n$ and $p$, plus the diagonal specialization $\beta_n(S_n) = \binom{n}{\lfloor n/2 \rfloor} - 1$ (`essentialBetti_starGraph_diag` in `StarGraphs.lean`).
>
> *Lean: `starEssFormula, essentialBetti_starGraph` — [`LieCohomology/DaniMainkar/Literature/StarEssential.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/Literature/StarEssential.lean)*

> **Theorem — 23-Subgraph Formula for b₃(G) & Exact b₃(Kₙ)** (ABGGLP 2025 Thm. 5, Table 1 & Rem. 21)  
> *Status: verified · Hypothesis: CharZero k (vanishing: any Field k)*
>
> Over any field $k$, $\beta_3(G) = 0$ for all $|V(G)| \ge 6$. Over any characteristic-zero field, $b_3(G)$ is an exact weighted count of the 23 canonical induced subgraphs with $|V| \le 5$, yielding
>
> $$
> b_3(K_n) = \binom{n}{2} + 9\binom{n}{3} + 14\binom{n}{4} + 6\binom{n}{5}.
> $$
>
> **Erratum corrected:** ABGGLP (2025) line 911 prints `26` for $\beta_3(K_4)$; kernel-verified Lean certificates establish the exact value **$\beta_3(K_4) = 14$**.
>
> *Lean: `essentialBetti_three_eq_zero_of_six_le, bettiNumber_three_eq_sum_23, bettiNumber_three_top` — [`LieCohomology/DaniMainkar/Literature/DegreeThree.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/Literature/DegreeThree.lean)*

> **Theorem — GGI Solvable Graph Lie Algebras & Cohomology** (ABGGLP 2025 Prop. 10 & Thm. (isothm))  
> *Status: verified · Hypothesis: CharZero k₀*
>
> The Grantcharov–Grantcharov–Iliev solvable extension $\mathcal{L}(G, \Sigma)$ admits an ascending codimension-1 ideal chain (`GraphSolvableChain.lean`), and its Chevalley–Eilenberg cohomology reduces via a Cartan-magic weight-space contracting homotopy to the residual graph plus an abelian torus:
>
> $$
> H^n(\mathcal{L}(G, \Sigma), k_0) \cong H^n(\mathcal{L}(\tilde G + |\Sigma| K_1), k_0),
> \qquad
> \dim H^n = \sum_{i=0}^n b_i(\tilde G)\binom{|\Sigma|}{n - i}.
> $$
>
> **Erratum corrected:** ABGGLP eq. (48) prints $\binom{|\Sigma|}{l}$ instead of the Künneth convolution factor $\binom{|\Sigma|}{n - l}$.
>
> *Lean: `GGISolvable, ggi_isSolvable, ceCohomologyGgiIsoSumGraph, finrank_ceCohomology_ggi` — [`LieCohomology/DaniMainkar/Literature/GraphSolvableCohomology.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/Literature/GraphSolvableCohomology.lean)*

## AGGHK (2026a, 2026b) — Independence Polynomials & Lower Bounds

- **References:** M. Aldi, T. Gabrielsen, D. Grandini, J. Harris, K. Kelley, *Ars Combin.* **169** (2026), 3–18; *JPAA* **230**(7) (2026), 108169 ([`arXiv:2504.19836`](https://arxiv.org/abs/2504.19836)).

> **Theorem — Basic Cohomology & Independence Polynomial of 2-Step Algebras** (AGGHK 2026b)  
> *Status: verified · Hypothesis: any Field k*
>
> Let $H^p_{\mathrm{basic}}(L) \subseteq H^p(L, k)$ be the image of $\Lambda^p(L/[L,L])^*$ under pullback along the abelianization quotient, and set $I(L, x) = \sum_{p=0}^{\dim L} b_p^{\mathrm{basic}}(L)\, x^p$. Then $I(L, 1) \le \sum_p \dim_k H^p(L, k)$, and for every 2-step nilpotent $L$ with $m = \dim(L/[L,L])$ and $z = \dim[L,L]$,
>
> $$
> \binom{m}{p} \le b_p^{\mathrm{basic}}(L) + \begin{cases} 0 & p < 2, \\ z \binom{m}{p-2} & p \ge 2. \end{cases}
> $$
>
> *Lean: `basicCohomology, basicBetti, lieIndepPoly, basicBetti_lower_bound_twoStep` — [`LieCohomology/DaniMainkar/Literature/AGGHKBase.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/Literature/AGGHKBase.lean)*

> **Theorem — Graph Independence Polynomial Equality** (AGGHK 2026b)  
> *Status: verified · Hypothesis: any Field k*
>
> For every finite simple graph $G$ and every field $k$, $b_p^{\mathrm{basic}}(\mathcal{L}(G))$ equals the number $s_p(G)$ of independent sets of size $p$ in $G$, so
>
> $$
> I(\mathcal{L}(G), x) = I(G, x),
> \qquad
> I(G, 1) \le b(G, 1).
> $$
>
> *Lean: `basicBetti_daniMainkar_eq_card_indepSet, lieIndepPoly_daniMainkar_eq, graphIndepPoly_eval_one_le_poincarePoly` — [`LieCohomology/DaniMainkar/Literature/AGGHK.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/Literature/AGGHK.lean)*

## Classical Families: Cycles Cₙ and Complete Graphs Kₙ

> **Theorem — Cycles Cₙ — Peeling Squeeze, Low-Degree & Symplectic Structure** (Classical Families)  
> *Status: verified · Hypothesis: any Field k*
>
> Deleting the last vertex of $C_{n+3}$ gives $P_{n+2}$, while deleting the wrap-around edge gives $P_{n+3}$, yielding the Gysin edge-peeling bounds and two-sided Fibonacci squeeze:
>
> $$
> b_p(P_{n+2}) \le b_p(C_{n+3}),
> \qquad
> b_{p+1}(C_{n+3}) \le b_{p+1}(P_{n+3}) + b_p(P_{n+3}),
> $$
>
> $$
> 2^{n+1} F_{n+4} \le b(C_{n+3}, 1) \le 2^{n+3} F_{n+5}.
> $$
>
> In addition, $b_0(C_n) = 1$, $b_1(C_n) = n$, $2b_2(C_n) = n(n+3)$ for $n \ge 4$, $\mathcal{L}(C_n)$ is symplectic for all $n \ge 3$, and `poincarePoly_cycleGraph_ess_decomp` isolates $\beta(C_n, x)$ from its forest of proper induced subgraphs.
>
> *Lean: `bettiNumber_cycleGraph_ge_pathGraph, bettiNumber_cycleGraph_le_gysin_pathGraph, totalBetti_cycleGraph_bounds, bettiNumber_cycleGraph_two, hasSymplecticForm_cycleGraph` — [`LieCohomology/DaniMainkar/Literature/ClassicalFamilies.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/Literature/ClassicalFamilies.lean)*

> **Theorem — Complete Graphs Kₙ (Free 2-Step Nilpotent Lie Algebras)** (Classical Families; ABGGLP 2025; Sigg 1996)  
> *Status: verified · Hypothesis: any Field k (b₃: CharZero k)*
>
> For the free 2-step nilpotent Lie algebra $\mathcal{L}(K_n)$ of dimension $n + \binom{n}{2}$:
>
> $$
> b_0(K_n) = 1,\quad
> b_1(K_n) = n,\quad
> 3b_2(K_n) = n(n-1)(n+1),
> $$
>
> $$
> \mathcal{L}(K_n) \text{ symplectic} \iff n = 0 \lor n = 3,
> \qquad
> I(\mathcal{L}(K_n), x) = 1 + nx.
> $$
>
> In characteristic $0$, `bettiNumber_completeGraph_three` wraps `bettiNumber_three_top` with exact $\beta_3(K_4) = 14$.
>
> *Lean: `completeGraph_finrank, bettiNumber_completeGraph_two, bettiNumber_completeGraph_three, hasSymplecticForm_completeGraph_iff, lieIndepPoly_completeGraph` — [`LieCohomology/DaniMainkar/Literature/ClassicalFamilies.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/Literature/ClassicalFamilies.lean)*
