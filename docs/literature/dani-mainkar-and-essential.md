# Dani–Mainkar Algebras & Essential Cohomology (2005–2026)

This page synthesizes the modern graph-theoretic literature leading directly to
[`arXiv:2611.17014v2`](path-graphs-2611-17014.md).

## Dani–Mainkar (2005) & Mainkar (2015)

- **Dani–Mainkar (2005):** Associates to every finite simple graph \(G = (V, E)\) the 2-step
  nilpotent Lie algebra \(\mathcal{L}(G)\) spanned by vertices \(x_i\) and edges \(x_{i,j}\)
  (\(i < j, \{i, j\} \in E\)) with \([x_i, x_j] = x_{i,j}\). Originally constructed to produce
  compact nilmanifolds admitting Anosov automorphisms.
- **Mainkar (2015):** Over \(\mathbb{R}\) (and any field of characteristic \(0\)), two finite
  simple graphs are isomorphic **if and only if** their Dani–Mainkar Lie algebras are isomorphic:
  \(G \cong H \iff \mathcal{L}(G) \cong \mathcal{L}(H)\).
- **In Lean:** `LieCohomology/DaniMainkar/Basic.lean` (`DaniMainkar`, `isoEquiv`, `lift`) and
  `LieCohomology/DaniMainkar/Literature/Rigidity.lean` (`iso_iff_lieEquiv`, re-exported by
  `Literature.lean`; holds over any `[Field k]`).

## Pouseele–Tirao (2009) — Symplectic Criterion & \(b_2(G)\)

- **Reference:** *J. Pure Appl. Algebra* **213**(9) (2009), 1788–1794.
- **Symplectic criterion:** \(\mathcal{L}(G)\) admits a symplectic form (closed non-degenerate
  2-form) if and only if:
  1. \(|V(G)| + |E(G)|\) is even, and
  2. every connected component \(C\) of \(G\) satisfies \(|E(C)| \le |V(C)|\) (equivalently, \(G\)
     has a **system of distinct representatives** choosing one endpoint from each edge).
- **Degree-1 and degree-2 Betti numbers:**
  \[
  b_1(G) = |V(G)|, \qquad
  b_2(G) = \binom{|V(G)|}{2} + \frac{1}{2} \sum_{v \in V(G)} (\deg v)^2 - t_3(G),
  \]
  where \(t_3(G)\) is the number of triangles (\(K_3\) subgraphs) in \(G\).
- **In Lean:** `DaniMainkar.hasSymplecticForm_iff`, `DaniMainkar.bettiNumber_one`, and
  `DaniMainkar.bettiNumber_two` (multiplied by \(2\) to stay cleanly in `ℕ`!).

## Aldi–Bevins (2024) — Hypergraphs & 2-Step Nilpotent \(L_\infty\)-Algebras

- **Reference:** *J. Pure Appl. Algebra* **228**(6) (2024), 107593
  ([`arXiv:2212.13608`](https://arxiv.org/abs/2212.13608)).
- **Key contributions:**
  - Generalizes the Dani–Mainkar functor from simple graphs to arbitrary finite simple hypergraphs
    via 2-step nilpotent \(L_\infty\)-algebras.
  - Proves full isomorphism rigidity: \(G \cong G' \iff \mathcal{L}(G) \cong_{L_\infty} \mathcal{L}(G')\).
  - Proves the hypergraph symplectic criterion (Thm. 13): even total dimension + system of distinct
    representatives (SDR) from edges to vertices.
  - Establishes \(b_0(G) = 1\) (Prop. 20), \(b_i(G) = \binom{|V|}{i}\) for \(i < N\) (Prop. 25),
    and the explicit formula for \(b_N(G)\) where \(N\) is the minimum edge size.

## ABGGLP (2025) — Essential Cohomology & Induced-Subgraph Decomposition

- **Reference:** M. Aldi, A. Butler, J. Gardiner, D. Grandini, M. Lichtenwalner, K. Pan,
  *J. Pure Appl. Algebra* **229**(1) (2025), 107838
  ([`arXiv:2402.14188`](https://arxiv.org/abs/2402.14188)).
- **Core idea:** Every basis monomial \(x_{i_1}^* \cdots x_{i_p}^* x_{r_1,s_1}^* \cdots x_{r_q,s_q}^*\)
  has a **vertex support** \(S \subseteq V(G)\) consisting of all vertex indices appearing among
  its vertex and edge factors. Because \(Q(x_{r,s}^*) = x_r^* x_s^*\) preserves \(S\), the complex
  splits as a direct sum of subcomplexes:
  \[
  \mathcal{C}^\bullet(G) = \bigoplus_{S \subseteq V(G)} \mathcal{C}^\bullet(G, S).
  \]
- **Essential cohomology (Def. 15):** \(\mathcal{H}^p(G) := H^p(\mathcal{C}^\bullet(G, V(G)))\)
  and \(\beta_p(G) := \dim \mathcal{H}^p(G)\).
- **Induced-subgraph decomposition (Thm. 20):**
  \[
  b_p(G) = \sum_{S \subseteq V(G)} \beta_p(G[S])
         = \sum_{\lvert V(H) \rvert \le 2p - 1} \left\lvert \binom{G}{H} \right\rvert \beta_p(H),
  \qquad
  b(G, x) = \sum_H \left\lvert \binom{G}{H} \right\rvert \beta(H, x).
  \]
- **Additional highlights:**
  - Explicit formula for \(b_3(G)\) in terms of 23 induced subgraphs on at most 5 vertices.
  - Complete essential and total cohomology of star graphs \(S_n\), including
    \(\beta_n(S_n) = \binom{n}{\lfloor n/2 \rfloor} - 1\).
  - Reduction of GGI solvable graph Lie algebras \(\mathcal{L}(G, \Sigma)\) to Dani–Mainkar
    cohomology.
- **In Lean:** `LieCohomology/DaniMainkar/Essential.lean` (`supportCochain`, `essentialCohomology`,
  `bettiNumber_eq_sum_essential`, `poincarePoly_eq_sum_essential`).

## AGGHK (2026a, 2026b) — Independence Polynomials & Lower Bounds

- **References:** *Ars Combin.* **169** (2026), 3–18; *J. Pure Appl. Algebra* **230**(7) (2026),
  108169.
- Relates 2-step nilpotent Lie/hypergraph cohomology and the independence number/polynomial of
  graphs and hypergraphs.
