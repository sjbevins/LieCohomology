# Foundational Papers (1954–2000)

Before the Dani–Mainkar graph construction existed, seven landmark papers established the tools
used throughout `LieCohomology`.

## Nomizu (1954) — Nilmanifold Cohomology Is Algebraic

- **Reference:** K. Nomizu, *Ann. of Math.* (2) **59** (1954), 531–538.
- **Core theorem:** Let \(G\) be a simply connected nilpotent real Lie group with Lie algebra
  \(\mathfrak{g}\), and let \(\Gamma \subset G\) be a discrete cocompact subgroup (lattice). Then
  the inclusion of left-invariant differential forms induces an isomorphism
  \[
  H^\bullet_{\mathrm{dR}}(\Gamma \backslash G) \cong H^\bullet_{\mathrm{CE}}(\mathfrak{g}, \mathbb{R}).
  \]
- **Why it matters here:** Every graph \(G\) with rational structure constants (in particular
  every Dani–Mainkar Lie algebra, whose structure constants lie in \(\{-1, 0, 1\}\)) admits a
  lattice \(\Gamma\) by Mal'cev's criterion, turning topological de Rham cohomology into exact
  finite-dimensional linear algebra over \(\mathbb{Q}\).

## Dixmier (1955) — The Codimension-1 Ideal Exact Sequence

- **Reference:** J. Dixmier, *Acta Sci. Math. (Szeged)* **16** (1955), 246–250.
- **Core theorem:** If \(\mathfrak{h} \subset \mathfrak{g}\) is an ideal of codimension \(1\) and
  \(X \in \mathfrak{g} \setminus \mathfrak{h}\), there is a long exact sequence
  \[
  \cdots \to H^{p-1}(\mathfrak{h}, M) \xrightarrow{\mathcal{L}_X} H^{p-1}(\mathfrak{h}, M)
  \to H^p(\mathfrak{g}, M) \to H^p(\mathfrak{h}, M) \xrightarrow{\mathcal{L}_X} H^p(\mathfrak{h}, M) \to \cdots
  \]
- **In Lean:** `LieCohomology/ForMathlib/Algebra/Lie/Cohomology/Dixmier.lean`
  (`dixmierShortExact`, `dixmier_connecting_eq_lieDeriv`). Note that our formulation works for any
  `CommRing R`, any codimension-1 ideal `I`, and any `LieModule R L M` — not just nilpotent
  algebras with trivial coefficients!

## Kostant (1961) & Sigg (1996) — Free 2-Step Nilpotent Algebras (`K_n`)

- **References:** B. Kostant, *Ann. of Math.* (2) **74** (1961), 329–387; S. Sigg, *J. Algebra*
  **185** (1996), 144–161.
- **Connection to graphs:** The complete graph \(K_n\) yields the **free 2-step nilpotent Lie
  algebra** on \(n\) generators, \(\mathcal{L}(K_n) = V \oplus \Lambda^2 V\). Sigg computes the
  complete \(\mathfrak{gl}(V)\)-module decomposition of \(H^\bullet(\mathcal{L}(K_n))\) via
  Kostant's Laplacian formula.
- **Wiki examples:** Exact bigraded tables for \(K_3\) (dim 6, total 36) and \(K_4\) (dim 10, total
  420) appear in [Comparing Graph Families](../examples/comparing-families.md).

## Arocha (1984) — Independent Sets in Path Graphs

- **Reference:** J. L. Arocha, *Cienc. Mat. (Havana)* **5**(3) (1984), 103–110.
- **Formula:** The number of independent sets of size \(k\) in \(P_n\) is
  \(s_k(P_n) = \binom{n - k + 1}{k}\).
- **Used in:** `arXiv:2611.17014v2` Prop. 5.1 to count induced disjoint unions of paths inside
  \(P_n\).

## Armstrong (1997) & Armstrong–Cairns–Jessup (1997) — Unimodality & Stars

- **References:** G. F. Armstrong, *Comm. Algebra* **25** (1997), 1893–1915; G. F. Armstrong,
  G. Cairns, B. Jessup, *Proc. Amer. Math. Soc.* **125** (1997), 381–385.
- **Star-graph formula:** For \(S_n = K_{1,n}\) (\(|V| = n+1\), \(|E| = n\)),
  \[
  b_p(S_n) = \binom{n + 1}{\lceil p / 2 \rceil} \binom{n}{\lfloor p / 2 \rfloor},
  \qquad b(S_n, 1) = 2 \binom{2n + 1}{n}.
  \]
- **In Lean:** `DaniMainkar.bettiNumber_starGraph` and `DaniMainkar.totalBetti_starGraph` in
  `LieCohomology/DaniMainkar/Literature/StarGraphs.lean` (re-exported by `Literature.lean`;
  requires `[CharZero k₀]`).

## Tirao (2000) — Refined Toral Rank Conjecture Bound

- **Reference:** P. Tirao, *Proc. Amer. Math. Soc.* **128** (2000), 2875–2878.
- **Core theorem:** For any finite-dimensional 2-step nilpotent Lie algebra \(\mathfrak{g}\) with
  center \(\mathfrak{z}\),
  \[
  \dim H^\bullet(\mathfrak{g}) \ge 2^{\dim \mathfrak{z} + \lfloor (\operatorname{codim} \mathfrak{z} + 1)/2 \rfloor}.
  \]
- **For Dani–Mainkar algebras:** When \(G\) has no isolated vertices, \(\mathfrak{z} = E\) has
  dimension \(|E|\) and \(\operatorname{codim} \mathfrak{z} = |V|\). (In general, isolated vertices
  are also central, so \(\dim \mathfrak{z} = |E| + \#\text{isolated}\).)
- **In Lean:** `DaniMainkar.totalBetti_ge_tirao` in
  `LieCohomology/DaniMainkar/Literature/TiraoBound.lean` (re-exported by `Literature.lean`; holds
  over any `[Field k]`).
  As `arXiv:2611.17014v2` Remark 6.2 shows, path graphs already beat Tirao's bound by an
  **exponential** factor \(\bigl(\frac{1 + \sqrt{5}}{2^{3/2}}\bigr)^n \approx 1.14^n\)!
