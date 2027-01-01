---
title: Foundational Papers (1954–2000)
description: Nomizu, Dixmier, Kostant, Sigg, Arocha, Armstrong–Cairns–Jessup, and Tirao in the context of LieCohomology.
---

Before the Dani–Mainkar graph construction existed, seven landmark papers established the tools used throughout `LieCohomology`.

## Nomizu (1954) — Nilmanifold Cohomology Is Algebraic

- **Reference:** K. Nomizu, *Ann. of Math.* (2) **59** (1954), 531–538.
- **Core theorem:** For a simply connected nilpotent real Lie group $G$ with lattice $\Gamma \subset G$ and Lie algebra $\mathfrak{g}$, left-invariant differential forms induce an isomorphism

$$
H^\bullet_{\mathrm{dR}}(\Gamma \backslash G) \cong H^\bullet_{\mathrm{CE}}(\mathfrak{g}, \mathbb{R}).
$$

- **Why it matters here:** Every Dani–Mainkar Lie algebra has structure constants in $\{-1, 0, 1\}$, so it admits a lattice $\Gamma$ by Mal'cev's criterion, turning topological de Rham cohomology into exact finite-dimensional linear algebra over $\mathbb{Q}$. *(Background context; not formalized in Lean.)*

## Dixmier (1955) — The Codimension-1 Ideal Exact Sequence

:::theorem{id="dixmier-les" kind="Theorem" title="Dixmier Exact Sequence" citation="Dixmier 1955" status="verified" hypothesis="CommRing R" leanDecl="dixmierShortExact, dixmier_connecting_eq_lieDeriv" leanFile="ForMathlib/Algebra/Lie/Cohomology/Dixmier.lean"}
If $\mathfrak{h} \subset \mathfrak{g}$ is an ideal of codimension $1$ with splitting $X \in \mathfrak{g} \setminus \mathfrak{h}$, there is a long exact sequence

$$
\cdots \to H^{p-1}(\mathfrak{h}, M) \xrightarrow{\;\mathcal{L}_X\;} H^{p-1}(\mathfrak{h}, M) \to H^p(\mathfrak{g}, M) \to H^p(\mathfrak{h}, M) \xrightarrow{\;\mathcal{L}_X\;} H^p(\mathfrak{h}, M) \to \cdots
$$

Our Lean formalization holds over any `CommRing R`, any `LieAlgebra R L`, and any `LieModule R L M` — not just nilpotent algebras with trivial coefficients.
:::

:::theorem{id="dixmier-bounds" kind="Theorem" title="Dixmier Lower Bounds for Nilpotent Lie Algebras" citation="Dixmier 1955, Thm. 1" status="verified" hypothesis="any Field k" leanDecl="dixmier_finrank_eq, dixmier_betti_ge_two, dixmier_totalBetti_ge" leanFile="ForMathlib/Algebra/Lie/Cohomology/DixmierBounds.lean"}
For every finite-dimensional nilpotent Lie algebra $L$ of dimension $d \ge 2$ over any field $k$ and every $1 \le p < d$,

$$
\dim_k H^p(L, k) \ge 2,
\qquad
\sum_{p=0}^d \dim_k H^p(L, k) \ge 2d.
$$

Proved by induction on $d$ via the codimension-1 ideal dimension identity $\dim H^{p+1}(L, k) = \dim \operatorname{coker}(\mathcal{L}_X|_{H^p(I, k)}) + \dim \ker(\mathcal{L}_X|_{H^{p+1}(I, k)})$ and nilpotence of $\mathcal{L}_X$ on $H^p(I, k)$.
:::

:::theorem{id="poincare-duality-general" kind="Theorem" title="General Unimodular Poincaré Duality" citation="Classical (unimodular)" status="verified" hypothesis="any Field k" leanDecl="IsUnimodular, finrank_ceCohomology_top_eq_one_iff_isUnimodular, ceCohomology_poincare_duality" leanFile="ForMathlib/Algebra/Lie/Cohomology/PoincareDuality.lean"}
A finite-dimensional Lie algebra $L$ of dimension $d$ over any field $k$ satisfies $\dim_k H^d(L, k) = 1$ if and only if it is unimodular ($\operatorname{tr}(\operatorname{ad}_x) = 0$ for all $x \in L$). For unimodular (in particular nilpotent) $L$, cup product induces a non-degenerate pairing $H^p(L, k) \times H^{d-p}(L, k) \to H^d(L, k) \cong k$.
:::

## Kostant (1961) & Sigg (1996) — Free 2-Step Nilpotent Algebras (Kₙ)

- **References:** B. Kostant, *Ann. of Math.* (2) **74** (1961), 329–387; S. Sigg, *J. Algebra* **185** (1996), 144–161.
- **Connection to graphs:** The complete graph $K_n$ yields the **free 2-step nilpotent Lie algebra** on $n$ generators, $\mathcal{L}(K_n) = V \oplus \Lambda^2 V$. Sigg computes the complete $\mathfrak{gl}(V)$-module decomposition of $H^\bullet(\mathcal{L}(K_n))$ via Kostant's Laplacian formula.
- **Formalized (`ClassicalFamilies.lean`):** Exact $b_0(K_n) = 1$, $b_1(K_n) = n$, $3b_2(K_n) = n(n-1)(n+1)$, $b_3(K_n) = \binom{n}{2} + 9\binom{n}{3} + 14\binom{n}{4} + 6\binom{n}{5}$ (in `[CharZero k]`), symplectic characterization ($\mathcal{L}(K_n)$ symplectic $\iff n \in \{0, 3\}$), and Lie independence polynomial $I(\mathcal{L}(K_n), x) = 1 + nx$.
- **Wiki examples:** Exact bigraded tables for $K_3$ (dim 6, total 36) and $K_4$ (dim 10, total 420) appear in [Comparing Graph Families](/LieCohomology/examples/comparing-families/). *(Full Schur-functor decomposition remains open.)*

## Arocha (1984) — Independent Sets in Path Graphs

- **Reference:** J. L. Arocha, *Cienc. Mat. (Havana)* **5**(3) (1984), 103–110.
- **Formula:** The number of independent sets of size $k$ in $P_n$ is $s_k(P_n) = \binom{n - k + 1}{k}$.
- **Used in:** `arXiv:2611.17014v2` Prop. 5.1 to count induced disjoint unions of paths inside $P_n$. *(Scheduled in Phase 1.)*

## Armstrong–Cairns–Jessup (1997) — Star Graphs Sₙ

:::theorem{id="acj-stars" kind="Theorem" title="Star-Graph Betti Numbers" citation="ACJ 1997; ABGGLP 2025" status="verified" hypothesis="CharZero k₀" leanDecl="bettiNumber_starGraph, totalBetti_starGraph" leanFile="DaniMainkar/Literature/StarGraphs.lean"}
For the star graph $S_n = K_{1,n}$ ($|V| = n + 1$, $|E| = n$),

$$
b_p(S_n) = \binom{n + 1}{\lceil p/2 \rceil}\binom{n}{\lfloor p/2 \rfloor},
\qquad
b(S_n, 1) = 2 \binom{2n + 1}{n}.
$$

Proved via the Boolean-lattice raising operator (`BooleanLattice.lean`, `StarBool.lean`).
:::

## Tirao (2000) — Refined Toral Rank Conjecture Bound

:::theorem{id="tirao-general" kind="Theorem" title="General 2-Step Nilpotent Tirao Bound" citation="Tirao 2000" status="verified" hypothesis="any Field k" leanDecl="totalBetti_ge_tirao_general, totalBetti_ge_tirao_center" leanFile="ForMathlib/Algebra/Lie/Cohomology/TiraoGeneral.lean"}
For **every** finite-dimensional 2-step nilpotent Lie algebra $L$ over any field $k$ and any central submodule $Z$ with $[L, L] \le Z \le Z(L)$ (in particular $Z = Z(L)$),

$$
\sum_{p=0}^{\dim L} \dim_k H^p(L, k) \ge 2^{\dim Z + \lfloor (\dim L - \dim Z + 1)/2 \rfloor}.
$$

Proved by weight-grading $L = V \oplus Z$ (weights $1$ and $2$) and evaluating the weight-stratified Euler characteristic at $i \in \mathbb{Z}[i]$, yielding $(1 - i)^{\dim V} 2^{\dim Z}$.
:::

:::theorem{id="tirao-bound" kind="Theorem" title="Refined TRC Bound (Dani–Mainkar Graphs)" citation="Tirao 2000" status="verified" hypothesis="any Field k" leanDecl="totalBetti_ge_tirao" leanFile="DaniMainkar/Literature/TiraoBound.lean"}
For every finite simple graph $G$ and arbitrary field $k$,

$$
b(G, 1) \ge 2^{|E| + \lfloor (|V| + 1)/2 \rfloor}.
$$

As `arXiv:2611.17014v2` Remark 6.2 shows, path graphs beat Tirao's bound by an exponential factor $\bigl(\frac{1 + \sqrt{5}}{2^{3/2}}\bigr)^n \approx 1.14^n$.
:::
