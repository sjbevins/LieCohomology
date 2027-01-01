# Conventions & Rosetta Stone

> Exported from [`monograph/guide/conventions.md`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/monograph/guide/conventions.md)  
> Online: [https://sjbevins.github.io/LieCohomology/guide/conventions/](https://sjbevins.github.io/LieCohomology/guide/conventions/)  
> Lean `v4.38.0-rc2` · Mathlib `7faef73f` · 109 modules · 2,908 declarations · 0 `sorry`

When translating between Lean 4 / Mathlib and papers on Dani–Mainkar nilmanifolds, a few subtle sign and indexing differences matter immediately. This page pins them down in one place.

## 1. Cochain Model and Differential Sign (`d = -Q`)

In `Mathlib.Algebra.Lie.Cochain` (and our extension `LieModule.Cohomology`), cochains are bundled alternating maps `L [⋀^Fin n]→ₗ[R] M` with:

$$
(d_1 f)(x, y) = [x, f(y)] - [y, f(x)] - f([x, y]),
$$

$$
(d_2 a)(x, y, z) = [x, a(y, z)] - [y, a(x, z)] + [z, a(x, y)] - a([x, y], z) + a([x, z], y) - a([y, z], x).
$$

For **trivial coefficients** (`TrivialLieModule R L R`), all action terms drop out, so on a Dani–Mainkar Lie algebra $\mathcal{L}(G)$ with $[x_i, x_j] = x_{i,j}$ ($i < j$):

$$
(d_1 x_{i,j}^*)(x_i, x_j) = -x_{i,j}^*([x_i, x_j]) = -1.
$$

By contrast, papers such as `ABGGLP 2025` and `arXiv:2611.17014v2` identify $\mathcal{C}^\bullet(G)$ with the exterior algebra of $\mathcal{L}(G)^*$ and set

$$
Q = \sum_{\{i, j\} \in E(G),\, i < j} x_i^* x_j^* \frac{\partial}{\partial x_{i,j}^*},
$$

so $Q(x_{i,j}^*) = +x_i^* x_j^*$.

:::note[Exact Dictionary]
Under the exterior-algebra identification, **`ceDifferential = -Q`** on every degree. Because $\ker(-Q) = \ker(Q)$ and $\operatorname{im}(-Q) = \operatorname{im}(Q)$, all Betti numbers, essential Betti numbers, weights, and exact sequences are unchanged; only explicit coboundary representatives differ by an overall minus sign.
:::

## 2. Vertex and Edge Ordering

- In papers, $V(G) = \{1, \dots, n\}$ (1-indexed).
- In Lean, `pathGraph n` and `cycleGraph n` live on `Fin n = {0, ..., n - 1}` (0-indexed).
- `OrderedEdge G := { p : V × V // p.1 < p.2 ∧ G.Adj p.1 p.2 }` avoids double-counting edges and gives canonical signs in $[x_a, x_b] = \pm x_{a,b}$.
- The linear order used to index cochain matrices in `Compute/DiffMatrix.lean` is `Lex (V ⊕ OrderedEdge G)`, placing all vertices before all edges, and ordering edges lexicographically by `(u, v)`.

## 3. Graph Family Indexing

| Graph family | Vertices | Edges | Lean definition | Paper notation |
|---|---|---|---|---|
| Path $P_n$ | $n$ | $n - 1$ | `SimpleGraph.pathGraph n` (`Fin n`) | $P_n$ (`2611.17014v2`) |
| Star $S_n = K_{1,n}$ | **$n + 1$** | **$n$** | `DaniMainkar.starGraph n` (`Fin (n + 1)`) | $S_n$ (`ACJ 1997`, `ABGGLP 2025`) |
| Cycle $C_n$ | $n$ | $n$ | `SimpleGraph.cycleGraph n` (`Fin n`) | $C_n$ |
| Complete $K_n$ | $n$ | $\binom{n}{2}$ | `(⊤ : SimpleGraph (Fin n))` | $K_n$ |
| Disjoint union | $\lvert V_1 \rvert + \lvert V_2 \rvert$ | $\lvert E_1 \rvert + \lvert E_2 \rvert$ | `sumGraph G₁ G₂` on `Lex (V₁ ⊕ V₂)` | $G_1 + G_2$ |
| Induced subgraph | $\lvert S \rvert$ | $\lvert E(G[S]) \rvert$ | `G.induce (S : Set V)` | $G[S]$ |

:::caution[Watch out for `S_n` vs `P_n`]
In `ACJ 1997` and `ABGGLP 2025`, the star graph $S_n$ has **$n + 1$ vertices** (1 hub + $n$ leaves), so $S_2 \cong P_3$ (3 vertices, 2 edges, dimension 5) and $S_3$ has 4 vertices.
:::

## 4. Fibonacci Indexing

Both Mathlib (`Nat.fib`) and `arXiv:2611.17014v2` (Theorem 6.1) use $F_0 = 0, F_1 = 1, F_2 = 1, F_3 = 2, F_4 = 3, F_5 = 5, \dots$:

- $b(P_1, 1) = 2^0 F_3 = 1 \cdot 2 = 2$
- $b(P_2, 1) = 2^1 F_4 = 2 \cdot 3 = 6$
- $b(P_3, 1) = 2^2 F_5 = 4 \cdot 5 = 20$
- $b(P_4, 1) = 2^3 F_6 = 8 \cdot 8 = 64$
- $b(P_5, 1) = 2^4 F_7 = 16 \cdot 13 = 208$
- $b(P_6, 1) = 2^5 F_8 = 32 \cdot 21 = 672$

## 5. `TrivialLieModule` and Universes

Mathlib does not place a global trivial `LieModule R L R` instance on `R` itself (to avoid conflicting with other actions). Instead, use `TrivialLieModule R L R` from `Mathlib.Algebra.Lie.Abelian`. In homological statements wrapping `ModuleCat.{u} R`, `R`, `V`, and `L` share universe `u` so that `cochain R L (TrivialLieModule R L R) n : Type u`.
