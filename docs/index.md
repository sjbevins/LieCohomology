# LieCohomology Wiki

Welcome to the documentation, literature companion, and worked-example atlas for **LieCohomology** —
a Lean 4 formalization of Chevalley–Eilenberg Lie algebra cohomology, the Dixmier and Gysin exact
sequences, Dani–Mainkar 2-step nilpotent Lie algebras, and kernel-certified cohomology computations,
built on Mathlib `master` (`v4.38.0-rc2`).

<div class="grid cards" markdown>

-   **Codebase Guide**

    Navigate all 16 top-level Lean modules (40 modules total), explore the `Literature/` and `PathGraphs/`
    submodules, and translate effortlessly between Mathlib and the literature.

    [:octicons-arrow-right-24: Codebase Map](guide/codebase-map.md) ·
    [:octicons-arrow-right-24: Getting Started](guide/getting-started.md) ·
    [:octicons-arrow-right-24: Conventions](guide/conventions.md)

-   **Literature & Theorem Index**

    Annotated guide to 15+ foundational and recent papers (1954–2026), with a complete companion
    guide to [`arXiv:2611.17014v2`](https://arxiv.org/abs/2611.17014) and a theorem-to-Lean index.

    [:octicons-arrow-right-24: Theorem Index](literature/theorem-index.md) ·
    [:octicons-arrow-right-24: Path Graphs (2611.17014)](literature/path-graphs-2611-17014.md)

-   **Worked Examples & Graph Atlas**

    Complete cohomology atlas for all 18 graphs on \(\le 4\) vertices plus \(P_5, P_6, S_4, C_5\),
    full hand/matrix Dixmier & Gysin walkthroughs on \(P_2\) and \(P_3\), and rank certificates.

    [:octicons-arrow-right-24: Graph Atlas](examples/graph-atlas.md) ·
    [:octicons-arrow-right-24: Dixmier on P₃](examples/worked-dixmier-p3.md)

-   **Interactive Explorer**

    Click vertices and edges in the browser to compute exact rational Betti numbers, essential
    Betti numbers, bigraded tables \(H^{p,w}\), symplectic status, bounds, and Lean 4 snippets.

    [:octicons-arrow-right-24: Open Explorer](examples/explorer.md)

</div>

## Project Design at a Glance

1. **Upstream-ready Mathlib core (`ForMathlib/`):** general Chevalley–Eilenberg cohomology extending
   `Mathlib.Algebra.Lie.Cochain` in place, proved via Cartan's magic formula
   \(\iota_x d + d \iota_x = \mathcal{L}_x\) (no quadruple-sum grinding for \(d^2 = 0\)), plus the
   Dixmier codimension-1 exact sequence, the Gysin central-line exact sequence, the cup product via
   `AlternatingMap.domCoprod`, and `Matrix.rank_eq_of_cert`.
2. **Literature-first Dani–Mainkar library (`DaniMainkar/`):** 2-step nilpotent Lie algebras
   \(\mathcal{L}(G)\), weight bigrading, essential cohomology \(\mathcal{H}^\bullet(G)\) and
   induced-subgraph decomposition (ABGGLP 2025), classical bounds and star graphs, and the full
   formalization of path graphs (`arXiv:2611.17014v2`, Sections 3–6) over any field `k`.
3. **Dual-layer computation (`Compute/`):** fast `#eval` Gauss–Jordan RREF over \(\mathbb{Q}\) and
   \(\mathbb{F}_p\) paired with zero-extra-axiom kernel-checked rank certificates \(D = LR\),
   \(UDV = I_r\) (no `native_decide`).

## Quick Sign-Convention Cheat Sheet

| Concept | Mathlib / Lean (`LieModule.Cohomology`) | Papers (`ABGGLP 2025`, `2611.17014v2`) |
|---|---|---|
| Cochains | `L [⋀^Fin n]→ₗ[R] M` (`AlternatingMap`) | Skew-symmetric polynomials in \(x_i^*, x_{j,k}^*\) |
| Differential | `(d₁ f)(x, y) = ⁅x, f y⁆ - ⁅y, f x⁆ - f ⁅x, y⁆` | \(Q = \sum_{i<j, \{i,j\} \in E} x_i^* x_j^* \frac{\partial}{\partial x_{i,j}^*}\) |
| Trivial-coeff sign | **`d = -Q`** (`d₁ f(xᵢ, xⱼ) = -f(xᵢ,ⱼ)`) | **`Q(x_{i,j}^*) = +x_i^* x_j^*`** |
| Star graph \(S_n\) | `starGraph n : SimpleGraph (Fin (n + 1))` | \(n + 1\) vertices, \(n\) edges (`ACJ 1997`, `ABGGLP 2025`) |
| Path graph \(P_n\) | `SimpleGraph.pathGraph n : SimpleGraph (Fin n)` | \(n\) vertices, \(n - 1\) edges (`2611.17014v2`) |
| Fibonacci `F_n` | `Nat.fib n` (`F_0 = 0, F_1 = 1`) | \(F_0 = 0, F_1 = 1\); \(b(P_n, 1) = 2^{n-1} F_{n+2}\) |

See [Conventions & Rosetta Stone](guide/conventions.md) for the full dictionary.

## Current Status

On branch `ai-formalization`, all **16/16 top-level modules** (**40 modules**, **1,187
declarations**, standard axioms only) are verified with zero `sorry` under `LieCohomology/` on
Lean `v4.38.0-rc2` / Mathlib `7faef73f`. The `Experimental/` workbench is currently empty of
`.lean` files (reserved for future research such as Theorem 6.4 saddle-point asymptotics). Branch
`main` preserves the original tutor-mode scaffold baseline.
