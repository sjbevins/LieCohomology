# LieCohomology

> Exported from [`monograph/index.md`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/monograph/index.md)  
> Online: [https://sjbevins.github.io/LieCohomology/](https://sjbevins.github.io/LieCohomology/)  
> Lean `v4.38.0-rc2` · Mathlib `7faef73f` · 109 modules · 2,908 declarations · 0 `sorry`

<!-- Portable Markdown monograph homepage. scripts/compile_monograph.py renders the
     directive blocks below into the editorial splash layout with live repoStats.json. -->

*Formal Mathematics Monograph · Lean v4.38.0-rc2 · Mathlib 7faef73f*

A machine-checked Lean 4 library for Chevalley–Eilenberg Lie algebra cohomology, the Dixmier and Gysin exact sequences, Dani–Mainkar 2-step nilpotent nilmanifolds, and kernel-certified rational computations.
- Stat: `16/16` — Top-level modules verified
- Stat: `109` — Lean modules · 65,669 LOC
- Stat: `2,908` — Audited declarations
- Stat: `0` — sorry · standard axioms only
- [GraphLieDB Explorer](https://sjbevins.github.io/GraphLieDB/)
- [Ring Database Gateway](/LieCohomology/examples/cohomology-rings/)
- [Interactive Explorer](/LieCohomology/examples/explorer/)
- [23-Graph Atlas](/LieCohomology/examples/graph-atlas/)
- [1954–2026 Audit](/LieCohomology/literature/recent-2026/)
- [Theorem Index](/LieCohomology/literature/theorem-index/)

## Portable Monograph Exports

Read, cite, or compile the entire monograph offline — generated deterministically from pure Markdown (`monograph/`) and modular YAML (`theorems/`).

- [Download Full Monograph (.md)](https://sjbevins.github.io/LieCohomology/exports/LieCohomology-Monograph.md)
- [Download Full Monograph (.tex)](https://sjbevins.github.io/LieCohomology/exports/LieCohomology-Monograph.tex)
- [Tier-4 Lean Certificates (JSON)](https://sjbevins.github.io/LieCohomology/data/lean-certs.json)

- **[Architecture & Module DAG](https://sjbevins.github.io/LieCohomology/guide/codebase-map/)** *(Part I · Codebase)*
  Inspect the interactive dependency graph across `ForMathlib/`, `DaniMainkar/`, and `Compute/`, plus conventions, contributing guide, and setup.
  - [Codebase Map →](https://sjbevins.github.io/LieCohomology/guide/codebase-map/)
  - [Getting Started →](https://sjbevins.github.io/LieCohomology/guide/getting-started/)
  - [Contribute Lean PRs →](https://sjbevins.github.io/LieCohomology/guide/contributing-lean/)
- **[Papers & Theorem Index](https://sjbevins.github.io/LieCohomology/literature/theorem-index/)** *(Part II · Literature)*
  Trace every formalized theorem from Chevalley–Eilenberg (1948) and Dixmier (1955) through ABGGLP (2025) and path graphs (`arXiv:2611.17014v2`).
  - [Theorem Index →](https://sjbevins.github.io/LieCohomology/literature/theorem-index/)
  - [Timeline →](https://sjbevins.github.io/LieCohomology/literature/)
  - [Path Graphs →](https://sjbevins.github.io/LieCohomology/literature/path-graphs-2611-17014/)
- **[Graph Cohomology Atlas](https://sjbevins.github.io/LieCohomology/examples/graph-atlas/)** *(Part III · Examples)*
  23 Lean-certified graphs (all 18 on ≤ 4 vertices plus P₅, S₄, C₅, House, and P₆), Dixmier & Gysin walkthroughs, and the Gateway to GraphLieDB.
  - [Atlas (23) →](https://sjbevins.github.io/LieCohomology/examples/graph-atlas/)
  - [GraphLieDB Gateway →](https://sjbevins.github.io/LieCohomology/examples/cohomology-rings/)
  - [Dixmier on P₃ →](https://sjbevins.github.io/LieCohomology/examples/worked-dixmier-p3/)
- **[Exact BigInt Explorer](https://sjbevins.github.io/LieCohomology/examples/explorer/)** *(Part IV · Interactive Lab)*
  Touch-friendly graph and hypergraph editor computing exact rational Betti numbers, bigraded tables, SDR symplectic witnesses, and Lean 4 snippets in your browser.
  - [Launch Explorer →](https://sjbevins.github.io/LieCohomology/examples/explorer/)
  - [GraphLieDB SQL Lab →](https://sjbevins.github.io/GraphLieDB/#/sql)
  - [Rank Certificates →](https://sjbevins.github.io/LieCohomology/examples/rank-certificates/)

## Design at a Glance

Three layered Lean 4 libraries separate upstream Mathlib foundations, literature-driven 2-step nilpotent theory, and zero-axiom kernel computation.

- **Layer 01 · ForMathlib/** | **Upstream-Ready Core** | Extends `Mathlib.Algebra.Lie.Cochain` via Cartan's magic formula `ιₓ d + d ιₓ = Lₓ`, eliminating quadruple-sum proofs for `d² = 0`. Adds Dixmier and Gysin exact sequences, factorial-free cup products via `AlternatingMap.domCoprod`, Künneth, Poincaré duality, and `Matrix.rank_eq_of_cert`.
- **Layer 02 · DaniMainkar/** | **Literature-First Theory** | 2-step nilpotent Lie algebras `L(G)`, weight bigrading, essential cohomology and induced-subgraph decomposition (ABGGLP 2025), classical bounds, Mainkar rigidity, star graphs `Sₙ`, and Sections 3–6 of `arXiv:2611.17014v2` over any `[Field k]`.
- **Layer 03 · Compute/** | **Dual-Layer Computation** | Fast `#eval` Gauss–Jordan RREF over `ℚ` and `𝔽ₚ` paired with zero-extra-axiom kernel-checked rank certificates (`D = LR`, `UDV = Iᵣ`) — no `native_decide` or `bv_decide`.

## Quick Sign-Convention Rosetta Stone

Exact dictionary between Mathlib's alternating-map conventions and the polynomial notation used in ABGGLP (2025) and arXiv:2611.17014v2. See Conventions & Rosetta Stone for the full reference.

| Concept | Mathlib / Lean (`LieModule.Cohomology`) | Papers (`ABGGLP 2025`, `2611.17014v2`) |
|---|---|---|
| **Cochains** | `L [⋀^Fin n]→ₗ[R] M` (`AlternatingMap`) | Skew-symmetric polynomials in *xᵢ\*, xⱼ,ₖ\** |
| **Differential** | `(d₁ f)(x, y) = ⁅x, f y⁆ - ⁅y, f x⁆ - f ⁅x, y⁆` | `Q = ∑ xᵢ* xⱼ* ∂/∂xᵢ,ⱼ*` over `i < j, {i,j} ∈ E` |
| **Trivial-coeff sign** | **`d = -Q`** (`d₁ f(xᵢ, xⱼ) = -f(xᵢ,ⱼ)`) | **`Q(xᵢ,ⱼ*) = +xᵢ* xⱼ*`** |
| **Star graph Sₙ** | `starGraph n : SimpleGraph (Fin (n + 1))` | *n + 1* vertices, *n* edges (ACJ 1997, ABGGLP 2025) |
| **Path graph Pₙ** | `SimpleGraph.pathGraph n : SimpleGraph (Fin n)` | *n* vertices, *n − 1* edges (`2611.17014v2`) |
| **Fibonacci Fₙ** | `Nat.fib n` (*F₀ = 0, F₁ = 1*) | *F₀ = 0, F₁ = 1*; *b(Pₙ, 1) = 2ⁿ⁻¹ Fₙ₊₂* |

## Verification Status (CI Passing · 0 sorry)

On branch `ai-formalization`, all **16/16 top-level modules** (**109 Lean modules**, **2,908 audited declarations**, standard axioms `propext`, `Classical.choice`, `Quot.sound` only) are verified with **0 `sorry`** and green GitHub Actions CI (`mk_all --check`, `lake build --wfail`, `lake test`, `lake lint`, and automated theorem-ref auditing via `scripts/audit_lean_pr.py`). The `main` branch preserves the original tutor-mode scaffold baseline.
