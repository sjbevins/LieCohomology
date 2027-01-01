---
title: LieCohomology
description: Lean 4 formalization of Chevalley–Eilenberg Lie algebra cohomology, Dixmier & Gysin exact sequences, and Dani–Mainkar nilmanifolds.
template: splash
editUrl: false
layout: monograph-home
head:
  - tag: title
    content: LieCohomology — Formalized Lie Algebra Cohomology
---

<!-- Portable Markdown monograph homepage. scripts/compile_monograph.py renders the
     directive blocks below into the editorial splash layout with live repoStats.json. -->

:::hero{eyebrow="Formal Mathematics Monograph · Lean {{repoStats.leanVersion}} · Mathlib {{repoStats.mathlibRev}}" title="LieCohomology"}
A machine-checked Lean 4 library for Chevalley–Eilenberg Lie algebra cohomology, the Dixmier and Gysin exact sequences, Dani–Mainkar 2-step nilpotent nilmanifolds, and kernel-certified rational computations.

- Stat: `{{repoStats.topLevelModules}}/{{repoStats.topLevelModules}}` — Top-level modules verified
- Stat: `{{repoStats.totalModules}}` — Lean modules · {{repoStats.totalLoc | number}} LOC
- Stat: `{{repoStats.verifiedDeclarations | number}}` — Audited declarations
- Stat: `{{repoStats.sorryCount}}` — sorry · standard axioms only

- [GraphLieDB Explorer](https://sjbevins.github.io/GraphLieDB/) {.primary}
- [Ring Database Gateway](/LieCohomology/examples/cohomology-rings/)
- [Interactive Explorer](/LieCohomology/examples/explorer/)
- [23-Graph Atlas](/LieCohomology/examples/graph-atlas/)
- [1954–2026 Audit](/LieCohomology/literature/recent-2026/)
- [Theorem Index](/LieCohomology/literature/theorem-index/)
:::

:::exports{title="Portable Monograph Exports"}
Read, cite, or compile the entire monograph offline — generated deterministically from pure Markdown (`monograph/`) and modular YAML (`theorems/`).

- [Download Full Monograph (.md)](/LieCohomology/exports/LieCohomology-Monograph.md)
- [Download Full Monograph (.tex)](/LieCohomology/exports/LieCohomology-Monograph.tex)
- [Tier-4 Lean Certificates (JSON)](/LieCohomology/data/lean-certs.json)
:::

:::cards
::::card{kicker="Part I · Codebase" title="Architecture & Module DAG" href="/LieCohomology/guide/codebase-map/"}
Inspect the interactive dependency graph across `ForMathlib/`, `DaniMainkar/`, and `Compute/`, plus conventions, contributing guide, and setup.

- [Codebase Map →](/LieCohomology/guide/codebase-map/)
- [Getting Started →](/LieCohomology/guide/getting-started/)
- [Contribute Lean PRs →](/LieCohomology/guide/contributing-lean/)
::::

::::card{kicker="Part II · Literature" title="Papers & Theorem Index" href="/LieCohomology/literature/theorem-index/"}
Trace every formalized theorem from Chevalley–Eilenberg (1948) and Dixmier (1955) through ABGGLP (2025) and path graphs (`arXiv:2611.17014v2`).

- [Theorem Index →](/LieCohomology/literature/theorem-index/)
- [Timeline →](/LieCohomology/literature/)
- [Path Graphs →](/LieCohomology/literature/path-graphs-2611-17014/)
::::

::::card{kicker="Part III · Examples" title="Graph Cohomology Atlas" href="/LieCohomology/examples/graph-atlas/"}
23 Lean-certified graphs (all 18 on ≤ 4 vertices plus P₅, S₄, C₅, House, and P₆), Dixmier & Gysin walkthroughs, and the Gateway to GraphLieDB.

- [Atlas (23) →](/LieCohomology/examples/graph-atlas/)
- [GraphLieDB Gateway →](/LieCohomology/examples/cohomology-rings/)
- [Dixmier on P₃ →](/LieCohomology/examples/worked-dixmier-p3/)
::::

::::card{kicker="Part IV · Interactive Lab" title="Exact BigInt Explorer" href="/LieCohomology/examples/explorer/"}
Touch-friendly graph and hypergraph editor computing exact rational Betti numbers, bigraded tables, SDR symplectic witnesses, and Lean 4 snippets in your browser.

- [Launch Explorer →](/LieCohomology/examples/explorer/)
- [GraphLieDB SQL Lab →](https://sjbevins.github.io/GraphLieDB/#/sql)
- [Rank Certificates →](/LieCohomology/examples/rank-certificates/)
::::
:::

:::section{title="Design at a Glance" lead="Three layered Lean 4 libraries separate upstream Mathlib foundations, literature-driven 2-step nilpotent theory, and zero-axiom kernel computation."}
::::pillars
- **Layer 01 · ForMathlib/** | **Upstream-Ready Core** | Extends `Mathlib.Algebra.Lie.Cochain` via Cartan's magic formula `ιₓ d + d ιₓ = Lₓ`, eliminating quadruple-sum proofs for `d² = 0`. Adds Dixmier and Gysin exact sequences, factorial-free cup products via `AlternatingMap.domCoprod`, Künneth, Poincaré duality, and `Matrix.rank_eq_of_cert`.
- **Layer 02 · DaniMainkar/** | **Literature-First Theory** | 2-step nilpotent Lie algebras `L(G)`, weight bigrading, essential cohomology and induced-subgraph decomposition (ABGGLP 2025), classical bounds, Mainkar rigidity, star graphs `Sₙ`, and Sections 3–6 of `arXiv:2611.17014v2` over any `[Field k]`.
- **Layer 03 · Compute/** | **Dual-Layer Computation** | Fast `#eval` Gauss–Jordan RREF over `ℚ` and `𝔽ₚ` paired with zero-extra-axiom kernel-checked rank certificates (`D = LR`, `UDV = Iᵣ`) — no `native_decide` or `bv_decide`.
::::
:::

:::section{title="Quick Sign-Convention Rosetta Stone" lead="Exact dictionary between Mathlib's alternating-map conventions and the polynomial notation used in ABGGLP (2025) and arXiv:2611.17014v2. See Conventions & Rosetta Stone for the full reference."}
| Concept | Mathlib / Lean (`LieModule.Cohomology`) | Papers (`ABGGLP 2025`, `2611.17014v2`) |
|---|---|---|
| **Cochains** | `L [⋀^Fin n]→ₗ[R] M` (`AlternatingMap`) | Skew-symmetric polynomials in *xᵢ\*, xⱼ,ₖ\** |
| **Differential** | `(d₁ f)(x, y) = ⁅x, f y⁆ - ⁅y, f x⁆ - f ⁅x, y⁆` | `Q = ∑ xᵢ* xⱼ* ∂/∂xᵢ,ⱼ*` over `i < j, {i,j} ∈ E` |
| **Trivial-coeff sign** | **`d = -Q`** (`d₁ f(xᵢ, xⱼ) = -f(xᵢ,ⱼ)`) | **`Q(xᵢ,ⱼ*) = +xᵢ* xⱼ*`** |
| **Star graph Sₙ** | `starGraph n : SimpleGraph (Fin (n + 1))` | *n + 1* vertices, *n* edges (ACJ 1997, ABGGLP 2025) |
| **Path graph Pₙ** | `SimpleGraph.pathGraph n : SimpleGraph (Fin n)` | *n* vertices, *n − 1* edges (`2611.17014v2`) |
| **Fibonacci Fₙ** | `Nat.fib n` (*F₀ = 0, F₁ = 1*) | *F₀ = 0, F₁ = 1*; *b(Pₙ, 1) = 2ⁿ⁻¹ Fₙ₊₂* |
:::

:::banner{title="Verification Status" badge="CI Passing · 0 sorry"}
On branch `{{repoStats.branch}}`, all **{{repoStats.topLevelModules}}/{{repoStats.topLevelModules}} top-level modules** (**{{repoStats.totalModules}} Lean modules**, **{{repoStats.verifiedDeclarations | number}} audited declarations**, standard axioms `propext`, `Classical.choice`, `Quot.sound` only) are verified with **{{repoStats.sorryCount}} `sorry`** and green GitHub Actions CI (`mk_all --check`, `lake build --wfail`, `lake test`, `lake lint`, and automated theorem-ref auditing via `scripts/audit_lean_pr.py`). The `main` branch preserves the original tutor-mode scaffold baseline.
:::
