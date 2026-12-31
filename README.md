# LieCohomology

[![Verify](https://github.com/sjbevins/LieCohomology/actions/workflows/ci.yml/badge.svg)](https://github.com/sjbevins/LieCohomology/actions/workflows/ci.yml)
[![Wiki](https://img.shields.io/badge/Wiki-GitHub_Pages-indigo)](https://sjbevins.github.io/LieCohomology/)
![Lean v4.38.0-rc2](https://img.shields.io/badge/Lean-v4.38.0--rc2-blue)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-green.svg)](LICENSE)

Lean 4 formalization of **Chevalley–Eilenberg Lie algebra cohomology**, the **Dixmier and Gysin
exact sequences**, **Dani–Mainkar 2-step nilpotent Lie algebras** attached to finite simple graphs,
classical and recent literature results (including essential cohomology and
[`arXiv:2611.17014v2`](https://arxiv.org/abs/2611.17014) on path graphs), and a dual-layer
computational engine (`#eval` exploration over `ℚ`/`ZMod p` paired with zero-extra-axiom
kernel-checked rank certificates), built on Mathlib `master` (`v4.38.0-rc2`).

General results live under `ForMathlib/` at the exact paths they would occupy upstream in Mathlib.

## Documentation & Interactive Monograph Wiki

The **Academic Monograph wiki** lives under `wiki/` (built with **Astro Starlight**, React, and
KaTeX, optimized for iPhone, iPhone Duo foldables, and desktop) and deploys automatically to
GitHub Pages at **[sjbevins.github.io/LieCohomology](https://sjbevins.github.io/LieCohomology/)**
via `.github/workflows/pages.yml`:

- **[Codebase Map & Interactive Module DAG](wiki/src/content/docs/guide/codebase-map.mdx)** and **[Conventions & Rosetta Stone](wiki/src/content/docs/guide/conventions.mdx)** (`d = -Q`, `starGraph n` vs `pathGraph n`, `Nat.fib`)
- **[Searchable Theorem-to-Lean Index](wiki/src/content/docs/literature/theorem-index.mdx)** and **[Path Graphs Companion (`arXiv:2611.17014v2`)](wiki/src/content/docs/literature/path-graphs-2611-17014.mdx)**
- **[Interactive 23-Graph Cohomology Atlas](wiki/src/content/docs/examples/graph-atlas.mdx)** (all 18 graphs on ≤ 4 vertices + `P_5, P_6, S_4, C_5`, House)
- **[Worked Dixmier & Gysin on `P_3`](wiki/src/content/docs/examples/worked-dixmier-p3.mdx)** and **[Touch-First Interactive Explorer](wiki/src/content/docs/examples/explorer.mdx)**

## Repository Layout

```text
LieCohomology/              # Verified 0-sorry library (16/16 top-level modules, 40 modules)
Experimental/               # Workbench directory (empty; reserved for future research)
├── ForMathlib/
│   ├── Algebra/Lie/Cohomology/
│   │   ├── Basic.lean      # cochain, interiorProduct, lieDeriv, ceDifferential
│   │   ├── LowDegree.lean  # Comparison with Mathlib.Algebra.Lie.Cochain (d₁₂, d₂₃)
│   │   ├── CartanMagic.lean# Cartan magic formula, d² = 0, CochainComplex, cohomology, pullback
│   │   ├── Dixmier.lean    # Codimension-1 ideal short/long exact sequence (δ = L_X)
│   │   ├── Gysin.lean      # 1D central ideal short/long exact sequence
│   │   └── CupProduct.lean # Cup product via domCoprod, graded Leibniz, comm, assoc
│   └── LinearAlgebra/Matrix/
│       └── RankCert.lean   # Matrix.rank_eq_of_cert (zero-extra-axiom rank certificate)
├── DaniMainkar/
│   ├── Basic.lean          # OrderedEdge, DaniMainkar R G, LieRing/Algebra, basis, isoEquiv, lift
│   ├── Grading.lean        # Weight grading on DaniMainkar and weight-graded cochains C^{p,w}
│   ├── ExactSeqs.lean      # Vertex-deletion (Dixmier) and edge-deletion (Gysin) specializations
│   ├── Examples.lean       # P_n, K_n, C_n, and small concrete graphs (P_3, K_3, C_4)
│   ├── Essential.lean      # Essential cohomology H•(G), induced-subgraph decomposition (ABGGLP 2025)
│   ├── Literature.lean     # Hub re-exporting 11 submodules under Literature/
│   ├── Literature/         # Common, LowDegreeWt, LowDegree, PoincareDuality, Symplectic,
│   │                       # RigidityDeriv, Rigidity, BooleanLattice, StarBool, StarGraphs, TiraoBound
│   └── PathGraphs.lean     # Hub re-exporting 12 submodules under PathGraphs/ (arXiv:2611.17014v2)
│   └── PathGraphs/         # Defs, Exterior, Diff, TopSplit, Bridge, Operators, EssDixmier,
│                           # OperatorRelations, OpDInjective, EssRecursion, EssPoly, TotalPoly
└── Compute/
    ├── DiffMatrix.lean     # Differential matrices D_p, weight blocks, bridge & Betti formula
    └── RREF.lean           # Computable RREF (ℚ / ZMod p), certs, Poincaré poly, Dixmier θ_X
Audit.lean                  # Transitive axiom & import audit run by `lake test`
scripts/sync_wiki_data.py   # Syncs Lean module/LOC stats into wiki/src/data/repoStats.json
wiki/                       # Astro Starlight monograph wiki (React, KaTeX, mobile & Duo UX)
```

## Module Status (16/16 top-level modules verified)

On branch `ai-formalization`, all **16/16 top-level modules** (40 modules, 1,187 verified
declarations, standard axioms only) are promoted and verified with zero `sorry` under
`LieCohomology/`. Branch `main` preserves the original tutor-mode scaffold baseline.
`Experimental/` is currently empty of `.lean` files and remains reserved for future work (such as
Theorem 6.4 saddle-point asymptotics from `arXiv:2611.17014v2`).

| Module | Scope | Status |
|---|---|---|
| `ForMathlib/Algebra/Lie/Cohomology/Basic.lean` | Cochains, `ι_x`, `L_x`, `d_n` | Verified |
| `ForMathlib/Algebra/Lie/Cohomology/LowDegree.lean` | Comparison with `d₁₂`, `d₂₃` | Verified |
| `ForMathlib/Algebra/Lie/Cohomology/CartanMagic.lean` | Cartan magic, `d² = 0`, `ceCohomology` | Verified |
| `ForMathlib/Algebra/Lie/Cohomology/Dixmier.lean` | Codim-1 Dixmier LES (`δ = L_X`) | Verified |
| `ForMathlib/Algebra/Lie/Cohomology/Gysin.lean` | 1D central Gysin LES | Verified |
| `ForMathlib/Algebra/Lie/Cohomology/CupProduct.lean` | Cup product via `domCoprod` | Verified |
| `ForMathlib/LinearAlgebra/Matrix/RankCert.lean` | `Matrix.rank_eq_of_cert` | Verified |
| `DaniMainkar/Basic.lean` | Definition, nilpotency, basis, `isoEquiv`, `lift` | Verified |
| `DaniMainkar/Grading.lean` | Weight bigrading `C^{p,w}` | Verified |
| `DaniMainkar/ExactSeqs.lean` | Vertex & edge deletion | Verified |
| `DaniMainkar/Examples.lean` | `P_n`, `K_n`, `C_n`, `P_3`, `K_3`, `C_4` | Verified |
| `DaniMainkar/Essential.lean` | Essential cohomology & ABGGLP decomposition | Verified |
| `DaniMainkar/Literature.lean` | Classical results (1954–2025) & stars `S_n` (11 submodules) | Verified |
| `DaniMainkar/PathGraphs.lean` | `arXiv:2611.17014v2` Sections 3–6 (12 submodules, any `[Field k]`) | Verified |
| `Compute/DiffMatrix.lean` | Differential matrices & Betti bridge | Verified |
| `Compute/RREF.lean` | Computable RREF & `#eval` helpers | Verified |

Status progression: **Experimental scaffold** → **Verified** (promoted 1-to-1 into
`LieCohomology/`) → **Upstreamed** (merged into Mathlib).

## Quick Start

Fetch prebuilt Mathlib artifacts (**never** build Mathlib from source):

```sh
lake exe cache get
lake build --wfail
lake test
lake exe mk_all --check --lib LieCohomology
lake lint
```

Preview the wiki locally:

```sh
cd wiki
npm install
npm run dev
```

## Dependencies

| | Version |
|---|---|
| Lean | `v4.38.0-rc2` (`lean-toolchain`) |
| Mathlib | `7faef73fd8548ff4cb7144a89b8efa8794b1faff` (pinned in `lakefile.toml` / `lake-manifest.json`) |

## Contributing & Upstreaming

See [CONTRIBUTING.md](CONTRIBUTING.md), [Architecture](wiki/src/content/docs/guide/architecture.mdx), and
[Roadmap & Master Plan](wiki/src/content/docs/guide/roadmap.mdx).

## License

Licensed under the [Apache License, Version 2.0](LICENSE) (matching Mathlib).
