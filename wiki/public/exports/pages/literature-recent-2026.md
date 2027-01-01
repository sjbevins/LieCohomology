# 1954–2026 Literature Audit & Recent Preprints

> Exported from [`monograph/literature/recent-2026.md`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/monograph/literature/recent-2026.md)  
> Online: [https://sjbevins.github.io/LieCohomology/literature/recent-2026/](https://sjbevins.github.io/LieCohomology/literature/recent-2026/)  
> Lean `v4.38.0-rc2` · Mathlib `7faef73f` · 109 modules · 2,908 declarations · 0 `sorry`

This page maintains a complete, searchable audit of the research literature surrounding Chevalley–Eilenberg cohomology of 2-step nilpotent (graph and hypergraph) Lie and $L_\infty$-algebras, spanning **Nomizu (1954)** through **December 31, 2026**.

Status badges distinguish results **verified in Lean 4** (zero `sorry`, standard axioms only), **partially formalized** modules under active expansion, **open / roadmap** targets, and **adjacent / background** works.

> **Synced status:** Both computational findings (now canonically hosted in [`GraphLieDB`](https://sjbevins.github.io/GraphLieDB/)) and the Lean library (**109 modules / 2,908 declarations**, standard axioms only, 0 warnings) are integrated below.

## Complete Coverage Matrix (1954–2026)

> *Interactive component `LiteratureCoverageMatrix` — explore live at [https://sjbevins.github.io/LieCohomology/literature/recent-2026/](https://sjbevins.github.io/LieCohomology/literature/recent-2026/).*

## Highlights of December 2026 Preprints

### Path Graphs — arXiv:2611.17014v2

Aldi, Bevins, Chatzitheodoridis, Da Silva, Frias, and Mejía Gómez establish the complete Poincaré polynomial theory for path graphs $P_n$, culminating in $b(P_n, 1) = 2^{n-1} F_{n+2}$, the sharp diameter lower bound $b(G, 1) \ge 2^{\operatorname{diam}(G)} F_{\operatorname{diam}(G)+3}$, and the Gaussian saddle-point asymptotic (Thm. 6.4). All **17/17 theorems** are verified over an arbitrary field `k` in `LieCohomology/DaniMainkar/PathGraphs/`. See the [interactive Path Graphs companion](https://sjbevins.github.io/LieCohomology/literature/path-graphs-2611-17014/).

### Granularity & Cycles — Hanlon–Moon–Park (arXiv:2612.37901v1)

Introduces the **granularity** property for graph Lie algebra cohomology and investigates whether cycles $C_n$ are universally granular. The [GraphLieDB database](https://sjbevins.github.io/GraphLieDB/) (see our [local Gateway](https://sjbevins.github.io/LieCohomology/examples/cohomology-rings/)) confirms **all 7/7 cycles $C_3 \dots C_9$ are granular** (up to $b(C_9, 1) = 39{,}084$), all **18/18** graphs on $n \le 4$ are granular, and identifies the exact smallest non-granular graphs: **$K_{2,3}$ (`DM-5-21`)** and **Butterfly (`DM-5-24`)**, plus the smallest non-granular tree **$\mathrm{DoubleStar}_{2,2}$ (`DM-6-24`)**.

### Invariant Forms & Deformations — Menet (arXiv:2612.26226v2, arXiv:2612.33761v1)

Studies invariant symmetric forms (dimension $\binom{|V|+1}{2} + t(G)$, where $t(G)$ is the triangle count) and second-degree / deformation dimensions $HL^2(\mathfrak{n}_G, k) = |V|^2 + |E| + \sum_{v \in V} \binom{\deg v}{2}$ for Dani–Mainkar graph Lie algebras — computed for every entry in [GraphLieDB](https://sjbevins.github.io/GraphLieDB/).

### Additional 2026 Papers Tracked

- **Barrionuevo–Tirao–Vera** ([`arXiv:2604.24638v1`](https://arxiv.org/abs/2604.24638)) — April 2026 preprint in the nilpotent Lie algebra cohomology lineage.
- **Mizoguchi** ([`arXiv:2610.25883v1`](https://arxiv.org/abs/2610.25883)) — October 2026 preprint on graph/nilpotent Lie algebra invariants.
- **Aldi–Gharibian–Rudolph** ([`arXiv:2612.20269v1`](https://arxiv.org/abs/2612.20269)) — December 2026 preprint establishing the QSAT Lie algebra dictionary; **verified in Lean 4** (`DaniMainkar/Literature/QSATDictionary.lean`: `QsatLieAlg`, `qsatBasicCohomDualEquivSatisfying`, `qsatBasicCohom_nontrivial_iff_satisfiable`, over any `[Field k]`).
