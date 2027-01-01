---
title: Cohomology Ring Database (GraphLieDB Gateway)
description: Gateway connecting LieCohomology's Tier-4 Lean 4 kernel certificates to the standalone GraphLieDB canonical database and DuckDB-WASM SQL Lab.
slug: examples/cohomology-rings
---

The canonical finite-graph cohomology ring database — exact `ℚ` ring tables, full graph Laplacian and adjacency spectra, DuckDB-WASM SQL Lab, Open Frontier bounties, and side-by-side comparison workbench — now lives in its own dedicated companion repository and web app: **[`sjbevins/GraphLieDB`](https://github.com/sjbevins/GraphLieDB)**.

Separating the two repositories keeps `LieCohomology` focused on **machine-checked Lean 4 proofs** and this **portable Markdown/LaTeX monograph**, while letting `GraphLieDB` scale to **all 13,598 non-isomorphic graphs on $n \le 8$** with fast columnar Parquet queries and community-submitted computational certificates.

## Launch GraphLieDB

:::cards
::::card{kicker="Catalog" title="Browse Catalog" href="https://sjbevins.github.io/GraphLieDB/#/browse"}
Faceted LMFDB-style search over canonical `DM-n-rank` graphs, class flags, spectral ranges, torsion, granularity, and Trust Tiers 0–4.
::::

::::card{kicker="DuckDB-WASM" title="SQL Lab" href="https://sjbevins.github.io/GraphLieDB/#/sql"}
Run live SQL queries directly in your browser over `catalog.parquet`, `spectra.parquet`, and `bigraded.parquet` with scatter and histogram plots.
::::

::::card{kicker="Open Problems" title="Frontier & Bounties" href="https://sjbevins.github.io/GraphLieDB/#/frontier"}
Inspect unclaimed dense $n = 8$ computational targets, Tier-4 Lean certification bounties, live conjecture tallies, and contributor attribution.
::::

::::card{kicker="Side by Side" title="Compare Workbench" href="https://sjbevins.github.io/GraphLieDB/#/compare?ids=DM-4-9,DM-4-10"}
Compare 2–4 graphs head to head: overlaid Laplacian spectra, Betti/Essential/Indecomposable profiles, bigraded heatmaps, and invariant diffs.
::::
:::

Direct entry points also exist for permanent dossiers (for example, [`DM-5-21` ($K_{2,3}$, smallest non-granular graph)](https://sjbevins.github.io/GraphLieDB/#/graph/DM-5-21) and [`DM-4-10` ($K_4$, first non-log-concave graph)](https://sjbevins.github.io/GraphLieDB/#/graph/DM-4-10)) and the [CLI & submission guide](https://sjbevins.github.io/GraphLieDB/#/contribute).

## Tier-4 Cross-Certification (`lean-certs.json`)

Every Lean 4 kernel certificate in `LieCohomology` is exported deterministically by `scripts/audit_lean_pr.py --write-certs` into a machine-readable JSON feed published with this site:

- **Live feed:** [`/LieCohomology/data/lean-certs.json`](/LieCohomology/data/lean-certs.json)
- **Local verified Atlas:** [23-Graph Cohomology Atlas](/LieCohomology/examples/graph-atlas/)
- **Interactive small-graph editor:** [Exact BigInt Explorer](/LieCohomology/examples/explorer/)

`GraphLieDB`'s compiler ingests `lean-certs.json` to promote matching canonical graphs to **Trust Tier 4 (Lean 4 Kernel Certified)** — the top rung of the 5-tier ladder:

| Tier | Meaning | Verification |
|---:|---|---|
| **0** | Structural, graph-theoretic, spectral & Lie/Menet invariants | Exact/dual checks in `gldb verify` |
| **1** | Exact Betti, essential, bigraded, granularity & torsion sweep | Dual prime agreement + Poincaré duality |
| **2** | Exact $\mathbb{Q}$ cohomology ring invariants | CRT rational reconstruction + duality |
| **3** | Full explicit $\mathbb{Q}$ cup-product table (`.json.gz`) | Cocycle, coboundary & graded-commutativity gates |
| **4** | **Lean 4 kernel certified** | `LieCohomology` `AuditDecls.lean` — `propext`, `Classical.choice`, `Quot.sound` only |

### What Is Currently Certified at Tier 4

- **23 finite graphs** from `LieCohomology/Compute/AtlasCerts/` — all 18 graphs on $|V| \le 4$ plus $P_5$, $S_4$, $C_5$, House, and $P_6$ — each matched by canonical `graph6` isomorphism and verified against its compiled Lean theorem name, field hypothesis, and standard axioms only.
- **5 infinite families** certified symbolically for all $n$:
  - Path graphs $P_n$ — `pathTotalBetti_eq_fib`, `pathEssPoincarePoly_rec`, `pathPoincarePoly_rec`, `pathBetti_saddlePoint_asymptotic`
  - Star graphs $S_n$ — `bettiNumber_starGraph`, `totalBetti_starGraph`, `essentialBetti_starGraph`
  - Complete graphs $K_n$ — `bettiNumber_completeGraph_two`, `bettiNumber_completeGraph_three`, `hasSymplecticForm_completeGraph_iff`
  - Cycle graphs $C_n$ — `totalBetti_cycleGraph_bounds`, `bettiNumber_cycleGraph_two`, `hasSymplecticForm_cycleGraph`
  - Edgeless graphs $nK_1$ — `bettiNumber_bot`

## Contributing New Tier-4 Certificates

To upgrade additional `GraphLieDB` graphs to Tier 4, prove their `RankCert` certificate in Lean 4 (no `native_decide`, no `bv_decide`, no `sorry`) and open a PR following [Contributing Lean Proofs & Notes](/LieCohomology/guide/contributing-lean/). Once merged, CI regenerates `lean-certs.json` automatically for `GraphLieDB` to ingest.
