# Roadmap & Master Plan

> Exported from [`monograph/guide/roadmap.md`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/monograph/guide/roadmap.md)  
> Online: [https://sjbevins.github.io/LieCohomology/guide/roadmap/](https://sjbevins.github.io/LieCohomology/guide/roadmap/)  
> Lean `v4.38.0-rc2` · Mathlib `7faef73f` · 109 modules · 2,908 declarations · 0 `sorry`

All **16/16 top-level baseline modules** plus **Phases 1–6 (Waves 6–11)** (**109 modules**, **2,908 declarations**) are verified with zero `sorry` on branch `ai-formalization` (`main` preserves the original tutor-mode scaffolds). Below is the complete verified status plus our **Phases 0–6 attack plan**.

## Verified Baseline (16/16 Top-Level Modules)

| Module (`LieCohomology/`) | Status | Core milestones |
|---|---|---|
| `ForMathlib/Algebra/Lie/Cohomology/Basic.lean` | Verified | `removeTwo`, `cochain`, `interiorProduct`, `lieDeriv`, `ceDifferential` |
| `ForMathlib/Algebra/Lie/Cohomology/LowDegree.lean` | Verified | Equivalences with `oneCochain`, `twoCochain`, `d₁₂`, `d₂₃` |
| `ForMathlib/Algebra/Lie/Cohomology/CartanMagic.lean` | Verified | Cartan magic formula, $d^2 = 0$, `ceCochainComplex`, `ceCohomology`, `pullbackHom` |
| `ForMathlib/Algebra/Lie/Cohomology/Dixmier.lean` | Verified | Codim-1 splitting, short exact sequence, connecting map $\mathcal{L}_X$ |
| `ForMathlib/Algebra/Lie/Cohomology/Gysin.lean` | Verified | 1D central ideal splitting, short exact sequence of complexes |
| `ForMathlib/Algebra/Lie/Cohomology/CupProduct.lean` | Verified | `cupProduct` via `domCoprod`, graded Leibniz, comm, assoc |
| `ForMathlib/LinearAlgebra/Matrix/RankCert.lean` | Verified | `Matrix.rank_eq_of_cert` (zero-extra-axiom rank certificate) |
| `DaniMainkar/Basic.lean` | Verified | `OrderedEdge`, `DaniMainkar R G`, 2-step nilpotency, basis, `isoEquiv`, `lift` |
| `DaniMainkar/Grading.lean` | Verified | Weight grading `weightCochain`, preservation under $d$ |
| `DaniMainkar/ExactSeqs.lean` | Verified | Vertex-deletion (Dixmier) and edge-deletion (Gysin) specializations |
| `DaniMainkar/Examples.lean` | Verified | $P_n, K_n, C_n, P_3, K_3, C_4$ |
| `DaniMainkar/Essential.lean` | Verified | Essential cohomology $\mathcal{H}^\bullet(G)$, ABGGLP Thm. 20, Euler char |
| `DaniMainkar/Literature.lean` (33 submodules) | Verified | $b_0, b_1, b_2, b_3$, duality, symplectic, contact, rigidity, stars $S_n$, Tirao, AGGHK, HMP granularity, Menet, QSAT |
| `DaniMainkar/PathGraphs.lean` (15 submodules) | Verified | Complete `arXiv:2611.17014v2` Sections 3–6 (17 theorems, incl. Thm. 6.4, over any `[Field k]`) |
| `Compute/DiffMatrix.lean` | Verified | `ceDiffMatrix`, weight-blocked `dmDiffMatrix`, `finrank_cohomology_eq` |
| `Compute/RREF.lean` | Verified | Computable RREF ($\mathbb{Q}$ / `ZMod p`), certificates, Dixmier $\theta_X$ |

## Master Attack Plan (Phases 0–6)

| Phase | Status | Track | Deliverables |
|---|---|---|---|
| **Phase 0** | Complete | **Academic Monograph Wiki Overhaul** | Astro Starlight rebuild with Warm Paper / OLED Slate themes, KaTeX, mobile & iPhone Duo foldable UX, searchable Atlas & Theorem Index, live Explorer, auto-synced `repoStats.json`. |
| **Phase 1** *(Wave 6)* | Complete | **`arXiv:2611.17014v2` Algebraic/Real + `ForMathlib/` Core** | Cor. 4.4 (vanishing order), Prop. 5.1 (Arocha), rational GFs in `PowerSeries`, Thm. 5.5 (Binet radical formula), Thm. 6.1 asymptotic & Rem. 6.2; **plus** Gysin cup connecting map $\delta([\beta]) = -[\beta \smile \omega]$, bundled cohomology ring, Künneth theorem, and Hall's theorem SDR $\iff \lvert E(C) \rvert \le \lvert V(C) \rvert$. |
| **Phase 2** *(Wave 7)* | Complete | **Kernel-Verified 23-Graph Atlas + ABGGLP (2025)** | Support-weight block `RankCert` proofs for all 23 Atlas graphs (unlocking "Lean 4 ✓" badges on every Atlas row), disjoint-union Künneth `poincarePoly_sumGraph`, full star essential Betti $\beta_p(S_n)$, the 23-subgraph **$b_3(G)$ theorem** (`bettiNumber_three_eq_sum_23`, fixing ABGGLP's line-911 typo $\beta_3(K_4): 26 \to 14$), and GGI solvable graph Lie algebras $\mathcal{L}(G, \Sigma)$ (`ceCohomologyGgiIsoSumGraph`, fixing eq. (48)'s index typo). |
| **Phase 3** *(Wave 8)* | Complete | **General Lie Cohomology + Cycles / Classical Families** | General unimodular Poincaré duality (`PoincareDuality.lean`), Dixmier (1955) Thm. 1 lower bounds (`DixmierBounds.lean`), general Tirao (2000) bound for arbitrary 2-step nilpotent Lie algebras (`TiraoGeneral.lean`), AGGHK (2026b) basic cohomology & graph independence polynomial equality (`AGGHKBase.lean`, `AGGHK.lean`), and **Cycles $C_n$** & **Complete graphs $K_n$** (`ClassicalFamilies.lean`). |
| **Phase 4** *(Wave 9)* | Complete | **Hypergraphs & $L_\infty$-Algebras (`Aldi–Bevins 2024`)** | **20 `Hypergraph` modules** (hub + 19 submodules, incl. Wave 11 disjoint-union Künneth): simple hypergraphs, 2-step nilpotent $L_\infty$-algebras, Maurer–Cartan algebra & Graph Bridge, Thm. 7 rigidity, Thm. 13 SDR symplectic theorem & Ex. 9, Lem. 13 deleted-vertex sequence, Thm. 16 finite-dimensionality, Props. 20/25/27, corrected Prop. 28 (Erratum #3), Ex. 21/22/29, companion monograph page, and Explorer Hypergraph Mode. |
| **Phase 5** *(Wave 10)* | Complete | **Saddle-Point Asymptotics (`2611.17014v2` Thm. 6.4)** | Rotated real Fourier–Laplace dominated-convergence proof in `PathGraphs/SaddlePoint.lean` proving $b_{n+k}(P_n) \sim \sqrt{\frac{5+3\sqrt{5}}{40\pi n}}(1+\sqrt{5})^n$ over any `[Field k]` (zero branch cuts, zero contour deformation). |
| **Phase 6** *(Wave 11–12)* | Complete | **GraphLieDB Separation, Portable Monograph & PR Audit Bot** | Standalone [`sjbevins/GraphLieDB`](https://sjbevins.github.io/GraphLieDB/) database & DuckDB-WASM SQL Lab; **9 Wave-11 Lean modules** (`Hypergraph/DisjointUnion*`, `Contact`, `ABGGLPExtras`, `AGGHKBounds`, `MultidegreeGranular`, `MultidegreeStar`, `VicinalAdjoint`, `QSATDictionary`) → **109 modules / 2,908 declarations**; pure-Markdown `monograph/` + YAML `theorems/` + 1-click `.md`/`.tex` exports + automated Lean PR Audit Bot & Tier-4 `lean-certs.json`. |
| **Flexible** | Open | **New Unpublished Results** | Dedicated verified Lean namespace + monograph chapters as soon as statements are ready. |

## Proposed Mathlib PR Slicing

1. **PR 1:** `Mathlib/Algebra/Lie/Cohomology/Basic.lean` + `LowDegree.lean`.
2. **PR 2:** `Mathlib/Algebra/Lie/Cohomology/CartanMagic.lean`.
3. **PR 3:** `Mathlib/Algebra/Lie/Cohomology/Dixmier.lean` + `Gysin.lean`.
4. **PR 4:** `Mathlib/Algebra/Lie/Cohomology/CupProduct.lean`.
5. **Standalone Utility PR:** `Mathlib/LinearAlgebra/Matrix/RankCert.lean`.
