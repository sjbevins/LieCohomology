# LieCohomology — Complete Monograph

> Machine-checked Lean 4 formalization of Chevalley–Eilenberg Lie algebra cohomology, Dixmier & Gysin exact sequences, and Dani–Mainkar nilmanifolds.  
> Branch `ai-formalization` · Lean `v4.38.0-rc2` · Mathlib `7faef73f` · 109 modules · 2,908 audited declarations · 0 `sorry` · standard axioms only.  
> Online monograph: [https://sjbevins.github.io/LieCohomology/](https://sjbevins.github.io/LieCohomology/) · Canonical database: [GraphLieDB](https://sjbevins.github.io/GraphLieDB/)

## Table of Contents

- **Part I — Guide & Architecture**
  - [Getting Started](#getting-started)
  - [Codebase Map & Module DAG](#codebase-map-module-dag)
  - [Conventions & Rosetta Stone](#conventions-rosetta-stone)
  - [Architecture](#architecture)
  - [Roadmap & Master Plan](#roadmap-master-plan)
  - [Contributing Lean Proofs & Notes](#contributing-lean-proofs-notes)
- **Part II — Literature & Formalized Theorems**
  - [Literature Overview & Timeline](#literature-overview-timeline)
  - [Theorem-to-Lean Index](#theorem-to-lean-index)
  - [Foundational Papers (1954–2000)](#foundational-papers-19542000)
  - [Dani–Mainkar & Essential Cohomology](#danimainkar-essential-cohomology)
  - [Hypergraphs & L∞-Algebras (Aldi–Bevins 2024)](#hypergraphs-l-algebras-aldibevins-2024)
  - [Path Graphs (arXiv:2611.17014v2)](#path-graphs-arxiv261117014v2)
  - [1954–2026 Literature Audit & Recent Preprints](#19542026-literature-audit-recent-preprints)
- **Part III — Examples, Atlas & GraphLieDB Gateway**
  - [Examples & Computational Atlas](#examples-computational-atlas)
  - [Cohomology Ring Database (GraphLieDB Gateway)](#cohomology-ring-database-graphliedb-gateway)
  - [Graph Cohomology Atlas](#graph-cohomology-atlas)
  - [Worked Example — Heisenberg P₂](#worked-example-heisenberg-p)
  - [Worked Example — Dixmier & Gysin on P₃](#worked-example-dixmier-gysin-on-p)
  - [Comparing Graph Families](#comparing-graph-families)
  - [Kernel Rank Certificates](#kernel-rank-certificates)
- **Part IV — Interactive Lab**
  - [Interactive Explorer](#interactive-explorer)
- **Part V — Community Contributions**
  - [Community Contributions](#community-contributions)

---

# Part I — Guide & Architecture

---

## Getting Started

This guide walks you through setting up `LieCohomology`, verifying the Lean 4 library, downloading offline copies of this monograph, promoting future modules from `Experimental/`, and previewing the Astro Starlight wiki locally.

### Portable Monograph Exports

Every page in this wiki is compiled deterministically from pure Markdown (`monograph/**/*.md`) and modular YAML (`theorems/*.yml`). You can download standalone offline editions anytime:

- **[Complete Monograph — Markdown (`.md`)](https://sjbevins.github.io/LieCohomology/exports/LieCohomology-Monograph.md)** — all chapters concatenated with resolved theorem blocks, portable across GitHub, Obsidian, and Pandoc.
- **[Complete Monograph — LaTeX (`.tex`)](https://sjbevins.github.io/LieCohomology/exports/LieCohomology-Monograph.tex)** — clean LaTeX book with `\begin{theorem}...\end{theorem}` environments and Lean source cross-references.
- **[Tier-4 Lean Certificates (`lean-certs.json`)](https://sjbevins.github.io/LieCohomology/data/lean-certs.json)** — machine-readable registry of all 23 kernel-certified graphs and 5 infinite families ingested by [GraphLieDB](https://sjbevins.github.io/GraphLieDB/).

Individual pages also carry a **Download Markdown** button at the top of the page.

### Prerequisites & Local Setup

1. Install [elan](https://github.com/leanprover/elan) (the Lean version manager).
2. Clone the repository and fetch prebuilt Mathlib `.olean` artifacts (**never** build Mathlib from source):

   ```sh
   git clone https://github.com/sjbevins/LieCohomology.git
   cd LieCohomology
   lake exe cache get
   ```

3. Verify the full library checks on branch `ai-formalization`:

   ```sh
   lake build --wfail                          # Verified library (0 warnings, 0 sorry)
   lake test                                   # Standard axioms only; no Experimental imports
   lake exe mk_all --check --lib LieCohomology # Confirm LieCohomology.lean lists every module
   lake lint                                   # Mathlib environment linters on LieCohomology
   ```

### Two-Layer Workspace Model

| Directory | Purpose | Rules |
|---|---|---|
| `Experimental/` | Optional workbench for future research | Currently empty of `.lean` files; `sorry` allowed |
| `LieCohomology/` | Verified library (16/16 top-level modules, 109 modules) | Zero `sorry`, zero extra axioms, Mathlib style linters on |
| `LieCohomology/ForMathlib/` | Upstreamable Mathlib modules | Mathlib imports only; exact target Mathlib path |

`Audit.lean` (run by `lake test`) enforces both that every declaration in `LieCohomology` depends only on `propext`, `Classical.choice`, and `Quot.sound`, and that nothing in `LieCohomology` imports from `Experimental`.

### Recommended Reading Order

To tour the verified library (on `ai-formalization`; switch to `main` for the tutor-mode scaffolds):

1. **Warm-up (self-contained):**
   - `LieCohomology/DaniMainkar/Basic.lean` (`LieRing`, `LieAlgebra`, nilpotency, basis, `isoEquiv`)
   - `LieCohomology/ForMathlib/LinearAlgebra/Matrix/RankCert.lean` (`Matrix.rank_eq_of_cert`)
2. **Core Chevalley–Eilenberg cohomology:**
   - `LieCohomology/ForMathlib/Algebra/Lie/Cohomology/Basic.lean`
   - `LieCohomology/ForMathlib/Algebra/Lie/Cohomology/LowDegree.lean`
   - `LieCohomology/ForMathlib/Algebra/Lie/Cohomology/CartanMagic.lean`
3. **Exact sequences & algebra structure:**
   - `LieCohomology/ForMathlib/Algebra/Lie/Cohomology/Dixmier.lean`
   - `LieCohomology/ForMathlib/Algebra/Lie/Cohomology/Gysin.lean`
   - `LieCohomology/ForMathlib/Algebra/Lie/Cohomology/CupProduct.lean`
4. **Dani–Mainkar theory & literature:**
   - `LieCohomology/DaniMainkar/Grading.lean` → `ExactSeqs.lean` → `Essential.lean`
   - `LieCohomology/DaniMainkar/Literature.lean` → `PathGraphs.lean` (15 submodules) → `Hypergraph.lean` (19 submodules)
5. **Computation:**
   - `LieCohomology/Compute/DiffMatrix.lean` and `LieCohomology/Compute/RREF.lean`

### Promoting a Future Module

When adding a new module in `Experimental/` and closing every `sorry`:

```sh
git mv Experimental/<path>.lean LieCohomology/<path>.lean
# Update any `public import Experimental.*` lines to `public import LieCohomology.*`
lake exe mk_all --lib LieCohomology
lake build --wfail
lake test
lake lint
```

See [Contributing Lean Proofs & Notes](https://sjbevins.github.io/LieCohomology/guide/contributing-lean/) for YAML theorem registration, community notes, and the automated PR Audit Bot.

### Building & Previewing This Wiki Locally

Edit pure Markdown under `monograph/` or theorem YAML under `theorems/`, then compile and preview:

```sh
python scripts/sync_wiki_data.py     # Refresh repoStats.json from Lean files
python scripts/compile_monograph.py  # Compile monograph/ + theorems/ -> wiki/src/
python scripts/export_monograph.py   # Generate .md / .tex exports in wiki/public/exports/
cd wiki
npm install
npm run dev
```

---

## Codebase Map & Module DAG

`LieCohomology` contains **16 top-level Lean 4 modules** (**109 modules** total, **65,669 LOC**) organized into three areas: `ForMathlib/`, `DaniMainkar/`, and `Compute/`. On branch `ai-formalization`, all **16/16 top-level modules** are verified with zero `sorry`.

### Interactive Dependency Explorer

> *Interactive component `ModuleGraph` — explore live at [https://sjbevins.github.io/LieCohomology/guide/codebase-map/](https://sjbevins.github.io/LieCohomology/guide/codebase-map/).*

### Directory-by-Directory Symbol Guide

#### `ForMathlib/Algebra/Lie/Cohomology/`

| Module | Key Declarations | Mathematical Role |
|---|---|---|
| `Basic.lean` | `removeTwo`, `cochain`, `interiorProduct`, `lieDeriv`, `ceDifferential` | Arbitrary-degree alternating cochains `L [⋀^Fin n]→ₗ[R] M`, contraction $\iota_x$, Lie derivative $\mathcal{L}_x$, coboundary $d_n$ |
| `LowDegree.lean` | `cochainZeroEquiv`, `cochainOneEquiv`, `cochainTwoEquiv`, `cochainTwoEquiv_ceDifferential_one`, `ceDifferential_two_eq_d₂₃` | Exact term-for-term compatibility with `Mathlib.Algebra.Lie.Cochain` (`d₁₂`, `d₂₃`) |
| `CartanMagic.lean` | `interiorProduct_ceDifferential_{zero,succ}`, `lieDeriv_comm_interiorProduct`, `lieDeriv_lie`, `lieDeriv_ceDifferential`, `ceDifferential_comp_ceDifferential`, `ceCochainComplex`, `ceCohomology`, `pullbackHom` | Cartan magic formula, $d^2 = 0$ by induction (no quadruple sums), `ModuleCat` complex, trivial action on $H^\bullet$, functoriality |
| `Dixmier.lean` | `CodimOneSplitting`, `shiftedIdealComplex`, `dixmierIncl`, `dixmierRes`, `dixmierShortExact`, `dixmier_connecting_eq_lieDeriv` | Codimension-1 ideal short/long exact sequence with connecting map $\delta = \mathcal{L}_X$ |
| `Gysin.lean` | `CentralLineSplitting`, `interiorProduct_ceDifferential_of_central`, `gysinShortComplex`, `gysinShortExact` | 1-dimensional central ideal short exact sequence linking to `LieAlgebra.Extension.twoCocycleOf` |
| `CupProduct.lean` | `cupProduct`, `scalarCup`, `interiorProduct_cupProduct`, `lieDeriv_cupProduct`, `ceDifferential_cupProduct`, `scalarCup_comm`, `scalarCup_assoc` | Factorial-free cup product over any `CommRing R` via `AlternatingMap.domCoprod` |

#### `ForMathlib/LinearAlgebra/Matrix/`

| Module | Key Declarations | Mathematical Role |
|---|---|---|
| `RankCert.lean` | `Matrix.rank_eq_of_cert` | Zero-extra-axiom rank proof from `D = L * R` and `U * D * V = 1` |

#### `DaniMainkar/`

| Module | Key Declarations | Mathematical Role |
|---|---|---|
| `Basic.lean` | `OrderedEdge`, `DaniMainkar`, `lowerCentralSeries_two_eq_bot`, `basis`, `isoEquiv`, `lift` | 2-step nilpotent Lie algebra $\mathcal{L}(G)$, basis, functoriality, universal property |
| `Grading.lean` | `genWeight`, `subsetWeight`, `weightCochain`, `ceDifferential_mem_weightCochain` | Weight grading (vertices wt 1, edges wt 2) preserved by $d$ |
| `ExactSeqs.lean` | `vertexDeletedIdeal`, `vertexDeletedSplitting`, `edgeCentralIdeal`, `edgeCentralSplitting`, `quotEdgeEquiv` | Dixmier vertex deletion and Gysin edge deletion |
| `Examples.lean` | `pathGraphAlg`, `completeGraphAlg`, `cycleGraphAlg`, `pathThree`, `completeThree`, `cycleFour` | Standard graph-family aliases and small concrete examples |
| `Essential.lean` | `supportCochain`, `essentialCohomology`, `bettiNumber_eq_sum_essential`, `poincarePoly_eq_sum_essential`, `essentialPoincarePoly_sum`, `bettiNumber_mono_of_induce` | Essential cohomology $\mathcal{H}^\bullet(G)$, ABGGLP (2025) decomposition, Euler characteristic |
| `Literature.lean` | Hub re-exporting 33 submodules (`Common`, `LowDegree`, `PoincareDuality`, `Symplectic`, `SymplecticHall`, `Rigidity`, `StarGraphs`, `TiraoBound`, `AGGHK`, `AGGHKBounds`, `DegreeThree`, `GraphSolvable`, `Contact`, `ABGGLPExtras`, `MultidegreeGranular`, `MultidegreeStar`, `VicinalAdjoint`, `QSATDictionary`, …) | Low degrees, duality, symplectic/contact, rigidity, stars `S_n`, Tirao bound, AGGHK bounds, HMP granularity, Menet forms/cocycles, QSAT dictionary |
| `Hypergraph.lean` | Hub re-exporting 19 submodules (incl. `DisjointUnionSign`, `DisjointUnion`) | Aldi–Bevins (2024) 2-step nilpotent $L_\infty$-algebras, rigidity, SDR symplectic, vertex-deletion LES, low degrees, Erratum #3, and disjoint-union Künneth |
| `PathGraphs.lean` | Hub re-exporting 15 submodules (`Defs`, `Exterior`, `Diff`, `TopSplit`, `Bridge`, `Operators`, `EssDixmier`, `OperatorRelations`, `OpDInjective`, `EssRecursion`, `EssPoly`, `TotalPoly`, `Arocha`, `Asymptotics`, `SaddlePoint`) | Complete `arXiv:2611.17014v2` Sections 3–6, Arocha independent sets, asymptotics, and Theorem 6.4 saddle-point limit over any `[Field k]` |

#### `Compute/`

| Module | Key Declarations | Mathematical Role |
|---|---|---|
| `DiffMatrix.lean` | `ceDiffMatrix`, `dmDiffMatrix`, `cochainBasis`, `ceDiffMatrix_toLin_eq`, `finrank_cohomology_eq` | Sparse differential matrices (`{-1, 0, 1}` for Dani–Mainkar) and exact `finrank` bridge |
| `RREF.lean` | `rref`, `computeRankCert`, `bettiNumbers`, `poincarePoly`, `dixmierThetaMatrix` | Computable Gauss–Jordan RREF over $\mathbb{Q}$ / `ZMod p`, rank certificates, Poincaré polynomial, and Dixmier $\theta_X$ |

---

## Conventions & Rosetta Stone

When translating between Lean 4 / Mathlib and papers on Dani–Mainkar nilmanifolds, a few subtle sign and indexing differences matter immediately. This page pins them down in one place.

### 1. Cochain Model and Differential Sign (`d = -Q`)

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

### 2. Vertex and Edge Ordering

- In papers, $V(G) = \{1, \dots, n\}$ (1-indexed).
- In Lean, `pathGraph n` and `cycleGraph n` live on `Fin n = {0, ..., n - 1}` (0-indexed).
- `OrderedEdge G := { p : V × V // p.1 < p.2 ∧ G.Adj p.1 p.2 }` avoids double-counting edges and gives canonical signs in $[x_a, x_b] = \pm x_{a,b}$.
- The linear order used to index cochain matrices in `Compute/DiffMatrix.lean` is `Lex (V ⊕ OrderedEdge G)`, placing all vertices before all edges, and ordering edges lexicographically by `(u, v)`.

### 3. Graph Family Indexing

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

### 4. Fibonacci Indexing

Both Mathlib (`Nat.fib`) and `arXiv:2611.17014v2` (Theorem 6.1) use $F_0 = 0, F_1 = 1, F_2 = 1, F_3 = 2, F_4 = 3, F_5 = 5, \dots$:

- $b(P_1, 1) = 2^0 F_3 = 1 \cdot 2 = 2$
- $b(P_2, 1) = 2^1 F_4 = 2 \cdot 3 = 6$
- $b(P_3, 1) = 2^2 F_5 = 4 \cdot 5 = 20$
- $b(P_4, 1) = 2^3 F_6 = 8 \cdot 8 = 64$
- $b(P_5, 1) = 2^4 F_7 = 16 \cdot 13 = 208$
- $b(P_6, 1) = 2^5 F_8 = 32 \cdot 21 = 672$

### 5. `TrivialLieModule` and Universes

Mathlib does not place a global trivial `LieModule R L R` instance on `R` itself (to avoid conflicting with other actions). Instead, use `TrivialLieModule R L R` from `Mathlib.Algebra.Lie.Abelian`. In homological statements wrapping `ModuleCat.{u} R`, `R`, `V`, and `L` share universe `u` so that `cochain R L (TrivialLieModule R L R) n : Type u`.

---

## Architecture

This document records the mathematical and Lean 4 design of `LieCohomology`. The project has two coupled goals:

1. Build an upstream-quality, Mathlib-compatible formalization of general Chevalley–Eilenberg cohomology, the Dixmier and Gysin exact sequences, and the cup product.
2. Formalize Dani–Mainkar 2-step nilpotent Lie algebras and pair the abstract cohomology theory with a fast `#eval` computational engine and zero-extra-axiom kernel-verified rank certificates.

### 1. Dani–Mainkar Lie Algebras (`DaniMainkar R G`)

For a commutative ring `R`, a linearly ordered vertex type `V`, and a finite simple graph `G : SimpleGraph V`, define the canonically oriented edge type:

```lean
abbrev OrderedEdge (G : SimpleGraph V) : Type _ :=
  { p : V × V // p.1 < p.2 ∧ G.Adj p.1 p.2 }
```

The Dani–Mainkar Lie algebra `DaniMainkar R G` is the direct sum of vertex and edge coordinates:

```lean
@[ext]
structure DaniMainkar (R : Type*) {V : Type*} [LinearOrder V] (G : SimpleGraph V) where
  vert : V → R
  edge : OrderedEdge G → R
```

- **Vector space structure:** componentwise `AddCommGroup` and `Module R`.
- **Lie bracket:** `⁅x, y⁆ = ⟨0, fun e => x.vert e.val.1 * y.vert e.val.2 - x.vert e.val.2 * y.vert e.val.1⟩`. Because the `vert` component of every bracket is `0`, the Jacobi identity reduces to `0 = 0`, and 2-step nilpotency (`⁅x, ⁅y, z⁆⁆ = 0`, hence `lowerCentralSeries R L L 2 = ⊥`) is immediate.
- **$\mathbb{N}$-grading:** weight `1` on `vertSubmodule` (`edge = 0`) and weight `2` on `edgeSubmodule` (`vert = 0`). The bracket maps weight $1 \times 1$ into weight $2$ and vanishes on all other pairs.
- **Basis:** for `[Fintype V] [DecidableRel G.Adj]`, `vertGen v` and `edgeGen e` form a canonical basis indexed by `V ⊕ OrderedEdge G`.
- **Graph isomorphism invariance:** a graph isomorphism `φ : G ≃g H` induces a Lie algebra equivalence `DaniMainkar R G ≃ₗ⁅R⁆ DaniMainkar R H` (introducing a sign `-1` on any edge whose orientation is reversed by `φ`).
- **Universal property:** a Lie algebra homomorphism `DaniMainkar R G →ₗ⁅R⁆ L` corresponds to a map on vertices whose non-adjacent pairs commute and whose adjacent pairs have central brackets.

### 2. Chevalley–Eilenberg Complex (`LieModule.Cohomology`)

Designed to extend `Mathlib.Algebra.Lie.Cochain` in place (same namespace `LieModule.Cohomology`, same sign conventions):

- **Cochains:** `cochain R L M n := L [⋀^Fin n]→ₗ[R] M` (`AlternatingMap R L M (Fin n)`).
- **Interior product:** `interiorProduct x : cochain R L M (n + 1) →ₗ[R] cochain R L M n`, defined via `AlternatingMap.curryLeftLinearMap`.
- **Lie derivative:** for `x : L` and `α : cochain R L M n`,

$$
(\mathcal{L}_x \alpha)(v_0, \dots, v_{n-1}) = [x, \alpha(v_0, \dots, v_{n-1})] - \sum_{i : \mathrm{Fin}\, n} \alpha(v_0, \dots, [x, v_i], \dots, v_{n-1}).
$$

- **Differential:** pattern-matched on `n = 0` vs `n + 1` to avoid `Fin (n - 1)` casts.
  - For $n = 0$: $(d_0 \alpha)(v_0) = [v_0, \alpha()]$.
  - For $n + 1$:

$$
(d_{n+1} \alpha)(v_0, \dots, v_{n+1}) = \sum_{i} (-1)^i [v_i, \alpha(\hat{v}_i)] + \sum_{i < j} (-1)^{i+j} \alpha([v_i, v_j], \hat{v}_{i,j}).
$$

- **Cartan magic formula proof architecture:** prove by simultaneous induction on degree $n$:
  1. **Cartan magic:** $\iota_x (d \alpha) + d (\iota_x \alpha) = \mathcal{L}_x \alpha$.
  2. **Commutator with contraction:** $\mathcal{L}_x (\iota_y \alpha) - \iota_y (\mathcal{L}_x \alpha) = \iota_{[x,y]} \alpha$.
  3. **Lie module structure on cochains:** $\mathcal{L}_{[x,y]} = \mathcal{L}_x \circ \mathcal{L}_y - \mathcal{L}_y \circ \mathcal{L}_x$.
  4. **Commutation with $d$:** $\mathcal{L}_x \circ d = d \circ \mathcal{L}_x$.
  5. **Complex property:** $d_{n+1} \circ d_n = 0$ (using $\iota_x(d^2 \alpha) = (\mathcal{L}_x d - d\mathcal{L}_x)\alpha = 0$).

A direct bonus is that the induced action of $L$ on cohomology $H^n(L, M)$ is trivial. Wrapping `(cochain R L M, ceDifferential)` as a `CochainComplex (ModuleCat R) ℕ` immediately unlocks Mathlib's homology long exact sequence machinery.

### 3. Dixmier and Gysin Exact Sequences

#### Dixmier Exact Sequence (Codimension-1 Ideal)

For a codimension-1 ideal `I : LieIdeal R L` with splitting `X : L`, `φ : L →ₗ[R] R` (`φ X = 1`, `ker φ = I`):

$$
0 \longrightarrow C^{\bullet - 1}(I, M) \xrightarrow{\;\varphi \wedge -\;} C^\bullet(L, M) \xrightarrow{\;\mathrm{res}\;} C^\bullet(I, M) \longrightarrow 0.
$$

The long exact sequence has connecting homomorphism $\delta([\alpha]) = [\mathcal{L}_X \alpha]$. For Dani–Mainkar vertex deletion, `h_v ≅ DaniMainkar R (G - v) ⊕ R^{deg(v)}`.

#### Gysin Exact Sequence (1-Dimensional Central Ideal)

For a 1D central ideal `I = R·z` acting trivially on `M` with linear section `s : (L ⧸ I) →ₗ[R] L`, Cartan magic yields $\iota_z \circ d = -d \circ \iota_z$ and the short exact sequence:

$$
0 \longrightarrow C^\bullet(L / I, M) \xrightarrow{\;\pi^*\;} C^\bullet(L, M) \xrightarrow{\;\iota_z\;} C^{\bullet - 1}(L / I, M) \longrightarrow 0.
$$

For Dani–Mainkar edge deletion, `DaniMainkar R G ⧸ R·e ≅ DaniMainkar R (G \ e)` with extension 2-cocycle $\omega = x_u^* \wedge x_v^*$.

### 4. Cup Product & Weight Bigrading

- **Cup product:** defined via `AlternatingMap.domCoprod` composed with `finSumFinEquiv` and an $L$-equivariant bilinear pairing $\mu$. Because `domCoprod` sums over $(p, q)$-shuffles without dividing by $p!q!$, it works over **any** commutative ring `R`.
- **Weight bigrading:** vertices carry weight $1$, edges carry weight $2$, so basis $p$-cochains have weight $w = |S \cap V| + 2|S \cap E|$. The differential preserves weight, decomposing the complex into finite-dimensional blocks $C^{\bullet, w}(\mathcal{L}(G), R)$.

### 5. Dual-Layer Computational Engine

Because `Matrix.rank`, `Module.finrank`, and `HomologicalComplex.homology` are `noncomputable`:

1. **Differential matrix layer:** $d_p$ becomes a sparse matrix $D_p$ block-diagonal by weight $w$, with every entry in $\{-1, 0, 1\}$.
2. **Dimension bridge:** over a field $k$, $b_p = \binom{d}{p} - \operatorname{rank}(D_p) - \operatorname{rank}(D_{p-1})$.
3. **Fast `#eval` layer:** computable RREF over $\mathbb{Q}$ and `ZMod p` emitting explicit rank certificates `(r, L, R, U, V)`.
4. **Zero-extra-axiom kernel check:** `Matrix.rank_eq_of_cert` verifies $D = LR$ (`rank ≤ r`) and $UDV = I_r$ (`r ≤ rank`) directly in the kernel without `native_decide`.

---

## Roadmap & Master Plan

All **16/16 top-level baseline modules** plus **Phases 1–6 (Waves 6–11)** (**109 modules**, **2,908 declarations**) are verified with zero `sorry` on branch `ai-formalization` (`main` preserves the original tutor-mode scaffolds). Below is the complete verified status plus our **Phases 0–6 attack plan**.

### Verified Baseline (16/16 Top-Level Modules)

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

### Master Attack Plan (Phases 0–6)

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

### Proposed Mathlib PR Slicing

1. **PR 1:** `Mathlib/Algebra/Lie/Cohomology/Basic.lean` + `LowDegree.lean`.
2. **PR 2:** `Mathlib/Algebra/Lie/Cohomology/CartanMagic.lean`.
3. **PR 3:** `Mathlib/Algebra/Lie/Cohomology/Dixmier.lean` + `Gysin.lean`.
4. **PR 4:** `Mathlib/Algebra/Lie/Cohomology/CupProduct.lean`.
5. **Standalone Utility PR:** `Mathlib/LinearAlgebra/Matrix/RankCert.lean`.

---

## Contributing Lean Proofs & Notes

`LieCohomology` separates **authoritative Lean 4 proofs** (`LieCohomology/`), **structured theorem metadata** (`theorems/*.yml`), and **portable prose** (`monograph/**/*.md`). Contributors never have to edit React, JSX, Astro, or a single giant data file — pull requests stay small, reviewable, and conflict-free.

### Three Ways to Contribute

1. **Add a Lean 4 proof** in `LieCohomology/` (or prototype first in `Experimental/`).
2. **Register a theorem** by adding a small YAML entry to the matching file under `theorems/*.yml` (or `theorems/contributions.yml` for new papers).
3. **Write a companion note** in pure CommonMark under `monograph/contributions/<your-topic>.md` — see [`monograph/contributions/README.md`](https://sjbevins.github.io/LieCohomology/contributions/readme/).

### Step-by-Step Lean PR Workflow

#### 1. Write the Proof Under Repository Rules

Every verified file under `LieCohomology/` must satisfy:

- Apache-2.0 header, `module`, and `@[expose] public section`
- LF line endings, no UTF-8 BOM
- Lines at most **100 characters**, files under **1,000 lines** (split helper modules when approaching the cap)
- Zero `sorry`, `admit`, declared `axiom`, `native_decide`, or `bv_decide`
- Only Lean's standard axioms: `propext`, `Classical.choice`, `Quot.sound`
- Docstrings on public declarations

Keep your root aggregator up to date:

```sh
lake exe mk_all --lib LieCohomology
```

#### 2. Verify Locally

```sh
lake exe mk_all --check --lib LieCohomology
lake build --wfail
lake test    # Runs Audit.lean: transitive axiom check + no Experimental imports
lake lint    # Mathlib environment linters
```

If you only want to type-check a single edited file quickly without rebuilding downstream targets, run:

```sh
lake env lean '-DmaxSynthPendingDepth=3' '-DautoImplicit=false' \
  '-Dweak.linter.mathlibStandardSet=true' LieCohomology/Path/To/File.lean
```

#### 3. Register Your Theorem in `theorems/*.yml`

Add an entry matching [`schema/theorem.schema.json`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/schema/theorem.schema.json) to the right YAML file (`for-mathlib.yml`, `classical.yml`, `dani-mainkar.yml`, `path-graphs-2611-17014.yml`, `hypergraphs-aldi-bevins.yml`, `recent-2026.yml`, or `contributions.yml`):

```yaml
- id: 'my-paper-thm-1'
  paper: 'Author (2027)'
  number: 'Thm. 1'
  title: 'Short descriptive title'
  latexStatement: 'b_p(G) = \dots'
  category: 'Classical & Dani–Mainkar'
  status: 'verified'
  fieldHypothesis: 'any Field k'
  leanDecl:
    - my_theorem_name
  leanFile: 'DaniMainkar/Literature/MyFile.lean'
```

Use a globally unique kebab-case `id`. Put **exact** Lean declaration names (full name or unique namespace suffix) in `leanDecl` — never wildcards or ranges like `a..b`.

#### 4. Optionally Add a Portable Markdown Note

Write plain CommonMark with standard `$...$` / `$$...$$` math under `monograph/contributions/my-topic.md`. Embed any registered theorem box with a directive (zero JSX!):

```markdown
:::theorem{id="my-paper-thm-1"}
State the result in clean LaTeX math and explain its proof idea.
:::
```

**Heading rule:** use Unicode subscripts and superscripts in Markdown headings (`## Theorem 1 for Pₙ`), never raw `$...$` math inside headings — Starlight's table of contents strips MathML.

#### 5. Run the Local PR Audit, Compiler & Exporters

```sh
python scripts/audit_lean_pr.py --all --write-certs   # Checks axioms, refs, style & lean-certs.json
python scripts/compile_monograph.py                   # Compiles monograph/ + theorems/ -> wiki/src/
python scripts/export_monograph.py                    # Builds .md and .tex exports in wiki/public/exports/
python scripts/sync_wiki_data.py                      # Refreshes repoStats.json
cd wiki && npm run build                              # Confirms clean Astro Starlight build
```

You do **not** need to hand-edit `wiki/src/data/theorems.ts` or any `.mdx` file under `wiki/src/content/docs/` — both are generated deterministically by `scripts/compile_monograph.py`.

### What the Automated PR Audit Bot Checks

Every pull request against `main` or `ai-formalization` runs `.github/workflows/pr-audit.yml`, which posts a **PR Audit Summary Comment** covering:

| Check | Fails PR when |
|---|---|
| `mk_all --check --lib LieCohomology` | A module file is missing or stale in `LieCohomology.lean` |
| `lake build --wfail` | Any compilation error or warning |
| `lake test` (`Audit.lean`) | Any non-standard axiom or `Experimental` import |
| `lake lint` | Mathlib environment linter failure |
| `AuditDecls.lean` + `audit_lean_pr.py` | Any broken `leanDecl` ref, missing `leanFile`, or non-standard axiom on a referenced theorem |
| Style check on changed `.lean` files | A changed file exceeds 1,000 lines, has a line over 100 chars, uses CRLF, or has a UTF-8 BOM (pre-existing violations in untouched files are grandfathered as warnings) |
| Monograph compile + export + Astro build | Invalid YAML schema, unknown `:::theorem{id="..."}` reference, broken directive, or build error |

Merges to `main` or `ai-formalization` automatically deploy the updated wiki, `.md` / `.tex` exports, and `wiki/public/data/lean-certs.json` (consumed by [`GraphLieDB`](https://sjbevins.github.io/GraphLieDB/) to promote graphs to Trust Tier 4).

---

# Part II — Literature & Formalized Theorems

---

## Literature Overview & Timeline

This section indexes the foundational and modern research literature formalized in `LieCohomology`, from Chevalley–Eilenberg (1948) and Nomizu's 1954 theorem through the 2026 path-graph Poincaré polynomial paper ([`arXiv:2611.17014v2`](https://arxiv.org/abs/2611.17014)).

### Historical Timeline (1948–2026)

> *Interactive component `LiteratureTimeline` — explore live at [https://sjbevins.github.io/LieCohomology/literature/](https://sjbevins.github.io/LieCohomology/literature/).*

### Reading Guide

- **[Theorem-to-Lean Index](https://sjbevins.github.io/LieCohomology/literature/theorem-index/)** — searchable cross-reference mapping every verified and planned theorem to its Lean declaration and hypothesis.
- **[Foundational Papers (1954–2000)](https://sjbevins.github.io/LieCohomology/literature/foundational/)** — Nomizu, Dixmier, Kostant, Sigg, Arocha, Armstrong–Cairns–Jessup, and Tirao.
- **[Dani–Mainkar & Essential Cohomology](https://sjbevins.github.io/LieCohomology/literature/dani-mainkar-and-essential/)** — Dani–Mainkar (2005), Pouseele–Tirao (2009), Mainkar (2015), Aldi–Bevins (2024), ABGGLP (2025), and AGGHK (2026a/b).
- **[Hypergraphs & $L_\infty$-Algebras (Aldi–Bevins 2024)](https://sjbevins.github.io/LieCohomology/literature/hypergraphs-aldi-bevins/)** — 2-step nilpotent $L_\infty$-algebras, rigidity, SDR symplectic theorem & Example 9, deleted-vertex exact sequence, finite-dimensionality, corrected Prop. 28 (**Erratum #3**), and classical families.
- **[Path Graphs Companion (`arXiv:2611.17014v2`)](https://sjbevins.github.io/LieCohomology/literature/path-graphs-2611-17014/)** — operators, Dixmier decompositions, coupled recursion, explicit formulas, unimodality, Fibonacci total Betti numbers, diameter bound, and interactive saddle-point asymptotics.
- **[1954–2026 Literature Audit & Recent Preprints](https://sjbevins.github.io/LieCohomology/literature/recent-2026/)** — complete searchable coverage matrix through December 31, 2026, including Hanlon–Moon–Park, Menet, Aldi–Gharibian–Rudolph, Mizoguchi, and Barrionuevo–Tirao–Vera.

### Full Annotated Bibliography

1. **K. Nomizu (1954).** *On the cohomology of compact homogeneous spaces of nilpotent Lie groups.* Ann. of Math. (2) 59, 531–538. Proves $H^\bullet_{\mathrm{dR}}(\mathcal{N}) \cong H^\bullet_{\mathrm{CE}}(\mathfrak{g})$. *(Background context.)*
2. **J. Dixmier (1955).** *Cohomologie des algèbres de Lie nilpotentes.* Acta Sci. Math. (Szeged) 16, 246–250. Introduces the codimension-1 ideal long exact sequence (`Dixmier.lean`).
3. **B. Kostant (1961).** *Lie algebra cohomology and the generalized Borel–Weil theorem.* Ann. of Math. (2) 74, 329–387. Representation-theoretic cohomology (basis for free 2-step nilpotent algebras $K_n$). *(Phase 3.)*
4. **J. L. Arocha (1984).** *Properties of the independence polynomial of a graph.* Cienc. Mat. (Havana) 5(3), 103–110. Gives $s_k(P_n) = \binom{n-k+1}{k}$ (used in `2611.17014v2` Prop. 5.1). *(Phase 1.)*
5. **S. Sigg (1996).** *Laplacian and homology of free two-step nilpotent Lie algebras.* J. Algebra 185(1), 144–161. Computes the complete homology of $\mathcal{L}(K_n)$. *(Phase 3.)*
6. **G. F. Armstrong (1997).** *Unimodal Betti numbers for a class of nilpotent Lie algebras.* Comm. Algebra 25(6), 1893–1915. *(Background context.)*
7. **G. F. Armstrong, G. Cairns, B. Jessup (1997).** *Explicit Betti numbers for a family of nilpotent Lie algebras.* Proc. AMS 125(2), 381–385. Main theorem formalized in `StarGraphs.lean`.
8. **P. Tirao (2000).** *A refinement of the toral rank conjecture for 2-step nilpotent Lie algebras.* Proc. AMS 128(10), 2875–2878. Graph case formalized in `TiraoBound.lean`.
9. **S. G. Dani, M. G. Mainkar (2005).** *Anosov automorphisms on compact nilmanifolds associated with graphs.* Trans. AMS 357(6), 2235–2251. Construction & grading formalized in `Basic.lean` and `Grading.lean`.
10. **H. Pouseele, P. Tirao (2009).** *Compact symplectic nilmanifolds associated with graphs.* JPAA 213(9), 1788–1794. Symplectic SDR criterion & $b_1, b_2$ formalized over any `[Field k]`.
11. **P. Flajolet, R. Sedgewick (2009).** *Analytic Combinatorics.* Cambridge University Press. Theorem VIII.3 inspires `2611.17014v2` Thm. 6.4, formalized via rotated real Fourier–Laplace dominated convergence in `PathGraphs/SaddlePoint.lean`.
12. **M. Mainkar (2015).** *Graphs and two-step nilpotent Lie algebras.* Groups Geom. Dyn. 9, 55–65. Rigidity formalized over any `[Field k]` in `Rigidity.lean`.
13. **M. Aldi, S. Bevins (2024).** *2-step nilpotent $L_\infty$-algebras and hypergraphs.* JPAA 228(6), 107593 ([`arXiv:2212.13608`](https://arxiv.org/abs/2212.13608)). Formalized in Wave 9 (`LieCohomology/Hypergraph/`, 17 submodules + hub, 10,345 LOC), including Erratum #3 on Prop. 28.
14. **M. Aldi, A. Butler, J. Gardiner, D. Grandini, M. Lichtenwalner, K. Pan (2025).** *On the cohomology of Lie algebras associated with graphs.* JPAA 229(1), 107838 ([`arXiv:2402.14188`](https://arxiv.org/abs/2402.14188)). Def. 15, Thm. 20, $b_0/b_1/b_2$, and star diagonal formalized; $b_3$ and GGI in Phase 2.
15. **M. Aldi, T. Gabrielsen, D. Grandini, J. Harris, K. Kelley (2026a, 2026b).** *An efficiently computable lower bound for the independence number of hypergraphs*, Ars Combin. 169, 3–18; *Independence polynomials of 2-step nilpotent Lie algebras*, JPAA 230(7), 108169. *(Phase 3.)*
16. **M. Aldi, S. Bevins, E. Chatzitheodoridis, S. Da Silva, Q. Frias, T. Mejía Gómez (2026).** *Poincaré polynomials of nilmanifolds associated with path graphs.* [`arXiv:2611.17014v2`](https://arxiv.org/abs/2611.17014). **100% of Sections 3–6 (17 theorems, incl. Thm. 6.4)** formalized over any `[Field k]`.

---

## Theorem-to-Lean Index

Every entry below links directly to its verified Lean 4 source file on branch `ai-formalization` (all **16/16 top-level modules**, **109 modules**, **2,908 declarations**, **zero `sorry`**, standard axioms only) or indicates its scheduled phase in the [Roadmap & Master Plan](https://sjbevins.github.io/LieCohomology/guide/roadmap/).

> *Interactive component `TheoremIndex` — explore live at [https://sjbevins.github.io/LieCohomology/literature/theorem-index/](https://sjbevins.github.io/LieCohomology/literature/theorem-index/).*

---

## Foundational Papers (1954–2000)

Before the Dani–Mainkar graph construction existed, seven landmark papers established the tools used throughout `LieCohomology`.

### Nomizu (1954) — Nilmanifold Cohomology Is Algebraic

- **Reference:** K. Nomizu, *Ann. of Math.* (2) **59** (1954), 531–538.
- **Core theorem:** For a simply connected nilpotent real Lie group $G$ with lattice $\Gamma \subset G$ and Lie algebra $\mathfrak{g}$, left-invariant differential forms induce an isomorphism

$$
H^\bullet_{\mathrm{dR}}(\Gamma \backslash G) \cong H^\bullet_{\mathrm{CE}}(\mathfrak{g}, \mathbb{R}).
$$

- **Why it matters here:** Every Dani–Mainkar Lie algebra has structure constants in $\{-1, 0, 1\}$, so it admits a lattice $\Gamma$ by Mal'cev's criterion, turning topological de Rham cohomology into exact finite-dimensional linear algebra over $\mathbb{Q}$. *(Background context; not formalized in Lean.)*

### Dixmier (1955) — The Codimension-1 Ideal Exact Sequence

> **Theorem — Dixmier Exact Sequence** (Dixmier 1955)  
> *Status: verified · Hypothesis: CommRing R*
>
> If $\mathfrak{h} \subset \mathfrak{g}$ is an ideal of codimension $1$ with splitting $X \in \mathfrak{g} \setminus \mathfrak{h}$, there is a long exact sequence
>
> $$
> \cdots \to H^{p-1}(\mathfrak{h}, M) \xrightarrow{\;\mathcal{L}_X\;} H^{p-1}(\mathfrak{h}, M) \to H^p(\mathfrak{g}, M) \to H^p(\mathfrak{h}, M) \xrightarrow{\;\mathcal{L}_X\;} H^p(\mathfrak{h}, M) \to \cdots
> $$
>
> Our Lean formalization holds over any `CommRing R`, any `LieAlgebra R L`, and any `LieModule R L M` — not just nilpotent algebras with trivial coefficients.
>
> *Lean: `dixmierShortExact, dixmier_connecting_eq_lieDeriv` — [`LieCohomology/ForMathlib/Algebra/Lie/Cohomology/Dixmier.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/ForMathlib/Algebra/Lie/Cohomology/Dixmier.lean)*

> **Theorem — Dixmier Lower Bounds for Nilpotent Lie Algebras** (Dixmier 1955, Thm. 1)  
> *Status: verified · Hypothesis: any Field k*
>
> For every finite-dimensional nilpotent Lie algebra $L$ of dimension $d \ge 2$ over any field $k$ and every $1 \le p < d$,
>
> $$
> \dim_k H^p(L, k) \ge 2,
> \qquad
> \sum_{p=0}^d \dim_k H^p(L, k) \ge 2d.
> $$
>
> Proved by induction on $d$ via the codimension-1 ideal dimension identity $\dim H^{p+1}(L, k) = \dim \operatorname{coker}(\mathcal{L}_X|_{H^p(I, k)}) + \dim \ker(\mathcal{L}_X|_{H^{p+1}(I, k)})$ and nilpotence of $\mathcal{L}_X$ on $H^p(I, k)$.
>
> *Lean: `dixmier_finrank_eq, dixmier_betti_ge_two, dixmier_totalBetti_ge` — [`LieCohomology/ForMathlib/Algebra/Lie/Cohomology/DixmierBounds.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/ForMathlib/Algebra/Lie/Cohomology/DixmierBounds.lean)*

> **Theorem — General Unimodular Poincaré Duality** (Classical (unimodular))  
> *Status: verified · Hypothesis: any Field k*
>
> A finite-dimensional Lie algebra $L$ of dimension $d$ over any field $k$ satisfies $\dim_k H^d(L, k) = 1$ if and only if it is unimodular ($\operatorname{tr}(\operatorname{ad}_x) = 0$ for all $x \in L$). For unimodular (in particular nilpotent) $L$, cup product induces a non-degenerate pairing $H^p(L, k) \times H^{d-p}(L, k) \to H^d(L, k) \cong k$.
>
> *Lean: `IsUnimodular, finrank_ceCohomology_top_eq_one_iff_isUnimodular, ceCohomology_poincare_duality` — [`LieCohomology/ForMathlib/Algebra/Lie/Cohomology/PoincareDuality.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/ForMathlib/Algebra/Lie/Cohomology/PoincareDuality.lean)*

### Kostant (1961) & Sigg (1996) — Free 2-Step Nilpotent Algebras (Kₙ)

- **References:** B. Kostant, *Ann. of Math.* (2) **74** (1961), 329–387; S. Sigg, *J. Algebra* **185** (1996), 144–161.
- **Connection to graphs:** The complete graph $K_n$ yields the **free 2-step nilpotent Lie algebra** on $n$ generators, $\mathcal{L}(K_n) = V \oplus \Lambda^2 V$. Sigg computes the complete $\mathfrak{gl}(V)$-module decomposition of $H^\bullet(\mathcal{L}(K_n))$ via Kostant's Laplacian formula.
- **Formalized (`ClassicalFamilies.lean`):** Exact $b_0(K_n) = 1$, $b_1(K_n) = n$, $3b_2(K_n) = n(n-1)(n+1)$, $b_3(K_n) = \binom{n}{2} + 9\binom{n}{3} + 14\binom{n}{4} + 6\binom{n}{5}$ (in `[CharZero k]`), symplectic characterization ($\mathcal{L}(K_n)$ symplectic $\iff n \in \{0, 3\}$), and Lie independence polynomial $I(\mathcal{L}(K_n), x) = 1 + nx$.
- **Wiki examples:** Exact bigraded tables for $K_3$ (dim 6, total 36) and $K_4$ (dim 10, total 420) appear in [Comparing Graph Families](https://sjbevins.github.io/LieCohomology/examples/comparing-families/). *(Full Schur-functor decomposition remains open.)*

### Arocha (1984) — Independent Sets in Path Graphs

- **Reference:** J. L. Arocha, *Cienc. Mat. (Havana)* **5**(3) (1984), 103–110.
- **Formula:** The number of independent sets of size $k$ in $P_n$ is $s_k(P_n) = \binom{n - k + 1}{k}$.
- **Used in:** `arXiv:2611.17014v2` Prop. 5.1 to count induced disjoint unions of paths inside $P_n$. *(Scheduled in Phase 1.)*

### Armstrong–Cairns–Jessup (1997) — Star Graphs Sₙ

> **Theorem — Star-Graph Betti Numbers** (ACJ 1997; ABGGLP 2025)  
> *Status: verified · Hypothesis: CharZero k₀*
>
> For the star graph $S_n = K_{1,n}$ ($|V| = n + 1$, $|E| = n$),
>
> $$
> b_p(S_n) = \binom{n + 1}{\lceil p/2 \rceil}\binom{n}{\lfloor p/2 \rfloor},
> \qquad
> b(S_n, 1) = 2 \binom{2n + 1}{n}.
> $$
>
> Proved via the Boolean-lattice raising operator (`BooleanLattice.lean`, `StarBool.lean`).
>
> *Lean: `bettiNumber_starGraph, totalBetti_starGraph` — [`LieCohomology/DaniMainkar/Literature/StarGraphs.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/Literature/StarGraphs.lean)*

### Tirao (2000) — Refined Toral Rank Conjecture Bound

> **Theorem — General 2-Step Nilpotent Tirao Bound** (Tirao 2000)  
> *Status: verified · Hypothesis: any Field k*
>
> For **every** finite-dimensional 2-step nilpotent Lie algebra $L$ over any field $k$ and any central submodule $Z$ with $[L, L] \le Z \le Z(L)$ (in particular $Z = Z(L)$),
>
> $$
> \sum_{p=0}^{\dim L} \dim_k H^p(L, k) \ge 2^{\dim Z + \lfloor (\dim L - \dim Z + 1)/2 \rfloor}.
> $$
>
> Proved by weight-grading $L = V \oplus Z$ (weights $1$ and $2$) and evaluating the weight-stratified Euler characteristic at $i \in \mathbb{Z}[i]$, yielding $(1 - i)^{\dim V} 2^{\dim Z}$.
>
> *Lean: `totalBetti_ge_tirao_general, totalBetti_ge_tirao_center` — [`LieCohomology/ForMathlib/Algebra/Lie/Cohomology/TiraoGeneral.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/ForMathlib/Algebra/Lie/Cohomology/TiraoGeneral.lean)*

> **Theorem — Refined TRC Bound (Dani–Mainkar Graphs)** (Tirao 2000)  
> *Status: verified · Hypothesis: any Field k*
>
> For every finite simple graph $G$ and arbitrary field $k$,
>
> $$
> b(G, 1) \ge 2^{|E| + \lfloor (|V| + 1)/2 \rfloor}.
> $$
>
> As `arXiv:2611.17014v2` Remark 6.2 shows, path graphs beat Tirao's bound by an exponential factor $\bigl(\frac{1 + \sqrt{5}}{2^{3/2}}\bigr)^n \approx 1.14^n$.
>
> *Lean: `totalBetti_ge_tirao` — [`LieCohomology/DaniMainkar/Literature/TiraoBound.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/Literature/TiraoBound.lean)*

---

## Dani–Mainkar & Essential Cohomology

This page synthesizes the modern graph-theoretic literature leading directly to [Path Graphs (`arXiv:2611.17014v2`)](https://sjbevins.github.io/LieCohomology/literature/path-graphs-2611-17014/).

### Dani–Mainkar (2005) & Mainkar (2015)

- **Dani–Mainkar (2005):** Associates to every finite simple graph $G = (V, E)$ the 2-step nilpotent Lie algebra $\mathcal{L}(G)$ spanned by vertices $x_i$ and edges $x_{i,j}$ ($i < j, \{i, j\} \in E$) with $[x_i, x_j] = x_{i,j}$. Formalized in `DaniMainkar/Basic.lean` (`DaniMainkar`, `lowerCentralSeries_two_eq_bot`, `isoEquiv`, `lift`) and `DaniMainkar/Grading.lean`.

> **Theorem — Graph Isomorphism Rigidity** (Mainkar 2015; Aldi–Bevins 2024)  
> *Status: verified · Hypothesis: any Field k*
>
> Two finite simple graphs are isomorphic if and only if their Dani–Mainkar Lie algebras are isomorphic:
>
> $$
> G \cong H \iff \mathcal{L}(G) \cong \mathcal{L}(H).
> $$
>
> Strengthened from characteristic $0$ to **every field $k$** via the derivation-algebra twin-class block structure (`RigidityDeriv.lean`).
>
> *Lean: `iso_iff_lieEquiv` — [`LieCohomology/DaniMainkar/Literature/Rigidity.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/Literature/Rigidity.lean)*

### Pouseele–Tirao (2009) — Symplectic Criterion & b₂(G)

> **Theorem — Symplectic Criterion** (Pouseele–Tirao 2009; Aldi–Bevins 2024 Thm. 13)  
> *Status: verified · Hypothesis: any Field k*
>
> $\mathcal{L}(G)$ admits a symplectic form (closed non-degenerate 2-cochain) if and only if $|V(G)| + |E(G)|$ is even and $G$ admits a **system of distinct representatives** selecting one endpoint from each edge. (Equivalence with per-component $|E(C)| \le |V(C)|$ via Hall's theorem is scheduled in Phase 1.)
>
> *Lean: `hasSymplecticForm_iff` — [`LieCohomology/DaniMainkar/Literature/Symplectic.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/Literature/Symplectic.lean)*

> **Theorem — Low-Degree Betti Numbers b₀, b₁, b₂** (Pouseele–Tirao 2009; ABGGLP 2025 Thm. 26)  
> *Status: verified · Hypothesis: any Field k*
>
> $$
> b_0(G) = 1, \qquad b_1(G) = |V(G)|, \qquad 2b_2(G) + 2t_3(G) = |V|(|V| - 1) + \sum_{v \in V} (\deg v)^2,
> $$
>
> where $t_3(G)$ is the number of triangles ($K_3$ cliques) in $G$. Stated in multiplied-by-2 form to remain exact in `ℕ` over every field $k$.
>
> *Lean: `bettiNumber_zero, bettiNumber_one, bettiNumber_two` — [`LieCohomology/DaniMainkar/Literature/LowDegree.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/Literature/LowDegree.lean)*

### Aldi–Bevins (2024) — Hypergraphs & 2-Step Nilpotent L∞-Algebras

- **Reference:** *J. Pure Appl. Algebra* **228**(6) (2024), 107593 ([`arXiv:2212.13608`](https://arxiv.org/abs/2212.13608)).
- **Formalized ($N = 2$ graph case):** rigidity (`iso_iff_lieEquiv`), SDR symplectic criterion (`hasSymplecticForm_iff`), $b_0(G) = 1$, $b_1(G) = |V|$, and $b_2(G)$ over any field $k$.
- **Formalized (Wave 9 — general simple hypergraphs):** finite simple hypergraphs (including $1$-edges), 2-step nilpotent $L_\infty$-algebras, Maurer–Cartan complex & Graph Bridge, $L_\infty$-rigidity (Thm. 7), SDR symplectic theorem (Thm. 13) + Example 9, deleted-vertex exact sequence (Lem. 13), finite-dimensionality (Thm. 16), Props. 20/25/27, **corrected Prop. 28 (Erratum #3)**, and Examples 21/22/29. See the full companion page [Hypergraphs & $L_\infty$-Algebras (Aldi–Bevins 2024)](https://sjbevins.github.io/LieCohomology/literature/hypergraphs-aldi-bevins/).

### ABGGLP (2025) — Essential Cohomology & Induced-Subgraph Decomposition

- **Reference:** M. Aldi, A. Butler, J. Gardiner, D. Grandini, M. Lichtenwalner, K. Pan, *JPAA* **229**(1) (2025), 107838 ([`arXiv:2402.14188`](https://arxiv.org/abs/2402.14188)).

> **Theorem — Induced-Subgraph Decomposition** (ABGGLP 2025 Def. 15 & Thm. 20)  
> *Status: verified · Hypothesis: Field k*
>
> Because the differential preserves vertex support $S \subseteq V(G)$, the complex decomposes as $\mathcal{C}^\bullet(G) = \bigoplus_{S \subseteq V} \mathcal{C}^\bullet(G, S)$, yielding
>
> $$
> b_p(G) = \sum_{S \subseteq V(G)} \beta_p(G[S]),
> \qquad
> b(G, x) = \sum_{S \subseteq V(G)} \beta(G[S], x),
> $$
>
> together with disjoint-union multiplicativity $\beta(G_1 + G_2, x) = \beta(G_1, x)\beta(G_2, x)$, monotonicity $b_p(G[S]) \le b_p(G)$, and Euler characteristics $b(G, -1) = 0$ ($V \ne \varnothing$) and $\beta(G, -1) = (-1)^{|V|}$.
>
> *Lean: `supportCochain, essentialCohomology, bettiNumber_eq_sum_essential, poincarePoly_eq_sum_essential` — [`LieCohomology/DaniMainkar/Essential.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/Essential.lean)*

> **Lemma — Essential Diagonal of Star Graphs** (ABGGLP 2025)  
> *Status: verified · Hypothesis: CharZero k₀*
>
> For every $n \ge 1$, $\beta_n(S_n) = \binom{n}{\lfloor n/2 \rfloor} - 1$.
>
> *Lean: `essentialBetti_starGraph_diag` — [`LieCohomology/DaniMainkar/Literature/StarGraphs.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/Literature/StarGraphs.lean)*

> **Theorem — Full Essential Betti Numbers of Star Graphs** (ABGGLP 2025 §4)  
> *Status: verified · Hypothesis: CharZero k₀*
>
> Complete closed form for every $\beta_p(S_n)$ across all $n$ and $p$, plus the diagonal specialization $\beta_n(S_n) = \binom{n}{\lfloor n/2 \rfloor} - 1$ (`essentialBetti_starGraph_diag` in `StarGraphs.lean`).
>
> *Lean: `starEssFormula, essentialBetti_starGraph` — [`LieCohomology/DaniMainkar/Literature/StarEssential.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/Literature/StarEssential.lean)*

> **Theorem — 23-Subgraph Formula for b₃(G) & Exact b₃(Kₙ)** (ABGGLP 2025 Thm. 5, Table 1 & Rem. 21)  
> *Status: verified · Hypothesis: CharZero k (vanishing: any Field k)*
>
> Over any field $k$, $\beta_3(G) = 0$ for all $|V(G)| \ge 6$. Over any characteristic-zero field, $b_3(G)$ is an exact weighted count of the 23 canonical induced subgraphs with $|V| \le 5$, yielding
>
> $$
> b_3(K_n) = \binom{n}{2} + 9\binom{n}{3} + 14\binom{n}{4} + 6\binom{n}{5}.
> $$
>
> **Erratum corrected:** ABGGLP (2025) line 911 prints `26` for $\beta_3(K_4)$; kernel-verified Lean certificates establish the exact value **$\beta_3(K_4) = 14$**.
>
> *Lean: `essentialBetti_three_eq_zero_of_six_le, bettiNumber_three_eq_sum_23, bettiNumber_three_top` — [`LieCohomology/DaniMainkar/Literature/DegreeThree.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/Literature/DegreeThree.lean)*

> **Theorem — GGI Solvable Graph Lie Algebras & Cohomology** (ABGGLP 2025 Prop. 10 & Thm. (isothm))  
> *Status: verified · Hypothesis: CharZero k₀*
>
> The Grantcharov–Grantcharov–Iliev solvable extension $\mathcal{L}(G, \Sigma)$ admits an ascending codimension-1 ideal chain (`GraphSolvableChain.lean`), and its Chevalley–Eilenberg cohomology reduces via a Cartan-magic weight-space contracting homotopy to the residual graph plus an abelian torus:
>
> $$
> H^n(\mathcal{L}(G, \Sigma), k_0) \cong H^n(\mathcal{L}(\tilde G + |\Sigma| K_1), k_0),
> \qquad
> \dim H^n = \sum_{i=0}^n b_i(\tilde G)\binom{|\Sigma|}{n - i}.
> $$
>
> **Erratum corrected:** ABGGLP eq. (48) prints $\binom{|\Sigma|}{l}$ instead of the Künneth convolution factor $\binom{|\Sigma|}{n - l}$.
>
> *Lean: `GGISolvable, ggi_isSolvable, ceCohomologyGgiIsoSumGraph, finrank_ceCohomology_ggi` — [`LieCohomology/DaniMainkar/Literature/GraphSolvableCohomology.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/Literature/GraphSolvableCohomology.lean)*

### AGGHK (2026a, 2026b) — Independence Polynomials & Lower Bounds

- **References:** M. Aldi, T. Gabrielsen, D. Grandini, J. Harris, K. Kelley, *Ars Combin.* **169** (2026), 3–18; *JPAA* **230**(7) (2026), 108169 ([`arXiv:2504.19836`](https://arxiv.org/abs/2504.19836)).

> **Theorem — Basic Cohomology & Independence Polynomial of 2-Step Algebras** (AGGHK 2026b)  
> *Status: verified · Hypothesis: any Field k*
>
> Let $H^p_{\mathrm{basic}}(L) \subseteq H^p(L, k)$ be the image of $\Lambda^p(L/[L,L])^*$ under pullback along the abelianization quotient, and set $I(L, x) = \sum_{p=0}^{\dim L} b_p^{\mathrm{basic}}(L)\, x^p$. Then $I(L, 1) \le \sum_p \dim_k H^p(L, k)$, and for every 2-step nilpotent $L$ with $m = \dim(L/[L,L])$ and $z = \dim[L,L]$,
>
> $$
> \binom{m}{p} \le b_p^{\mathrm{basic}}(L) + \begin{cases} 0 & p < 2, \\ z \binom{m}{p-2} & p \ge 2. \end{cases}
> $$
>
> *Lean: `basicCohomology, basicBetti, lieIndepPoly, basicBetti_lower_bound_twoStep` — [`LieCohomology/DaniMainkar/Literature/AGGHKBase.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/Literature/AGGHKBase.lean)*

> **Theorem — Graph Independence Polynomial Equality** (AGGHK 2026b)  
> *Status: verified · Hypothesis: any Field k*
>
> For every finite simple graph $G$ and every field $k$, $b_p^{\mathrm{basic}}(\mathcal{L}(G))$ equals the number $s_p(G)$ of independent sets of size $p$ in $G$, so
>
> $$
> I(\mathcal{L}(G), x) = I(G, x),
> \qquad
> I(G, 1) \le b(G, 1).
> $$
>
> *Lean: `basicBetti_daniMainkar_eq_card_indepSet, lieIndepPoly_daniMainkar_eq, graphIndepPoly_eval_one_le_poincarePoly` — [`LieCohomology/DaniMainkar/Literature/AGGHK.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/Literature/AGGHK.lean)*

### Classical Families: Cycles Cₙ and Complete Graphs Kₙ

> **Theorem — Cycles Cₙ — Peeling Squeeze, Low-Degree & Symplectic Structure** (Classical Families)  
> *Status: verified · Hypothesis: any Field k*
>
> Deleting the last vertex of $C_{n+3}$ gives $P_{n+2}$, while deleting the wrap-around edge gives $P_{n+3}$, yielding the Gysin edge-peeling bounds and two-sided Fibonacci squeeze:
>
> $$
> b_p(P_{n+2}) \le b_p(C_{n+3}),
> \qquad
> b_{p+1}(C_{n+3}) \le b_{p+1}(P_{n+3}) + b_p(P_{n+3}),
> $$
>
> $$
> 2^{n+1} F_{n+4} \le b(C_{n+3}, 1) \le 2^{n+3} F_{n+5}.
> $$
>
> In addition, $b_0(C_n) = 1$, $b_1(C_n) = n$, $2b_2(C_n) = n(n+3)$ for $n \ge 4$, $\mathcal{L}(C_n)$ is symplectic for all $n \ge 3$, and `poincarePoly_cycleGraph_ess_decomp` isolates $\beta(C_n, x)$ from its forest of proper induced subgraphs.
>
> *Lean: `bettiNumber_cycleGraph_ge_pathGraph, bettiNumber_cycleGraph_le_gysin_pathGraph, totalBetti_cycleGraph_bounds, bettiNumber_cycleGraph_two, hasSymplecticForm_cycleGraph` — [`LieCohomology/DaniMainkar/Literature/ClassicalFamilies.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/Literature/ClassicalFamilies.lean)*

> **Theorem — Complete Graphs Kₙ (Free 2-Step Nilpotent Lie Algebras)** (Classical Families; ABGGLP 2025; Sigg 1996)  
> *Status: verified · Hypothesis: any Field k (b₃: CharZero k)*
>
> For the free 2-step nilpotent Lie algebra $\mathcal{L}(K_n)$ of dimension $n + \binom{n}{2}$:
>
> $$
> b_0(K_n) = 1,\quad
> b_1(K_n) = n,\quad
> 3b_2(K_n) = n(n-1)(n+1),
> $$
>
> $$
> \mathcal{L}(K_n) \text{ symplectic} \iff n = 0 \lor n = 3,
> \qquad
> I(\mathcal{L}(K_n), x) = 1 + nx.
> $$
>
> In characteristic $0$, `bettiNumber_completeGraph_three` wraps `bettiNumber_three_top` with exact $\beta_3(K_4) = 14$.
>
> *Lean: `completeGraph_finrank, bettiNumber_completeGraph_two, bettiNumber_completeGraph_three, hasSymplecticForm_completeGraph_iff, lieIndepPoly_completeGraph` — [`LieCohomology/DaniMainkar/Literature/ClassicalFamilies.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/Literature/ClassicalFamilies.lean)*

---

## Hypergraphs & L∞-Algebras (Aldi–Bevins 2024)

This page is the companion guide to **M. Aldi and S. Bevins**, *2-step nilpotent $L_\infty$-algebras and Hypergraphs*, *J. Pure Appl. Algebra* **228**(6) (2024), 107593 ([`arXiv:2212.13608`](https://arxiv.org/abs/2212.13608)), and its verified Lean 4 formalization under [`LieCohomology/Hypergraph/`](https://github.com/sjbevins/LieCohomology/tree/ai-formalization/LieCohomology/Hypergraph) (**17 submodules** re-exported by [`Hypergraph.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/Hypergraph.lean), **10,345 LOC**, zero `sorry`, standard axioms only).

Whereas a finite simple graph $G$ defines a 2-step nilpotent **Lie algebra** $\mathcal{L}(G)$ (Dani–Mainkar 2005), a finite simple **hypergraph** $G = (V, E)$ with nonempty hyperedges $e \subseteq V$ defines a 2-step nilpotent **$L_\infty$-algebra** $L(G) = V \oplus \mathbb{k}E$ whose multilinear alternating brackets $\ell_m : \Lambda^m V \to \mathbb{k}E$ encode all hyperedges of cardinality $m$.

Try presets (`K₃`, `P₃`, Example 9, `K₄⁽³⁾`, `e₄`, `e₃`, `{{1},{1,2}}`) interactively in the [Hypergraph $L_\infty$ Explorer](https://sjbevins.github.io/LieCohomology/examples/explorer/).

---

### 1. Hypergraphs, L∞-Rigidity & the Graph Bridge

A **simple hypergraph** on a finite vertex type $V$ is a finite set $E$ of nonempty subsets $e \subseteq V$ (`SimpleHypergraph V`). Note that **singleton edges** ($\lvert e \rvert = 1$) are explicitly permitted and act as unary differentials $\ell_1(x_v) = x_{\{v\}}$.

In `DaniMainkarHypergraph k G`:
- Vertices $x_v$ sit in $L_\infty$-degree $0$ (so their Maurer–Cartan duals $x_v^*$ have degree $1$, exterior).
- A hyperedge $e$ of size $m$ sits in $L_\infty$-degree $2 - m$ (so its Maurer–Cartan dual $x_e^*$ has degree $m - 1$: **odd / exterior** when $m$ is even, and **even / polynomial** when $m$ is odd).
- Viewing a simple graph $G$ as a $2$-uniform hypergraph (`SimpleHypergraph.ofSimpleGraph G`) recovers the classical Dani–Mainkar Lie algebra `DaniMainkar k G` exactly (`equivDaniMainkar`).

> **Theorem — Hypergraph Isomorphism Rigidity** (Aldi–Bevins 2024, Thm. 7)  
> *Status: verified · Hypothesis: any Field k*
>
> Two finite simple hypergraphs $G$ and $H$ (allowing $1$-edges) are isomorphic if and only if their associated 2-step nilpotent $L_\infty$-algebras are isomorphic:
>
> $$
> G \simeq_h H \iff L(G) \simeq_{L_\infty} L(H).
> $$
>
> Proved over **every field $k$** (without characteristic $0$ or algebraic groups) by extending the derivation-algebra vicinal preorder and twin-class block structure (`RigidityDeriv.lean`).
>
> *Lean: `hypergraph_iso_iff_lInfEquiv` — [`LieCohomology/Hypergraph/Rigidity.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/Hypergraph/Rigidity.lean)*

> **Theorem — Maurer–Cartan Graph Bridge** (Aldi–Bevins 2024, Rem. 7)  
> *Status: verified · Hypothesis: any Field k*
>
> For every finite simple graph $G$, every degree $p$, and every field $k$, the $L_\infty$ Maurer–Cartan Betti numbers of `SimpleHypergraph.ofSimpleGraph G` coincide identically with the Chevalley–Eilenberg Betti numbers of $\mathcal{L}(G)$:
>
> $$
> b_p^{L_\infty}\!\bigl(\mathrm{ofSimpleGraph}(G)\bigr) = b_p^{\mathrm{CE}}\!\bigl(\mathcal{L}(G)\bigr).
> $$
>
> *Lean: `hyperBetti_ofSimpleGraph_eq_bettiNumber` — [`LieCohomology/Hypergraph/GraphBridge.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/Hypergraph/GraphBridge.lean)*

---

### 2. Symplectic L∞-Algebras & SDR Characterization (§3)

A **system of distinct representatives (SDR)** for $G$ (`HasHyperSDR G`) is an injection $f : E \hookrightarrow V$ satisfying $f(e) \in e$ for every hyperedge $e \in E$. By Hall's Marriage Theorem, an SDR exists if and only if $\lvert F \rvert \le \lvert \bigcup_{e \in F} e \rvert$ for all $F \subseteq E$.

> **Theorem — Symplectic SDR Characterization** (Aldi–Bevins 2024, Thm. 13)  
> *Status: verified · Hypothesis: any Field k*
>
> Over **every field $k$** (including characteristic $2$), $L(G)$ admits a graded symplectic form if and only if $\lvert V \rvert + \lvert E \rvert$ is even and $G$ admits an SDR:
>
> $$
> \mathrm{HasHyperSymplecticForm}(k, G)
> \iff
> \mathrm{Even}(\lvert V \rvert + \lvert E \rvert) \;\land\; \mathrm{HasHyperSDR}(G).
> $$
>
> For $2$-uniform graphs, `hasHyperSymplecticForm_ofSimpleGraph_iff` connects directly to `DaniMainkar.HasSymplecticForm`.
>
> *Lean: `hasHyperSymplecticForm_iff` — [`LieCohomology/Hypergraph/Symplectic.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/Hypergraph/Symplectic.lean)*

#### Example 9 — Parity Alone Is Not Sufficient

The connected hypergraph `example9Hypergraph` on $V = \{0,1,2,3,4,5\}$ has the $6$ hyperedges

$$
E = \bigl\{\{0,1\},\; \{0,2\},\; \{1,2\},\; \{2,3\},\; \{1,3\},\; \{3,4,5\}\bigr\}.
$$

Here $\lvert V \rvert + \lvert E \rvert = 6 + 6 = 12$ is even, yet $L(G)$ admits **no** symplectic form over any field (`example9_not_hasHyperSymplecticForm`): the $5$-edge subset $F = \{\{0,1\},\{0,2\},\{1,2\},\{2,3\},\{1,3\}\}$ has neighborhood $N(F) = \{0,1,2,3\}$ of size $4 < 5$, violating Hall's condition (`example9_not_hasHyperSDR`).

---

### 3. Deleted-Vertex Exact Sequence & Finite-Dimensionality (§4)

> *Interactive component `ExactSequenceDiagram` — explore live at [https://sjbevins.github.io/LieCohomology/literature/hypergraphs-aldi-bevins/](https://sjbevins.github.io/LieCohomology/literature/hypergraphs-aldi-bevins/).*

The Maurer–Cartan algebra $C^\bullet(L(G)) = (\operatorname{Sym}(L(G)[1]^\vee), d)$ is exterior in $x_v^*$ (degree $1$) and even-sized $x_e^*$ (odd degree $\lvert e \rvert - 1$), and polynomial in odd-sized $x_e^*$ (even degree $\lvert e \rvert - 1$). When $G$ contains a $1$-edge, $x_{\{v\}}^*$ has degree **$0$**, so each cochain space $C^p(L(G))$ is **infinite-dimensional**.

Nevertheless, deleting a vertex $v$ via the three operators
- $\Delta_v$ (`mcMulVert`): left multiplication by $x_v^*$ (degree $+1$),
- $\theta_v$ (`mcContractVert`): contraction by $x_v^*$ (degree $-1$, with $\theta_v \Delta_v + \Delta_v \theta_v = \mathrm{id}$),
- $\varphi_v$ (`mcMulSingletonEdge`): left multiplication by $x_{\{v\}}^*$ (degree $0$, when $\{v\} \in E$, satisfying $\Delta_v = d\varphi_v - \varphi_v d$)

produces the abstract deleted-vertex exact sequence and proves that cohomology remains finite-dimensional in every degree.

> **Lemma — Deleted-Vertex Long Exact Sequence** (Aldi–Bevins 2024, Lem. 13 & Ex. 15)  
> *Status: verified · Hypothesis: Field k / CharZero k*
>
> For any vertex $v \in V$ and deleted subcomplex $D^\bullet = \operatorname{im}(\theta_v \Delta_v)$ (`hyperDeletedData`, `hyperSingletonData` in `Hypergraph/Cohomology.lean`), there is a long exact sequence over any field $k$:
>
> $$
> \cdots \longrightarrow H^{p-1}(D) \xrightarrow{\;\delta\;} H^{p-1}(D) \xrightarrow{\;\Delta_v\;} H^p(L(G)) \xrightarrow{\;P\;} H^p(D) \xrightarrow{\;\delta\;} H^p(D) \longrightarrow \cdots
> $$
>
> with connecting homomorphism $\delta = \theta_v \circ d$. When $\{v\} \in E$ over a field of characteristic $0$, $\delta$ is locally nilpotent and surjective, yielding $H^p(L(G)) \cong \ker \delta_p$ and a finite product decomposition over incident-edge multisets of cardinality $\ge 2$.
>
> *Lean: `hyperCohomologyEquivOfSingletonEdge` — [`LieCohomology/Hypergraph/SingletonCohom.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/Hypergraph/SingletonCohom.lean)*

> **Theorem — Degreewise Finite-Dimensionality of Cohomology** (Aldi–Bevins 2024, Thm. 16)  
> *Status: verified · Hypothesis: CharZero k*
>
> For every finite simple hypergraph $G$ (even with $1$-edges, where $C^p(L(G))$ is infinite-dimensional) and every degree $p \in \mathbb{N}$, the cohomology space $H^p(L(G))$ is finite-dimensional over $k$. (Without $1$-edges, this holds over **every field $k$** via `moduleFinite_hyperCohomology_of_no_singleton` in `MaurerCartan.lean`.)
>
> *Lean: `hyperCohomology_finite` — [`LieCohomology/Hypergraph/SingletonCohom.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/Hypergraph/SingletonCohom.lean)*

---

### 4. Low-Degree Betti Numbers & Classical Families (§4)

> **Proposition — Zeroth Betti Number** (Aldi–Bevins 2024, Prop. 20)  
> *Status: verified · Hypothesis: CharZero k*
>
> For every finite simple hypergraph $G$ over a field of characteristic $0$, $b_0(G) = 1$. When $G$ has no $1$-edges (`E_1 = ∅`), $b_0(G) = 1$ holds over **every field $k$**.
>
> *Lean: `hyperBetti_zero, hyperBetti_zero_of_no_singleton` — [`LieCohomology/Hypergraph/LowDegree.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/Hypergraph/LowDegree.lean)*

> **Proposition — First Betti Number** (Aldi–Bevins 2024, Prop. 27)  
> *Status: verified · Hypothesis: CharZero k*
>
> For every finite simple hypergraph $G$ over a field of characteristic $0$:
>
> $$
> b_1(G) + \lvert E_1(G) \rvert = \lvert V(G) \rvert + \bigl\lvert \{ e \in E_2(G) : \exists w \in e,\; \{w\} \in E_1(G) \} \bigr\rvert.
> $$
>
> When $G$ has no $1$-edges (`E_1 = ∅`), $b_1(G) = \lvert V(G) \rvert$ (`hyperBetti_one_of_no_singleton`) holds over **every field $k$**.
>
> *Lean: `hyperBetti_one_add_card_oneEdges, hyperBetti_one_of_no_singleton` — [`LieCohomology/Hypergraph/SingletonCohom.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/Hypergraph/SingletonCohom.lean)*

> **Proposition — Betti Numbers Below Minimum Edge Cardinality** (Aldi–Bevins 2024, Prop. 25)  
> *Status: verified · Hypothesis: any Field k (N ≥ 2)*
>
> Suppose $N \ge 2$ and every hyperedge $e \in E$ satisfies $\lvert e \rvert \ge N$. Then over every field $k$:
>
> $$
> b_i(G) = \binom{\lvert V \rvert}{i} \qquad \text{for all } 0 \le i < N.
> $$
>
> For $N = 1$, $i = 0$ holds over characteristic $0$ (`hyperBetti_zero_of_minEdgeCard_one`).
>
> *Lean: `hyperBetti_of_lt_minEdgeCard` — [`LieCohomology/Hypergraph/LowDegree.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/Hypergraph/LowDegree.lean)*

#### Erratum #3 — Proposition 28, Equation (38)

> **Erratum #3 (`arXiv:2212.13608`, Prop. 28 eq. (38)).** The printed formula for $b_N(G)$ (where $N = \min_{e \in E} \lvert e \rvert \ge 2$) contains incorrect signs and omits the $(N{+}1)$-edge set $E_{N+1}$.
>
> | Hypergraph | Printed eq. (38) | Exact / Lean value | Reason |
> |---|---:|---:|---|
> | $P_3$ ($\lvert V \rvert = 3, E_2 = \{\{1,2\},\{2,3\}\}$) | $5$ | **$6$** | $C(3,2) + 2\cdot 2 + 0 - 1 = 6$ |
> | $3K_1$ ($\lvert V \rvert = 3, E = \varnothing$) | $2$ | **$3$** | $C(3,2) + 0 + 0 - 0 = 3$ |
>
> The exact corrected identity holds over **every field $k$** and is proved by Rank–Nullity on $\operatorname{span}\{m : \text{edgeTotal}(m) \le 1\}$ in `LowDegree.lean`.

> **Proposition — Corrected Betti Number b_N at Minimum Edge Cardinality** (Aldi–Bevins 2024, Prop. 28 (Corrected — Erratum #3))  
> *Status: verified · Hypothesis: any Field k (N ≥ 2)*
>
> Let $N \ge 2$ and suppose every hyperedge of $G$ has size $\ge N$. Let $\nu_N(S) = \lvert \{ e \in E_N : e \subseteq S \} \rvert$. Over every field $k$:
>
> $$
> b_N(G) = \binom{\lvert V \rvert}{N} + (\lvert V \rvert - 1)\lvert E_N \rvert + \lvert E_{N+1} \rvert - \sum_{\substack{S \subseteq V \\ \lvert S \rvert = N+1}} \min\!\bigl(\nu_N(S) + \mathbf{1}_{S \in E_{N+1}},\; 1\bigr).
> $$
>
> In the $N$-uniform specialization ($E_{N+1} = \varnothing$), the $\lvert E_{N+1} \rvert$ and indicator terms vanish.
>
> *Lean: `hyperBetti_minEdgeCard, hyperBetti_minEdgeCard_of_isUniform` — [`LieCohomology/Hypergraph/LowDegree.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/Hypergraph/LowDegree.lean)*

#### Worked Examples (Examples 21, 22, 29)

- **Example 21 (`hyperBetti_singleEdge_even`, `hyperBetti_singleEdge_odd` in `SingleEdge.lean`):** For the single-edge hypergraph on $m \ge 2$ vertices:
  - If $m$ is **even** ($x_e^*$ exterior, degree $m - 1$), $b_p$ equals $\binom{m}{p}$ for $p < m$ and $\binom{m}{p - m + 1}$ for $m \le p \le 2m - 1$ over every field $k$ (e.g., $e_4$: $(1, 4, 6, 4, 4, 6, 4, 1)$).
  - If $m$ is **odd** ($x_e^*$ polynomial, degree $m - 1$), $b_p = \binom{m}{((p - 1) \bmod (m - 1)) + 1}$ for all $p \ge 1$ over characteristic $0$ (e.g., $e_3$: $b_p = 3$ for all $p \ge 1$).
- **Example 22 (`hyperBetti_delete_isolated_singleton` in `SingletonCohom.lean`):** Deleting an isolated singleton edge $\{v\}$ (a vertex participating in no edge of size $\ge 2$) leaves all $L_\infty$-Betti numbers invariant over characteristic $0$.
- **Example 29 (`hyperBetti_completeUniform`):** For the complete $r$-uniform hypergraph $K_n^{(r)}$ with $r \ge 2$, over every field $k$:

  $$
  b_r\!\bigl(K_n^{(r)}\bigr) = r \binom{n + 1}{r + 1}.
  $$

  For $K_4^{(3)}$, $3 \binom{5}{4} = 15$, agreeing with corrected Prop. 28: $\binom{4}{3} + (4-1)\cdot 4 + 0 - 1 = 15$.

---

### 5. Module Map (`LieCohomology/Hypergraph/`)

All **18 verified Hypergraph modules** (hub + 17 submodules, 10,345 LOC, 0 `sorry`, standard axioms only) on branch `ai-formalization`:

| Module | LOC | Primary Contents |
|---|---:|---|
| [`Hypergraph.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/Hypergraph.lean) | 48 | Hub module re-exporting all 17 submodules |
| [`Basic.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/Hypergraph/Basic.lean) | 838 | `SimpleHypergraph`, `HypergraphIso`, `DaniMainkarHypergraph`, `LInfEquiv`, `ofSimpleGraph`, `completeUniform`, `singleEdge`, `deleteVertex`, `equivDaniMainkar` |
| [`MaurerCartan.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/Hypergraph/MaurerCartan.lean) | 646 | `MCMonomial`, `MCCochain`, `mcDiff`, `mcDiff_comp_mcDiff`, `HyperCohomology`, `hyperBetti`, `moduleFinite_hyperCohomology_of_no_singleton` |
| [`MaurerCartanOps.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/Hypergraph/MaurerCartanOps.lean) | 548 | `mcMulVert` ($\Delta_v$), `mcContractVert` ($\theta_v$), `mcMulSingletonEdge` ($\varphi_v$) and the 6 exact-sequence operator identities |
| [`PointwiseOps.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/Hypergraph/PointwiseOps.lean) | 195 | Pointwise formulas `mcDiff_apply`, `hyperProj_apply`, `mcContractVert_apply` |
| [`RigidityDeriv.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/Hypergraph/RigidityDeriv.lean) | 866 | `IsHyperDeriv`, `hyperDerivAlg`, `HyperTwinClass`, `HyperBlockAlg` over any field $k$ |
| [`Rigidity.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/Hypergraph/Rigidity.lean) | 591 | `hypergraph_iso_iff_lInfEquiv` (Thm. 7 over every field $k$) |
| [`Symplectic.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/Hypergraph/Symplectic.lean) | 832 | `HasHyperSDR`, `hasHyperSymplecticForm_iff` (Thm. 13), `hasHyperSymplecticForm_ofSimpleGraph_iff`, `example9Hypergraph` |
| [`GraphBridge.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/Hypergraph/GraphBridge.lean) | 880 | `hyperBetti_ofSimpleGraph_eq_bettiNumber` |
| [`GradedCohom.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/Hypergraph/GradedCohom.lean) | 79 | `GradedCohom`, `GradedCohom.congr` |
| [`ExactSeq.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/Hypergraph/ExactSeq.lean) | 879 | `GradedDeletedData`, `GradedSingletonData`, Lemma 13, `connectingCohom_ker_pow_le_range`, `totalCohomEquivKerConnecting`, `kerPolyDerivAddEquiv` |
| [`ConeKernel.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/Hypergraph/ConeKernel.lean) | 390 | `totalCohomEquivKerConn`, Weyl exponential identities, cone-kernel reduction |
| [`ConstTerm.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/Hypergraph/ConstTerm.lean) | 325 | `ConstTermData`, `kerConnEquivConst`, `totalCohomEquivConstCohom` |
| [`SliceComplex.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/Hypergraph/SliceComplex.lean) | 767 | `constSubHyper`, `constDiffHyper`, `deletedDiff_embedSlice`, `constCohomEquivProd` |
| [`Cohomology.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/Hypergraph/Cohomology.lean) | 791 | `hyperDeletedData`, `hyperSingletonData` (Example 15 vertex-deletion instantiation) |
| [`SingletonCohom.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/Hypergraph/SingletonCohom.lean) | 451 | `constTermDataHyper`, `hyperCohomologyEquivOfSingletonEdge`, `hyperCohomology_finite` (Thm. 16), `hyperBetti_delete_isolated_singleton` (Ex. 22), `hyperBetti_one_of_no_singleton`, `hyperBetti_one_add_card_oneEdges` (Prop. 27) |
| [`LowDegree.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/Hypergraph/LowDegree.lean) | 781 | `nuCount`, `hyperBetti_zero` (Prop. 20), `hyperBetti_of_lt_minEdgeCard` (Prop. 25), `hyperBetti_minEdgeCard` (corrected Prop. 28 / Erratum #3), `hyperBetti_completeUniform` (Ex. 29) |
| [`SingleEdge.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/Hypergraph/SingleEdge.lean) | 438 | `hyperBetti_singleEdge_even`, `hyperBetti_singleEdge_odd` (Ex. 21) |

---

## Path Graphs (arXiv:2611.17014v2)

This page is a structured companion to **Aldi, Bevins, Chatzitheodoridis, Da Silva, Frias, and Mejía Gómez**, *Poincaré polynomials of nilmanifolds associated with path graphs*, [`arXiv:2611.17014v2`](https://arxiv.org/abs/2611.17014), and its **verified Lean 4 formalization** in `LieCohomology/DaniMainkar/PathGraphs.lean` (15 submodules: `Defs`, `Exterior`, `Diff`, `TopSplit`, `Bridge`, `Operators`, `EssDixmier`, `OperatorRelations`, `OpDInjective`, `EssRecursion`, `EssPoly`, `TotalPoly`, `Arocha`, `Asymptotics`, and `SaddlePoint`).

All **17 formalized theorems** below (100% of `arXiv:2611.17014v2`, including Phase 1's Cor. 4.4, Prop. 5.1/Arocha, rational generating functions, Thm. 5.5, Thm. 6.1 asymptotic, Rem. 6.2, and Phase 5's Thm. 6.4 saddle-point asymptotics) compile with **zero `sorry`**, **standard axioms only**, and hold over an **arbitrary field `k`** (no `[CharZero k]` hypothesis required).

### 1. Strategy Overview

Direct computation of $H^\bullet(\mathcal{N}(P_n))$ scales exponentially because $\dim \mathcal{C}^\bullet(P_n) = 2^{2n - 1}$. Instead, the paper exploits two facts:

1. Every induced subgraph of $P_n$ is a **disjoint union of smaller paths**.
2. By ABGGLP (2025) Thm. 20, $b(P_n, x)$ is completely determined by $\beta(P_m, x)$ ($m \le n$) via $\beta(G_1 + G_2, x) = \beta(G_1, x)\beta(G_2, x)$.

### 2. Cohomology Operators (§2.3)

With $H_n^k := H^k(P_n)$ and $H_0^\bullet := \operatorname{span}([1])$:

| Operator | Signature | Formula | Role |
|---|---|---|---|
| $I_n$ | $H_{n-1}^\bullet \to H_n^\bullet$ | $[\omega] \mapsto [\omega]$ | Inclusion (monic) |
| $A_n$ | $H_{n-1}^\bullet \to H_n^{\bullet+1}$ | $[\omega] \mapsto [x_n^* \omega]$ | Wedge with new vertex ($A_n A_{n-1} = 0$) |
| $B_n$ | $H_{n-1}^\bullet \to H_n^{\bullet+2}$ | $[\omega] \mapsto [x_n^* x_{n-1,n}^* \omega]$ | Wedge with new vertex & edge (monic) |
| $D_n$ | $H_{n-1}^\bullet \to H_n^{\bullet+2}$ | $[\omega] \mapsto [x_{n-1,n}^* x_{n-1}^* \omega]$ | Auxiliary ($A_{n+1} B_n = D_{n+1} I_n A_n$) |
| $C_n$ | $\kappa_{n-1} \to H_n^{\bullet+1}$ | $[\omega] \mapsto [x_n^* \eta + x_{n-1,n}^* \omega]$ | **Triple Massey product** $\langle x_n^*, x_{n-1}^*, \omega \rangle$ |

### 3. Essential Betti Recursion (§3)

> **Theorem — Coupled (p, q, r, t) Essential Recursion** (Thm. 3.10)  
> *Status: verified · Hypothesis: any Field k*
>
> For all $n \ge 1$ and $k \ge 1$, $\beta_k(P_n) = p_{n,k} + q_{n,k} + r_{n,k} + t_{n,k}$, where for $n, k \ge 3$:
>
> $$
> \begin{aligned}
> p_{n,k} &= r_{n-1,k-1} + t_{n-1,k-1}, \\
> q_{n,k} &= p_{n-1,k-2} + p_{n-2,k-2} + q_{n-1,k-2} + q_{n-2,k-2} + r_{n-1,k-2}, \\
> r_{n,k} &= r_{n-2,k-2} + t_{n-1,k-2} + t_{n-2,k-2}, \\
> t_{n,k} &= p_{n-1,k-1} + p_{n-2,k-1} + q_{n-1,k-1} + q_{n-2,k-1} + r_{n-1,k-1}
> \end{aligned}
> $$
>
> with initial values $p_{1,1} = 1$, $r_{2,2} = 1$, $t_{2,2} = 1$, $t_{3,2} = 1$, $q_{2,3} = 1$.
>
> *Lean: `pathPQRT, pathEssBettiRec, pathEssBetti_eq_rec` — [`LieCohomology/DaniMainkar/PathGraphs/EssRecursion.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/PathGraphs/EssRecursion.lean)*

#### Verified Table of Essential Betti Numbers βₖ(Pₙ) (Table 5)

| $n \setminus k$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **1** | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| **2** | 0 | 2 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| **3** | 0 | 1 | 4 | 3 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| **4** | 0 | 0 | 1 | 8 | 9 | 4 | 1 | 0 | 0 | 0 | 0 |
| **5** | 0 | 0 | 0 | 5 | 17 | 22 | 15 | 5 | 1 | 0 | 0 |
| **6** | 0 | 0 | 0 | 1 | 8 | 37 | 56 | 44 | 22 | 6 | 1 |

### 4. Essential & Total Poincaré Polynomials (§4–§5)

> **Lemma — Scalar & Polynomial Essential Recursions** (Lem. 4.1 & Lem. 4.2)  
> *Status: verified · Hypothesis: any Field k*
>
> For $n \ge 4$:
>
> $$
> \beta_n(x) = x^2 \beta_{n-1}(x) + x^2(3 + x)\beta_{n-2}(x) + x^2(1 + x)\beta_{n-3}(x).
> $$
>
> *Lean: `pathEssBetti_rec_scalar, pathEssPolyRec, pathEssPoincarePoly_rec` — [`LieCohomology/DaniMainkar/PathGraphs/EssPoly.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/PathGraphs/EssPoly.lean)*

> **Theorem — Explicit Essential Poincaré Polynomial** (Thm. 4.3)  
> *Status: verified · Hypothesis: any Field k*
>
> For all $n \ge 3$:
>
> $$
> \beta_{n+1}(x) = x\Theta_n(x) + 2x^2 \Theta_{n-1}(x) + x^2(1+x)\Theta_{n-2}(x).
> $$
>
> *Lean: `thetaPoly, pathEssPoincarePoly_explicit` — [`LieCohomology/DaniMainkar/PathGraphs/EssPoly.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/PathGraphs/EssPoly.lean)*

> **Lemma — Convolution & Total Polynomial Recursion** (Lem. 5.2 & Lem. 5.3)  
> *Status: verified · Hypothesis: any Field k*
>
> For $n \ge 2$, $b_n(x) = \beta_n(x) + \sum_{j=1}^n \beta_{n-j}(x) b_{j-1}(x)$. For $n \ge 1$:
>
> $$
> b_{n+2}(x) = (1 + x^2) b_{n+1}(x) + x(1 + x)^2 b_n(x).
> $$
>
> *Lean: `pathPoincarePoly_convolution, pathPolyRec, pathPoincarePoly_rec` — [`LieCohomology/DaniMainkar/PathGraphs/TotalPoly.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/PathGraphs/TotalPoly.lean)*

> **Theorem — Explicit Total Poincaré Polynomial** (Thm. 5.4)  
> *Status: verified · Hypothesis: any Field k*
>
> For all $n \ge 1$:
>
> $$
> b_{n+1}(x) = (1 + x)\bigl(\Psi_n(x) + x\Psi_{n-1}(x)\bigr).
> $$
>
> *Lean: `psiPoly, pathPoincarePoly_explicit` — [`LieCohomology/DaniMainkar/PathGraphs/TotalPoly.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/PathGraphs/TotalPoly.lean)*

> **Proposition — Strict Unimodality** (Prop. 5.6)  
> *Status: verified · Hypothesis: any Field k*
>
> For all $n$ and $1 \le p \le n - 1$, $b_{n, p-1} < b_{n, p}$.
>
> *Lean: `pathBetti_unimodal` — [`LieCohomology/DaniMainkar/PathGraphs/TotalPoly.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/PathGraphs/TotalPoly.lean)*

### 5. Total Cohomology, Diameter Bound, & Remaining Results (§6)

> *Interactive component `PathAsymptoticsChart` — explore live at [https://sjbevins.github.io/LieCohomology/literature/path-graphs-2611-17014/](https://sjbevins.github.io/LieCohomology/literature/path-graphs-2611-17014/).*

> **Theorem — Exact Fibonacci Formula** (Thm. 6.1)  
> *Status: verified · Hypothesis: any Field k*
>
> For all $n \ge 1$, $b(P_n, 1) = 2^{n-1} F_{n+2}$ (where $F_0 = 0, F_1 = 1$).
>
> *Lean: `pathTotalBetti_eq_fib` — [`LieCohomology/DaniMainkar/PathGraphs/TotalPoly.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/PathGraphs/TotalPoly.lean)*

> **Corollary — Sharp Diameter Lower Bound** (Cor. 6.3)  
> *Status: verified · Hypothesis: any Field k*
>
> For every finite connected simple graph $G$,
>
> $$
> b(G, 1) \ge 2^{\operatorname{diam}(G)} F_{\operatorname{diam}(G) + 3}.
> $$
>
> *Lean: `totalBetti_ge_diam_fib` — [`LieCohomology/DaniMainkar/PathGraphs/TotalPoly.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/PathGraphs/TotalPoly.lean)*

> **Corollary — Order of Vanishing of Essential Polynomials** (Cor. 4.4)  
> *Status: verified · Hypothesis: any Field k*
>
> $\beta_{3r+1}(x) = x^{2r+1} + \cdots$, $\beta_{3r+2}(x) = (3r+2)x^{2r+2} + \cdots$, $\beta_{3r+3}(x) = x^{2r+2} + \cdots$.
>
> *Lean: `pathEssPoincarePoly_vanishing_order` — [`LieCohomology/DaniMainkar/PathGraphs/Asymptotics.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/PathGraphs/Asymptotics.lean)*

> **Proposition — Arocha Independent-Set Composition Formula** (Prop. 5.1 · Arocha (1984))  
> *Status: verified · Hypothesis: any Field k*
>
> The number of $k$-element independent sets of $P_n$ is $s_k(P_n) = \binom{n-k+1}{k}$, and $b_n(x)$ decomposes as the sum over valid path compositions of products of essential polynomials $\beta(P_{n_i}, x)$.
>
> *Lean: `card_indepSet_pathGraph, pathPoincarePoly_eq_sum_runs` — [`LieCohomology/DaniMainkar/PathGraphs/Arocha.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/PathGraphs/Arocha.lean)*

> **Theorem — Rational Generating Functions** (Thm. 4.3 (GF) & Thm. 5.4 (GF))  
> *Status: verified · Hypothesis: any Field k*
>
> As formal power series in $k⟦t⟧$:
>
> $$
> \sum_{n \ge 1} \beta_n(x) t^n = \frac{xt + (2x^2 + x^3)t^2 - x^3 t^3}{1 - x^2 t - x^2(3+x)t^2 - x^2(1+x)t^3}, \qquad
> \sum_{n \ge 0} b_n(x) t^n = \frac{1 + xt}{1 - (1+x^2)t - x(1+x)^2 t^2}.
> $$
>
> *Lean: `pathEssPoincarePoly_gf, pathPoincarePoly_gf` — [`LieCohomology/DaniMainkar/PathGraphs/Asymptotics.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/PathGraphs/Asymptotics.lean)*

> **Theorem — Binet-Style Radical Formula** (Thm. 5.5)  
> *Status: verified · Hypothesis: any Field k (evaluated in ℝ)*
>
> With $\delta(x) = \sqrt{(1+x)^4 + 4x^2}$ and $\psi_\pm(x) = \frac{1}{2}\bigl((1+x^2) \pm \delta(x)\bigr)$:
>
> $$
> b_n(x) = \frac{1+x}{\delta(x)}\bigl((\psi_+^n - \psi_-^n) + x(\psi_+^{n-1} - \psi_-^{n-1})\bigr).
> $$
>
> *Lean: `pathPoincarePoly_binet` — [`LieCohomology/DaniMainkar/PathGraphs/Asymptotics.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/PathGraphs/Asymptotics.lean)*

> **Theorem — Asymptotic Growth & Tirao Gap** (Thm. 6.1 (Asymp.) & Rem. 6.2)  
> *Status: verified · Hypothesis: any Field k (evaluated in ℝ)*
>
> As $n \to \infty$, $b(P_n, 1) \sim \frac{5 + 3\sqrt{5}}{20}(1 + \sqrt{5})^n$. Compared to Tirao's lower bound $2^{n - 1 + \lfloor (n+1)/2 \rfloor}$, the $n$-th root ratio converges to $\frac{1+\sqrt{5}}{2^{3/2}} \approx 1.14 > 1$, demonstrating an exponential gap.
>
> *Lean: `pathTotalBetti_asymptotic, one_lt_path_tirao_gap, pathTotalBetti_tirao_ratio_tendsto` — [`LieCohomology/DaniMainkar/PathGraphs/Asymptotics.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/PathGraphs/Asymptotics.lean)*

> **Theorem — Saddle-Point Asymptotics** (Thm. 6.4)  
> *Status: verified · Hypothesis: any Field k (real Fourier–Laplace proof)*
>
> For any fixed $k \ge 0$, as $n \to \infty$,
>
> $$
> b_{n+k}(P_n) \sim \sqrt{\frac{5 + 3\sqrt{5}}{40\pi n}}\, (1 + \sqrt{5})^n.
> $$
>
> *Lean: `pathBetti_fourier_integral, pathBetti_saddlePoint_scaled, pathBetti_saddlePoint_asymptotic` — [`LieCohomology/DaniMainkar/PathGraphs/SaddlePoint.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/DaniMainkar/PathGraphs/SaddlePoint.lean)*

---

## 1954–2026 Literature Audit & Recent Preprints

This page maintains a complete, searchable audit of the research literature surrounding Chevalley–Eilenberg cohomology of 2-step nilpotent (graph and hypergraph) Lie and $L_\infty$-algebras, spanning **Nomizu (1954)** through **December 31, 2026**.

Status badges distinguish results **verified in Lean 4** (zero `sorry`, standard axioms only), **partially formalized** modules under active expansion, **open / roadmap** targets, and **adjacent / background** works.

> **Synced status:** Both computational findings (now canonically hosted in [`GraphLieDB`](https://sjbevins.github.io/GraphLieDB/)) and the Lean library (**109 modules / 2,908 declarations**, standard axioms only, 0 warnings) are integrated below.

### Complete Coverage Matrix (1954–2026)

> *Interactive component `LiteratureCoverageMatrix` — explore live at [https://sjbevins.github.io/LieCohomology/literature/recent-2026/](https://sjbevins.github.io/LieCohomology/literature/recent-2026/).*

### Highlights of December 2026 Preprints

#### Path Graphs — arXiv:2611.17014v2

Aldi, Bevins, Chatzitheodoridis, Da Silva, Frias, and Mejía Gómez establish the complete Poincaré polynomial theory for path graphs $P_n$, culminating in $b(P_n, 1) = 2^{n-1} F_{n+2}$, the sharp diameter lower bound $b(G, 1) \ge 2^{\operatorname{diam}(G)} F_{\operatorname{diam}(G)+3}$, and the Gaussian saddle-point asymptotic (Thm. 6.4). All **17/17 theorems** are verified over an arbitrary field `k` in `LieCohomology/DaniMainkar/PathGraphs/`. See the [interactive Path Graphs companion](https://sjbevins.github.io/LieCohomology/literature/path-graphs-2611-17014/).

#### Granularity & Cycles — Hanlon–Moon–Park (arXiv:2612.37901v1)

Introduces the **granularity** property for graph Lie algebra cohomology and investigates whether cycles $C_n$ are universally granular. The [GraphLieDB database](https://sjbevins.github.io/GraphLieDB/) (see our [local Gateway](https://sjbevins.github.io/LieCohomology/examples/cohomology-rings/)) confirms **all 7/7 cycles $C_3 \dots C_9$ are granular** (up to $b(C_9, 1) = 39{,}084$), all **18/18** graphs on $n \le 4$ are granular, and identifies the exact smallest non-granular graphs: **$K_{2,3}$ (`DM-5-21`)** and **Butterfly (`DM-5-24`)**, plus the smallest non-granular tree **$\mathrm{DoubleStar}_{2,2}$ (`DM-6-24`)**.

#### Invariant Forms & Deformations — Menet (arXiv:2612.26226v2, arXiv:2612.33761v1)

Studies invariant symmetric forms (dimension $\binom{|V|+1}{2} + t(G)$, where $t(G)$ is the triangle count) and second-degree / deformation dimensions $HL^2(\mathfrak{n}_G, k) = |V|^2 + |E| + \sum_{v \in V} \binom{\deg v}{2}$ for Dani–Mainkar graph Lie algebras — computed for every entry in [GraphLieDB](https://sjbevins.github.io/GraphLieDB/).

#### Additional 2026 Papers Tracked

- **Barrionuevo–Tirao–Vera** ([`arXiv:2604.24638v1`](https://arxiv.org/abs/2604.24638)) — April 2026 preprint in the nilpotent Lie algebra cohomology lineage.
- **Mizoguchi** ([`arXiv:2610.25883v1`](https://arxiv.org/abs/2610.25883)) — October 2026 preprint on graph/nilpotent Lie algebra invariants.
- **Aldi–Gharibian–Rudolph** ([`arXiv:2612.20269v1`](https://arxiv.org/abs/2612.20269)) — December 2026 preprint establishing the QSAT Lie algebra dictionary; **verified in Lean 4** (`DaniMainkar/Literature/QSATDictionary.lean`: `QsatLieAlg`, `qsatBasicCohomDualEquivSatisfying`, `qsatBasicCohom_nontrivial_iff_satisfiable`, over any `[Field k]`).

---

# Part III — Examples, Atlas & GraphLieDB Gateway

---

## Examples & Computational Atlas

This section provides concrete, exact calculations across Dani–Mainkar Lie algebras — designed to be read side by side with the verified Lean 4 library, the interactive explorer, and the standalone [GraphLieDB](https://sjbevins.github.io/GraphLieDB/) canonical database.

- **[GraphLieDB Gateway](https://sjbevins.github.io/LieCohomology/examples/cohomology-rings/)** *(Standalone DB)*
  13,598 canonical graphs (`n ≤ 8`), DuckDB-WASM SQL Lab, exact `ℚ` rings, spectra, and Tier-4 Lean cross-certification.
- **[Graph Cohomology Atlas](https://sjbevins.github.io/LieCohomology/examples/graph-atlas/)** *(23 Graphs · Tier 4)*
  Searchable, filterable Atlas for all 18 graphs on ≤ 4 vertices plus P₅, S₄, C₅, House, and P₆ with mini-SVGs and Lean certificates.
- **[Interactive Explorer](https://sjbevins.github.io/LieCohomology/examples/explorer/)** *(Live Engine)*
  Tap vertices and edges to compute exact BigInt rational Betti numbers, bigraded tables, and Lean 4 snippets.
- **[Heisenberg P₂](https://sjbevins.github.io/LieCohomology/examples/worked-heisenberg-p2/)** *(Dim 3)*
  Every generator, bracket, differential, cocycle, coboundary, and bigraded cell of L(P₂).
- **[Dixmier & Gysin on P₃](https://sjbevins.github.io/LieCohomology/examples/worked-dixmier-p3/)** *(Dim 5)*
  Weight-block matrices, vertex deletion (first triple Massey product C₃), and edge deletion.
- **[Comparing Graph Families](https://sjbevins.github.io/LieCohomology/examples/comparing-families/)** *(Bigraded Tables)*
  P₄ vs S₃ vs K₃+K₁, Paw vs C₄, free 2-step nilpotent K₃ & K₄, and paths vs Tirao's bound.
- **[Kernel Rank Certificates](https://sjbevins.github.io/LieCohomology/examples/rank-certificates/)** *(Kernel-Checked)*
  Explicit D = LR, UDV = I_r certificates verified in Lean without native_decide.

---

## Cohomology Ring Database (GraphLieDB Gateway)

The canonical finite-graph cohomology ring database — exact `ℚ` ring tables, full graph Laplacian and adjacency spectra, DuckDB-WASM SQL Lab, Open Frontier bounties, and side-by-side comparison workbench — now lives in its own dedicated companion repository and web app: **[`sjbevins/GraphLieDB`](https://github.com/sjbevins/GraphLieDB)**.

Separating the two repositories keeps `LieCohomology` focused on **machine-checked Lean 4 proofs** and this **portable Markdown/LaTeX monograph**, while letting `GraphLieDB` scale to **all 13,598 non-isomorphic graphs on $n \le 8$** with fast columnar Parquet queries and community-submitted computational certificates.

### Launch GraphLieDB

- **[Browse Catalog](https://sjbevins.github.io/GraphLieDB/#/browse)** *(Catalog)*
  Faceted LMFDB-style search over canonical `DM-n-rank` graphs, class flags, spectral ranges, torsion, granularity, and Trust Tiers 0–4.
- **[SQL Lab](https://sjbevins.github.io/GraphLieDB/#/sql)** *(DuckDB-WASM)*
  Run live SQL queries directly in your browser over `catalog.parquet`, `spectra.parquet`, and `bigraded.parquet` with scatter and histogram plots.
- **[Frontier & Bounties](https://sjbevins.github.io/GraphLieDB/#/frontier)** *(Open Problems)*
  Inspect unclaimed dense $n = 8$ computational targets, Tier-4 Lean certification bounties, live conjecture tallies, and contributor attribution.
- **[Compare Workbench](https://sjbevins.github.io/GraphLieDB/#/compare?ids=DM-4-9,DM-4-10)** *(Side by Side)*
  Compare 2–4 graphs head to head: overlaid Laplacian spectra, Betti/Essential/Indecomposable profiles, bigraded heatmaps, and invariant diffs.

Direct entry points also exist for permanent dossiers (for example, [`DM-5-21` ($K_{2,3}$, smallest non-granular graph)](https://sjbevins.github.io/GraphLieDB/#/graph/DM-5-21) and [`DM-4-10` ($K_4$, first non-log-concave graph)](https://sjbevins.github.io/GraphLieDB/#/graph/DM-4-10)) and the [CLI & submission guide](https://sjbevins.github.io/GraphLieDB/#/contribute).

### Tier-4 Cross-Certification (`lean-certs.json`)

Every Lean 4 kernel certificate in `LieCohomology` is exported deterministically by `scripts/audit_lean_pr.py --write-certs` into a machine-readable JSON feed published with this site:

- **Live feed:** [`/LieCohomology/data/lean-certs.json`](https://sjbevins.github.io/LieCohomology/data/lean-certs.json)
- **Local verified Atlas:** [23-Graph Cohomology Atlas](https://sjbevins.github.io/LieCohomology/examples/graph-atlas/)
- **Interactive small-graph editor:** [Exact BigInt Explorer](https://sjbevins.github.io/LieCohomology/examples/explorer/)

`GraphLieDB`'s compiler ingests `lean-certs.json` to promote matching canonical graphs to **Trust Tier 4 (Lean 4 Kernel Certified)** — the top rung of the 5-tier ladder:

| Tier | Meaning | Verification |
|---:|---|---|
| **0** | Structural, graph-theoretic, spectral & Lie/Menet invariants | Exact/dual checks in `gldb verify` |
| **1** | Exact Betti, essential, bigraded, granularity & torsion sweep | Dual prime agreement + Poincaré duality |
| **2** | Exact $\mathbb{Q}$ cohomology ring invariants | CRT rational reconstruction + duality |
| **3** | Full explicit $\mathbb{Q}$ cup-product table (`.json.gz`) | Cocycle, coboundary & graded-commutativity gates |
| **4** | **Lean 4 kernel certified** | `LieCohomology` `AuditDecls.lean` — `propext`, `Classical.choice`, `Quot.sound` only |

#### What Is Currently Certified at Tier 4

- **23 finite graphs** from `LieCohomology/Compute/AtlasCerts/` — all 18 graphs on $|V| \le 4$ plus $P_5$, $S_4$, $C_5$, House, and $P_6$ — each matched by canonical `graph6` isomorphism and verified against its compiled Lean theorem name, field hypothesis, and standard axioms only.
- **5 infinite families** certified symbolically for all $n$:
  - Path graphs $P_n$ — `pathTotalBetti_eq_fib`, `pathEssPoincarePoly_rec`, `pathPoincarePoly_rec`, `pathBetti_saddlePoint_asymptotic`
  - Star graphs $S_n$ — `bettiNumber_starGraph`, `totalBetti_starGraph`, `essentialBetti_starGraph`
  - Complete graphs $K_n$ — `bettiNumber_completeGraph_two`, `bettiNumber_completeGraph_three`, `hasSymplecticForm_completeGraph_iff`
  - Cycle graphs $C_n$ — `totalBetti_cycleGraph_bounds`, `bettiNumber_cycleGraph_two`, `hasSymplecticForm_cycleGraph`
  - Edgeless graphs $nK_1$ — `bettiNumber_bot`

### Contributing New Tier-4 Certificates

To upgrade additional `GraphLieDB` graphs to Tier 4, prove their `RankCert` certificate in Lean 4 (no `native_decide`, no `bv_decide`, no `sorry`) and open a PR following [Contributing Lean Proofs & Notes](https://sjbevins.github.io/LieCohomology/guide/contributing-lean/). Once merged, CI regenerates `lean-certs.json` automatically for `GraphLieDB` to ingest.

---

## Graph Cohomology Atlas

Complete exact cohomology invariants over $\mathbb{Q}$ for **all 18 non-isomorphic simple graphs on $\le 4$ vertices**, plus notable 5- and 6-vertex examples ($P_5, S_4, C_5$, House, $P_6$). Every entry is backed by kernel-checked `Matrix.rank_eq_of_cert` Lean 4 theorems and cross-verified by our browser `BigInt` engine.

> *Interactive component `GraphAtlas` — explore live at [https://sjbevins.github.io/LieCohomology/examples/graph-atlas/](https://sjbevins.github.io/LieCohomology/examples/graph-atlas/).*

### Spot-Checking Literature Formulas

- **Pouseele–Tirao $b_2$:** For **Paw** ($t_3 = 1$, degrees `2, 2, 3, 1`): $\binom{4}{2} + \frac{1}{2}(4 + 4 + 9 + 1) - 1 = 6 + 9 - 1 = 14$. For **$C_4$** ($t_3 = 0$, degrees `2, 2, 2, 2`): $6 + \frac{1}{2}(16) - 0 = 14$.
- **Star graphs $S_n$ (ACJ 1997):**
  - $S_3$: $b(S_3, 1) = 2\binom{7}{3} = 70$; $\beta_3(S_3) = \binom{3}{1} - 1 = 2$.
  - $S_4$: $b(S_4, 1) = 2\binom{9}{4} = 252$; $\beta_4(S_4) = \binom{4}{2} - 1 = 5$.
- **Path graphs $P_n$ (`2611.17014v2` Thm. 6.1):** Every path hits the **Fib bound** with exact equality: $2, 6, 20, 64, 208, 672 = 2^{n-1} F_{n+2}$.
- **Euler characteristics (Rem. 2.4):**
  - $b(G, -1) = 0$ for all 23 nonempty graphs.
  - $\beta(\text{Diamond}, -1) = -8 + 27 - 41 + 37 - 17 + 4 - 1 = +1 = (-1)^4$.
  - $\beta(C_5, -1) = -1 + 10 - 40 + 50 - 36 + 20 - 5 + 1 = -1 = (-1)^5$.
- **Disjoint-union multiplicativity:**
  - $\beta(2P_2, x) = (2x^2 + x^3)^2 = 4x^4 + 4x^5 + x^6$.
  - $\beta(P_3 + K_1, x) = (x^2 + 4x^3 + 3x^4 + x^5)x = x^3 + 4x^4 + 3x^5 + x^6$.
  - $\beta(K_3 + K_1, x) = (2x^2 + 9x^3 + 8x^4 + 3x^5 + x^6)x = 2x^3 + 9x^4 + 8x^5 + 3x^6 + x^7$.

---

## Worked Example — Heisenberg P₂

The path graph $P_2$ has 2 vertices and 1 edge: $V = \{1, 2\}$, $E = \{\{1, 2\}\}$. Its Dani–Mainkar Lie algebra $\mathcal{L}(P_2)$ is the **3-dimensional Heisenberg Lie algebra** $\mathfrak{h}_3$.

[Open $P_2$ in Interactive Explorer →](https://sjbevins.github.io/LieCohomology/examples/explorer/?preset=P2)

### 1. Lie Algebra Structure

Basis (ordered as `Lex (V ⊕ OrderedEdge G)`): $x_1, x_2$ (weight 1) and $x_{1,2}$ (weight 2). The only nonzero bracket (up to skew-symmetry) is

$$
[x_1, x_2] = x_{1,2}.
$$

### 2. Chevalley–Eilenberg Differential (`d = -Q`)

| Degree $p$ | Weight $w$ | Basis | $Q(\alpha)$ | $d(\alpha) = -Q(\alpha)$ |
|---:|---:|---|---|---|
| 0 | 0 | $1$ | $0$ | $0$ |
| 1 | 1 | $x_1^*,\; x_2^*$ | $0,\; 0$ | $0,\; 0$ |
| 1 | 2 | $x_{1,2}^*$ | $x_1^* x_2^*$ | $-x_1^* x_2^*$ |
| 2 | 2 | $x_1^* x_2^*$ | $0$ | $0$ |
| 2 | 3 | $x_1^* x_{1,2}^*,\; x_2^* x_{1,2}^*$ | $0,\; 0$ | $0,\; 0$ |
| 3 | 4 | $x_1^* x_2^* x_{1,2}^*$ | $0$ | $0$ |

The only nonzero differential block is the $1 \times 1$ matrix $D_{1,2} = (-1) : C^{1,2} \to C^{2,2}$, killing $x_{1,2}^*$ and rendering $x_1^* x_2^*$ exact.

### 3. Cohomology Basis & Bigraded Table

| $p \setminus w$ | 0 | 1 | 2 | 3 | 4 | $b_p(P_2)$ | $\beta_p(P_2)$ | Representatives |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **0** | **1** | · | · | · | · | 1 | 0 | $1$ (support $\varnothing$) |
| **1** | · | **2** | · | · | · | 2 | 0 | $x_1^*$ ($\{1\}$), $x_2^*$ ($\{2\}$) |
| **2** | · | · | · | **2** | · | 2 | 2 | $x_1^* x_{1,2}^*,\; x_2^* x_{1,2}^*$ (support $\{1,2\}$) |
| **3** | · | · | · | · | **1** | 1 | 1 | $x_1^* x_2^* x_{1,2}^*$ (support $\{1,2\}$) |

- **Poincaré polynomial:** $b(P_2, x) = 1 + 2x + 2x^2 + x^3$ (total $6 = 2^1 F_4$).
- **Essential Poincaré polynomial:** $\beta(P_2, x) = 2x^2 + x^3$.
- **Induced-subgraph check (ABGGLP Thm. 20):**

$$
b(P_2, x) = \underbrace{1}_{\varnothing} + \underbrace{2x}_{\{1\},\,\{2\}} + \underbrace{2x^2 + x^3}_{\{1, 2\}} = 1 + 2x + 2x^2 + x^3.
$$

- **Euler characteristics:** $b(P_2, -1) = 1 - 2 + 2 - 1 = 0$; $\beta(P_2, -1) = 2 - 1 = 1 = (-1)^2$.
- **Symplectic?** No — $\dim \mathcal{L}(P_2) = 3$ is odd.

### 4. Check Against `pathPQRT` & Lean

> *Interactive component `ExactSequenceDiagram` — explore live at [https://sjbevins.github.io/LieCohomology/examples/worked-heisenberg-p2/](https://sjbevins.github.io/LieCohomology/examples/worked-heisenberg-p2/).*

In `LieCohomology/DaniMainkar/PathGraphs/Defs.lean` (re-exported by `PathGraphs.lean`):

- `pathPQRT 2 2 = (0, 0, 1, 1)` $\implies \beta_2(P_2) = 2$.
- `pathPQRT 2 3 = (0, 1, 0, 0)` $\implies \beta_3(P_2) = 1$.
- In `LieCohomology/DaniMainkar/Examples.lean`: `DaniMainkar.pathGraphAlg ℚ 2`.

---

## Worked Example — Dixmier & Gysin on P₃

The path graph $P_3$ (equivalently the star $S_2$) has vertices $\{1, 2, 3\}$ and edges $\{1, 2\}, \{2, 3\}$. Its Dani–Mainkar algebra $\mathcal{L}(P_3)$ has dimension **5** with ordered basis $x_1, x_2, x_3$ (weight 1) and $x_{1,2}, x_{2,3}$ (weight 2), and brackets $[x_1, x_2] = x_{1,2}$, $[x_2, x_3] = x_{2,3}$.

[Open $P_3$ in Interactive Explorer →](https://sjbevins.github.io/LieCohomology/examples/explorer/?preset=P3)

### 1. Complete Bigraded Cohomology Table of P₃

| $p \setminus w$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | $b_p(P_3)$ | $\beta_p(P_3)$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **0** | **1** | · | · | · | · | · | · | · | 1 | 0 |
| **1** | · | **3** | · | · | · | · | · | · | 3 | 0 |
| **2** | · | · | **1** | **5** | · | · | · | · | 6 | 1 |
| **3** | · | · | · | · | **5** | **1** | · | · | 6 | 4 |
| **4** | · | · | · | · | · | · | **3** | · | 3 | 3 |
| **5** | · | · | · | · | · | · | · | **1** | 1 | 1 |

- $b(P_3, x) = 1 + 3x + 6x^2 + 6x^3 + 3x^4 + x^5$ (total **20** $= 2^2 F_5$).
- $\beta(P_3, x) = x^2 + 4x^3 + 3x^4 + x^5$ (`pathEssBettiRec 3` gives `[0, 1, 4, 3, 1]`).
- $H^{2,2}(P_3) = \mathbb{Q} \cdot [x_1^* x_3^*]$ comes from the **non-edge** $\{1, 3\}$.

### 2. All Nonzero Weight-Block Differential Matrices (Q-convention)

Every matrix below has entries in $\{-1, 0, 1\}$ (Lean's `ceDiffMatrix` gives $-Q$):

- **Weight $w = 2$:** $Q_{1,2} : \operatorname{span}(x_{1,2}^*, x_{2,3}^*) \to \operatorname{span}(x_1^* x_2^*, x_1^* x_3^*, x_2^* x_3^*)$:

$$
Q_{1,2} = \begin{pmatrix} 1 & 0 \\ 0 & 0 \\ 0 & 1 \end{pmatrix}, \qquad \operatorname{rank} = 2.
$$

Hence $H^{1,2} = 0$ and $\dim H^{2,2} = 3 - 2 = 1$ (spanned by $[x_1^* x_3^*]$).

- **Weight $w = 3$:** $Q_{2,3} : C^{2,3} \to \operatorname{span}(x_1^* x_2^* x_3^*)$:

$$
Q_{2,3} = \begin{pmatrix} 0 & -1 & 0 & 0 & -1 & 0 \end{pmatrix}, \qquad \operatorname{rank} = 1.
$$

Hence $\dim H^{2,3} = 6 - 1 = 5$ and $H^{3,3} = 0$. The non-trivial cocycle $x_1^* x_{2,3}^* + x_{1,2}^* x_3^*$ lies in $\ker Q_{2,3}$.

- **Weight $w = 4$:** $Q_{2,4} : \operatorname{span}(x_{1,2}^* x_{2,3}^*) \to C^{3,4}$ (6-dim), sending $x_{1,2}^* x_{2,3}^* \mapsto x_1^* x_2^* x_{2,3}^* - x_2^* x_3^* x_{1,2}^*$: rank $1$, giving $\dim H^{3,4} = 5$.

- **Weight $w = 5$:** $Q_{3,5} : \operatorname{span}(x_1^* x_{1,2}^* x_{2,3}^*, x_2^* x_{1,2}^* x_{2,3}^*, x_3^* x_{1,2}^* x_{2,3}^*) \to \operatorname{span}(x_1^* x_2^* x_3^* x_{1,2}^*, x_1^* x_2^* x_3^* x_{2,3}^*)$:

$$
Q_{3,5} = \begin{pmatrix} 1 & 0 & 0 \\ 0 & 0 & -1 \end{pmatrix}, \qquad \operatorname{rank} = 2.
$$

Hence $\dim H^{3,5} = 1$ (spanned by $[x_2^* x_{1,2}^* x_{2,3}^*]$) and $H^{4,5} = 0$.

See [Kernel Rank Certificates](https://sjbevins.github.io/LieCohomology/examples/rank-certificates/) for Lean 4 certificate proofs for $Q_{1,2}$ and $Q_{3,5}$.

### 3. Dixmier Exact Sequence (Peeling Vertex 3)

> *Interactive component `ExactSequenceDiagram` — explore live at [https://sjbevins.github.io/LieCohomology/examples/worked-dixmier-p3/](https://sjbevins.github.io/LieCohomology/examples/worked-dixmier-p3/).*

Let $I = \operatorname{span}(x_1, x_2, x_{1,2}, x_{2,3})$ be `vertexDeletedIdeal R (pathGraph 3) 2`, with $X = x_3$. Then $I \cong \mathcal{L}(P_2) \oplus \mathbb{Q} x_{2,3}$ and $\mathcal{D}^\bullet \cong \mathcal{C}^\bullet(P_2) \oplus x_{2,3}^* \mathcal{C}^\bullet(P_2)$ with differential $D(\theta + x_{2,3}^*\omega) = Q(\theta) - x_{2,3}^* Q(\omega)$.

The Dixmier connecting map is $\delta(\theta + x_{2,3}^*\omega) = x_2^* \omega$. Because $x_2^* x_1^* = Q(-x_{1,2}^*)$ is exact, $[x_1^*] \in \kappa_2^1 = \ker(x_2^* \cdot : H^1(P_2) \to H^2(P_2))$, producing the first **triple Massey product** class:

$$
C_3(A_1([1])) = C_3([x_1^*]) = [x_3^* x_{1,2}^* + x_{2,3}^* x_1^*] \in \mathcal{H}^{2,3}(P_3).
$$

Every class in $\mathcal{H}^\bullet(P_3)$ is accounted for:

- $\mathcal{H}_3^2 = \operatorname{span}(C_3 A_1([1]))$ (dim 1)
- $\mathcal{H}_3^3$ (dim 4):

  $$
  \mathcal{H}_3^3 = \operatorname{span}\bigl(A_3 B_2([1]),\; A_3 C_2 A_1([1]),\; B_3 A_1([1]),\; C_3 B_2([1])\bigr)
  $$

- $\mathcal{H}_3^4$ (dim 3):

  $$
  \mathcal{H}_3^4 = \operatorname{span}\bigl(A_3 B_2 A_1([1]),\; B_3 B_2([1]),\; B_3 C_2 A_1([1])\bigr)
  $$

- $\mathcal{H}_3^5 = \operatorname{span}(B_3 B_2 A_1([1]))$ (dim 1)

### 4. Gysin Exact Sequence (Deleting Edge {2, 3})

> *Interactive component `ExactSequenceDiagram` — explore live at [https://sjbevins.github.io/LieCohomology/examples/worked-dixmier-p3/](https://sjbevins.github.io/LieCohomology/examples/worked-dixmier-p3/).*

Quotienting by $I = \mathbb{Q} x_{2,3}$ gives $\mathcal{L}(P_3)/\langle x_{2,3} \rangle \cong \mathcal{L}(P_2 + K_1)$, which has Betti numbers $(1, 3, 4, 3, 1)$ and extension 2-cocycle $\omega = x_2^* x_3^*$:

$$
\cdots \to H^{p-2}(P_2 + K_1) \xrightarrow{-\smile [x_2^* x_3^*]} H^p(P_2 + K_1) \xrightarrow{\pi^*} H^p(P_3) \xrightarrow{\iota_{x_{2,3}}} H^{p-1}(P_2 + K_1) \to \cdots
$$

In degree $p = 2$:
- $H^0 \to H^2$ has rank **1**, leaving $\operatorname{coker} = 4 - 1 = 3$.
- $H^1 \to H^3$ kills $[x_2^*], [x_3^*]$ and maps $[x_1^*] \mapsto [x_1^* x_2^* x_3^*] = Q(x_{1,2}^* x_3^*) = 0$, leaving $\ker = 3$.
- Hence $b_2(P_3) = 3 + 3 = \mathbf{6}$.

---

## Comparing Graph Families

Total Betti numbers hide rich structural phenomena visible only in the **weight bigrading** $H^{p,w}(\mathcal{L}(G))$ (vertices weight 1, edges weight 2).

### 1. Three Dimension-7 Graphs: P₄ vs S₃ vs K₃ + K₁

All three have $|V| = 4$, $|E| = 3$, and $\dim \mathcal{L}(G) = 7$, yet their cohomology separates cleanly:

| Graph | $b_0, \dots, b_7$ | Total | $H^{2,2}$ | $H^{3,3}$ | Explanation |
|---|---|---:|---:|---:|---|
| **$P_4$** | `1, 4, 11, 16, 16, 11, 4, 1` | 64 | 3 | **0** | No independent set of size 3 |
| **$S_3 = K_{1,3}$** | `1, 4, 12, 18, 18, 12, 4, 1` | 70 | 3 | **1** | The 3 leaves form an independent set ($x_2^* x_3^* x_4^*$) |
| **$K_3 + K_1$** | `1, 4, 11, 20, 20, 11, 4, 1` | 72 | 3 | **0** | $b_3 = 12 + 8 = 20$ via Künneth with $K_1$ |

**P₄ (total 64)**

| $p \setminus w$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **0** | 1 | · | · | · | · | · | · | · | · | · | · |
| **1** | · | 4 | · | · | · | · | · | · | · | · | · |
| **2** | · | · | 3 | 8 | · | · | · | · | · | · | · |
| **3** | · | · | · | · | 14 | 2 | · | · | · | · | · |
| **4** | · | · | · | · | · | 2 | 14 | · | · | · | · |
| **5** | · | · | · | · | · | · | · | 8 | 3 | · | · |
| **6** | · | · | · | · | · | · | · | · | · | 4 | · |
| **7** | · | · | · | · | · | · | · | · | · | · | 1 |

**S₃ (total 70)**

| $p \setminus w$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **0** | 1 | · | · | · | · | · | · | · | · | · | · |
| **1** | · | 4 | · | · | · | · | · | · | · | · | · |
| **2** | · | · | 3 | 9 | · | · | · | · | · | · | · |
| **3** | · | · | · | **1** | 14 | 3 | · | · | · | · | · |
| **4** | · | · | · | · | · | 3 | 14 | **1** | · | · | · |
| **5** | · | · | · | · | · | · | · | 9 | 3 | · | · |
| **6** | · | · | · | · | · | · | · | · | · | 4 | · |
| **7** | · | · | · | · | · | · | · | · | · | · | 1 |

Poincaré duality acts as a 180° rotation sending $(p, w) \mapsto (d - p, W - w)$, where $W = |V| + 2|E| = 10$.

### 2. Two Symplectic Dimension-8 Graphs: Paw vs C₄

Both **Paw** and **$C_4$** have $|V| = 4$, $|E| = 4$, $\dim = 8$, diameter $2$, are **symplectic**, and share $b_0, b_1, b_2 = (1, 4, 14)$, yet they diverge at $p = 3, 4$:

| Graph | $b_3$ | $b_4$ | Total | $H^{4,5}$ | $H^{4,6}$ | $H^{4,7}$ |
|---|---:|---:|---:|---:|---:|---:|
| **$C_4 = K_{2,2}$** | 25 | 28 | 116 | **0** | **28** | **0** |
| **Paw** | 26 | 30 | 120 | **1** | **28** | **1** |

- $C_4$ has **pure middle cohomology** — all 28 classes in $H^4(C_4)$ sit at weight $w = 6$.
- Paw splits $H^4(\text{Paw})$ across weights `5, 6, 7` (`1, 28, 1`).

### 3. Free 2-Step Nilpotent Algebras: K₃ and K₄

Complete graphs give free 2-step nilpotent Lie algebras (Sigg 1996). With zero non-edges, $H^{p,p}(K_n) = 0$ for all $p \ge 2$.

**K₃ (dim 6, total 36)**

| $p \setminus w$ | 0 | 1 | 3 | 4 | 5 | 6 | 8 | 9 | $b_p$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **0** | 1 | · | · | · | · | · | · | · | 1 |
| **1** | · | 3 | · | · | · | · | · | · | 3 |
| **2** | · | · | 8 | · | · | · | · | · | 8 |
| **3** | · | · | · | 6 | 6 | · | · | · | 12 |
| **4** | · | · | · | · | · | 8 | · | · | 8 |
| **5** | · | · | · | · | · | · | 3 | · | 3 |
| **6** | · | · | · | · | · | · | · | 1 | 1 |

**K₄ (dim 10, total 420)**

| $p \setminus w$ | 0 | 1 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 15 | 16 | $b_p$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **0** | 1 | · | · | · | · | · | · | · | · | · | · | · | · | · | · | 1 |
| **1** | · | 4 | · | · | · | · | · | · | · | · | · | · | · | · | · | 4 |
| **2** | · | · | 20 | · | · | · | · | · | · | · | · | · | · | · | · | 20 |
| **3** | · | · | · | 20 | 36 | · | · | · | · | · | · | · | · | · | · | 56 |
| **4** | · | · | · | · | · | 64 | 20 | · | · | · | · | · | · | · | · | 84 |
| **5** | · | · | · | · | · | · | · | 90 | · | · | · | · | · | · | · | 90 |
| **6** | · | · | · | · | · | · | · | · | 20 | 64 | · | · | · | · | · | 84 |
| **7** | · | · | · | · | · | · | · | · | · | · | 36 | 20 | · | · | · | 56 |
| **8** | · | · | · | · | · | · | · | · | · | · | · | · | 20 | · | · | 20 |
| **9** | · | · | · | · | · | · | · | · | · | · | · | · | · | 4 | · | 4 |
| **10** | · | · | · | · | · | · | · | · | · | · | · | · | · | · | 1 | 1 |

### 4. Path Graphs P₁, …, P₆ vs Tirao's Lower Bound

| $n$ | $\dim \mathcal{L}(P_n)$ | Tirao bound $2^{n-1+\lfloor (n+1)/2 \rfloor}$ | Exact $b(P_n, 1) = 2^{n-1} F_{n+2}$ | Ratio $b / \text{Tirao}$ |
|---:|---:|---:|---:|---:|
| 1 | 1 | 2 | 2 | 1.00 |
| 2 | 3 | 4 | 6 | 1.50 |
| 3 | 5 | 16 | 20 | 1.25 |
| 4 | 7 | 32 | 64 | 2.00 |
| 5 | 9 | 128 | 208 | 1.625 |
| 6 | 11 | 256 | 672 | 2.625 |

Asymptotically, the ratio grows as $\bigl(\frac{1 + \sqrt{5}}{2^{3/2}}\bigr)^n \approx 1.144^n$.

---

## Kernel Rank Certificates

Because `Matrix.rank`, `Module.finrank`, and `HomologicalComplex.homology` are `noncomputable` in Mathlib, `LieCohomology` avoids `native_decide` and avoids running Gaussian elimination inside Lean's kernel. Instead, `LieCohomology/ForMathlib/LinearAlgebra/Matrix/RankCert.lean` provides:

```lean
theorem Matrix.rank_eq_of_cert {m n k : Type*} [Fintype m] [Fintype n] [Field k]
    (D : Matrix m n k) (r : ℕ)
    (L : Matrix m (Fin r) k) (R : Matrix (Fin r) n k) (hLR : D = L * R)
    (U : Matrix (Fin r) m k) (V : Matrix n (Fin r) k) (hUDV : U * D * V = 1) :
    D.rank = r
```

The kernel only checks two finite matrix multiplications:

1. **Upper bound (`D.rank ≤ r`):** `D = L * R` factors through `Fin r`.
2. **Lower bound (`r ≤ D.rank`):** `U * D * V = 1` exhibits the $r \times r$ identity matrix as a product through `D`.

### Example 1: Weight-2 Block of P₃ (3 × 2, rank 2)

From [Worked Example — Dixmier & Gysin on $P_3$](https://sjbevins.github.io/LieCohomology/examples/worked-dixmier-p3/), using the Lean sign convention `d = -Q`:

$$
D = \begin{pmatrix} -1 & 0 \\ 0 & 0 \\ 0 & -1 \end{pmatrix}.
$$

Choose $r = 2$, $L = D$, $R = I_2$, $U = \begin{pmatrix} -1 & 0 & 0 \\ 0 & 0 & -1 \end{pmatrix}$, and $V = I_2$. Then $LR = D$ and $UDV = I_2$, certifying `D.rank = 2` using only `propext`, `Classical.choice`, and `Quot.sound`.

### Example 2: Weight-5 Block of P₃ (2 × 3, rank 2)

$$
D = \begin{pmatrix} -1 & 0 & 0 \\ 0 & 0 & 1 \end{pmatrix}.
$$

Choose $r = 2$, $L = I_2$, $R = D$, $U = I_2$, and $V = \begin{pmatrix} -1 & 0 \\ 0 & 0 \\ 0 & 1 \end{pmatrix}$. Then $LR = D$ and $UDV = I_2$.

### Lean 4 Proof Template

```lean
import LieCohomology.ForMathlib.LinearAlgebra.Matrix.RankCert

open Matrix

example : (!![(-1 : ℚ), 0; 0, 0; 0, -1] : Matrix (Fin 3) (Fin 2) ℚ).rank = 2 := by
  let D : Matrix (Fin 3) (Fin 2) ℚ := !![-1, 0; 0, 0; 0, -1]
  let U : Matrix (Fin 2) (Fin 3) ℚ := !![-1, 0, 0; 0, 0, -1]
  refine Matrix.rank_eq_of_cert D 2 D 1 ?_ U 1 ?_
  · simp
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [D, U, Matrix.mul_apply, Fin.sum_univ_three]
```

*(Ready to paste into any file importing `RankCert`, using only standard Lean axioms.)*

### How This Scales

For larger graphs, `LieCohomology/Compute/RREF.lean` (`computeRankCert`) runs fast `#eval` Gauss–Jordan elimination over $\mathbb{Q}$ or $\mathbb{F}_p$ outside the kernel to generate `(r, L, R, U, V)`, which you then verify inside Lean solely via `rank_eq_of_cert`. Phase 2 will generate certified blocks for all **23 graphs** in the Atlas.

---

# Part IV — Interactive Lab

---

## Interactive Explorer

Explore both **Dani–Mainkar graph Lie algebras** $\mathcal{L}(G)$ (using exact `BigInt` rational arithmetic and the `(vertex support, weight)` direct-sum decomposition) and **Aldi–Bevins hypergraph $L_\infty$-algebras** (with smooth convex-hull hyperedge drawing, exact bipartite-matching SDR certificates, Hall witnesses, Hilbert series, and Erratum #3 verification).

On **iPhone**, the editor stacks cleanly for one-handed use with 44px touch targets. On **iPhone Duo / foldables** and desktop, the canvas stays anchored on the left while live cohomology tables update on the right — hinge-aware so nothing crosses the fold.

> *Interactive component `DaniMainkarExplorer` — explore live at [https://sjbevins.github.io/LieCohomology/examples/explorer/](https://sjbevins.github.io/LieCohomology/examples/explorer/).*

### What Is Checked Live?

#### Graph Mode (L(G))

1. **Symplectic criterion** (Pouseele–Tirao 2009; Aldi–Bevins 2024 Thm. 13): checks that $|V| + |E|$ is even and every connected component satisfies $|E_C| \le |V_C|$.
2. **Diameter Fibonacci bound** (`arXiv:2611.17014v2` Cor. 6.3): $2^{\operatorname{diam}(G)} F_{\operatorname{diam}(G) + 3}$.
3. **Tirao refined TRC bound** (Tirao 2000): $2^{\dim \mathfrak{z} + \lfloor (\operatorname{codim} \mathfrak{z} + 1)/2 \rfloor}$, accounting for isolated vertices in $\mathfrak{z}$.
4. **Euler characteristics** (`arXiv:2611.17014v2` Rem. 2.4): verifies $b(G, -1) = 0$ and $\beta(G, -1) = (-1)^{|V|}$.
5. **Exact bigraded table** $\dim H^{p,w}(\mathcal{L}(G), \mathbb{Q})$ (vertex duals weight 1, edge duals weight 2).

#### Hypergraph L∞ Mode

1. **SDR & Hall witness** (Aldi–Bevins 2024 Thm. 13): exact bipartite matching assigning each hyperedge a distinct incident vertex, or an explicit Hall obstruction $|F| > |N(F)|$.
2. **Hilbert series & graded dimensions**: handles both finite-dimensional cochain spaces and infinite-dimensional singleton-edge polynomial factors $k[x_e^*]$.
3. **Erratum #3 / Corrected Prop. 28**: computes $b_N(G) = \binom{|V|}{N} + (|V|-1)|E_N| + |E_{N+1}| - \sum_{|S|=N+1} \min(\nu_N(S) + \mathbf{1}_{S \in E_{N+1}}, 1)$ and compares directly against the printed equation (38).

---

# Part V — Community Contributions

---

## Community Contributions

This directory holds **community-contributed monograph notes** written in pure, portable CommonMark (`*.md`). Anyone contributing a verified theorem to `LieCohomology` can drop a note right here without touching Astro, React, or existing chapters.

### How to Add a Note

1. Add your verified theorem metadata to [`theorems/contributions.yml`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/theorems/contributions.yml) (validated against `schema/theorem.schema.json`).
2. Create `monograph/contributions/<short-slug>.md` with YAML frontmatter:

   ```markdown
   ---
   title: Your Topic Title
   description: One-sentence summary of the formalized result.
   author: Your Name (@github-handle)
   ---

   Introduce the paper or theorem, cite its arXiv identifier, and embed your
   registered theorem box directly from YAML:

   :::theorem{id="your-theorem-id"}
   Mathematical statement in standard `$...$` / `$$...$$` LaTeX.
   :::
   ```

3. Keep prose free of JSX/MDX imports, and use Unicode subscripts/superscripts in headings (`## Bounds for Gₙ`) rather than raw `$...$` math.
4. Run `python scripts/audit_lean_pr.py --all`, `python scripts/compile_monograph.py`, and `python scripts/export_monograph.py` — your note is automatically included in the website, the standalone `.md` book, and the `.tex` book.

See [Contributing Lean Proofs & Notes](https://sjbevins.github.io/LieCohomology/guide/contributing-lean/) for the full Lean verification checklist and PR Audit Bot reference.

---

# Appendix A — Complete Theorem-to-Lean Index

| ID | Citation | Title | Hypothesis | Status | Lean File |
|---|---|---|---|---|---|
| `dm-basic` | Dani–Mainkar (2005), §1 | 2-step nilpotent graph Lie algebra L(G) | CommRing R | verified | `DaniMainkar/Basic.lean` |
| `mainkar-rigidity` | Mainkar (2015); Aldi–Bevins (2024), Thm. | Graph isomorphism rigidity | any Field k | verified | `DaniMainkar/Literature/Rigidity.lean` |
| `b0-b1` | Nomizu (1954); Pouseele–Tirao (2009), Prop. 20 / Thm. 26 | Zeroth and first Betti numbers | any Field k | verified | `DaniMainkar/Literature/LowDegree.lean` |
| `b2` | Pouseele–Tirao (2009); ABGGLP (2025), Thm. 26 | Second Betti number formula | any Field k | verified | `DaniMainkar/Literature/LowDegree.lean` |
| `symplectic-sdr` | Pouseele–Tirao (2009); Aldi–Bevins (2024), Thm. 13 | Symplectic criterion via SDR | any Field k | verified | `DaniMainkar/Literature/Symplectic.lean` |
| `poincare-duality` | Classical (unimodular), Duality | Poincaré duality for Dani–Mainkar algebras | any Field k | verified | `DaniMainkar/Literature/PoincareDuality.lean` |
| `abelian-bot` | Classical (abelian), Base | Betti numbers of edgeless graphs | any Field k | verified | `DaniMainkar/Literature/LowDegree.lean` |
| `acj-stars` | Armstrong–Cairns–Jessup (1997), Thm. | Explicit Betti numbers of star graphs Sₙ | CharZero k₀ | verified | `DaniMainkar/Literature/StarGraphs.lean` |
| `tirao-bound` | Tirao (2000), Thm. | Refined toral rank conjecture bound (graphs) | any Field k | verified | `DaniMainkar/Literature/TiraoBound.lean` |
| `plan-hall-sdr` | Pouseele–Tirao (2009), Hall equiv. | SDR equivalence with per-component bound |E(C)| ≤ |V(C)| | any Field k | verified | `DaniMainkar/Literature/SymplecticHall.lean` |
| `cycles-cn` | Classical Families, Cₙ | Cycles Cₙ: Fibonacci squeeze, low-degree, symplectic & ABGGLP split | any Field k | verified | `DaniMainkar/Literature/ClassicalFamilies.lean` |
| `complete-kn` | Classical Families; Sigg (1996), Kₙ | Complete graphs Kₙ: low-degree Betti, symplectic & independence poly | any Field k (b₃: CharZero) | verified | `DaniMainkar/Literature/ClassicalFamilies.lean` |
| `plan-sigg` | Kostant (1961); Sigg (1996), Thm. | Full Schur-functor / Laplacian decomposition of H•(L(Kₙ)) | CharZero k₀ | planned | `Follow-up` |
| `pt-contact` | Pouseele–Tirao (2009), Contact | Contact structure classification for graph Lie algebras | any Field k | verified | `DaniMainkar/Literature/Contact.lean` |
| `abgglp-def15` | ABGGLP (2025), Def. 15 | Support subcomplexes & essential cohomology | Field k | verified | `DaniMainkar/Essential.lean` |
| `abgglp-thm20` | ABGGLP (2025), Thm. 20 | Induced-subgraph decomposition | Field k | verified | `DaniMainkar/Essential.lean` |
| `abgglp-sum` | arXiv:2611.17014v2, Eq. (2) | Disjoint-union multiplicativity | Field k | verified | `DaniMainkar/Essential.lean` |
| `abgglp-euler` | arXiv:2611.17014v2, Rem. 2.4 & 2.7 | Euler characteristics & induced monotonicity | Field k | verified | `DaniMainkar/Essential.lean` |
| `abgglp-star-diag` | ABGGLP (2025), Lem. | Essential diagonal Betti number of stars Sₙ | CharZero k₀ | verified | `DaniMainkar/Literature/StarGraphs.lean` |
| `abgglp-disjoint-union` | ABGGLP (2025), Prop. | Disjoint-union Künneth multiplicativity for full Betti numbers | any Field k | verified | `DaniMainkar/Literature/DisjointUnion.lean` |
| `abgglp-star-all` | ABGGLP (2025), §4 | Full essential Betti numbers β_p(Sₙ) of star graphs | CharZero k₀ | verified | `DaniMainkar/Literature/StarEssential.lean` |
| `abgglp-atlas23` | ABGGLP (2025), Atlas | Kernel-verified Poincaré & essential certificates for all 23 Atlas graphs | CharZero k₀ / Field k | verified | `Compute/AtlasCerts/C5HouseFull.lean` |
| `abgglp-deg3-vanish` | ABGGLP (2025), Rem. 21 | Vanishing of essential degree-3 cohomology on ≥ 6 vertices | any Field k | verified | `DaniMainkar/Literature/DegreeThree.lean` |
| `abgglp-thm5-b3` | ABGGLP (2025), Thm. 5 | Explicit 23-subgraph formula for the third Betti number b₃(G) | CharZero k | verified | `DaniMainkar/Literature/DegreeThree.lean` |
| `abgglp-b3-kn` | ABGGLP (2025), Cor. (b₃(Kₙ)) | Exact b₃(Kₙ) (correcting line-911 typo β₃(K₄): 26 → 14) | CharZero k | verified | `DaniMainkar/Literature/DegreeThree.lean` |
| `abgglp-ggi-solvable` | ABGGLP (2025), Prop. 10 | GGI solvable graph Lie algebras & codimension-1 ideal chain | CommRing R / Field k | verified | `DaniMainkar/Literature/GraphSolvableChain.lean` |
| `abgglp-ggi-isothm` | ABGGLP (2025), Thm. (isothm) | Cohomology of GGI solvable graph Lie algebras (fixing eq. (48) index) | CharZero k₀ | verified | `DaniMainkar/Literature/GraphSolvableCohomology.lean` |
| `abgglp-extras` | ABGGLP (2025), Prop. 10 & Rem. 21 | GGI complete solvability, support vanishing & star Stirling asymptotic | any Field k | verified | `DaniMainkar/Literature/ABGGLPExtras.lean` |
| `ce-basic` | Cartan–Eilenberg (1956), Ch. XIII | General Chevalley–Eilenberg cochains & differential | CommRing R | verified | `ForMathlib/Algebra/Lie/Cohomology/Basic.lean` |
| `ce-low-degree` | Mathlib Algebra.Lie.Cochain, Compat. | Exact compatibility with d₁₂ and d₂₃ | CommRing R | verified | `ForMathlib/Algebra/Lie/Cohomology/LowDegree.lean` |
| `cartan-magic` | Cartan (1950), Magic | Cartan magic formula | CommRing R | verified | `ForMathlib/Algebra/Lie/Cohomology/CartanMagic.lean` |
| `ce-d2` | Cartan–Eilenberg (1956), Complex | Cochain complex property d² = 0 & cohomology Hⁿ(L, M) | CommRing R | verified | `ForMathlib/Algebra/Lie/Cohomology/CartanMagic.lean` |
| `dixmier-les` | Dixmier (1955), SES / LES | Codimension-1 ideal exact sequence | CommRing R | verified | `ForMathlib/Algebra/Lie/Cohomology/Dixmier.lean` |
| `gysin-ses` | Gysin / Hochschild–Serre, SES | 1-dimensional central ideal exact sequence | CommRing R | verified | `ForMathlib/Algebra/Lie/Cohomology/Gysin.lean` |
| `cup-product` | Chevalley–Eilenberg (1948), Cup | Factorial-free cup product & graded Leibniz rule | CommRing R | verified | `ForMathlib/Algebra/Lie/Cohomology/CupProduct.lean` |
| `poincare-duality-general` | Classical (unimodular), Duality | General Poincaré duality & unimodularity criterion | any Field k | verified | `ForMathlib/Algebra/Lie/Cohomology/PoincareDuality.lean` |
| `dixmier-bounds` | Dixmier (1955), Thm. 1 | Nilpotent Betti lower bounds from Dixmier sequence | any Field k | verified | `ForMathlib/Algebra/Lie/Cohomology/DixmierBounds.lean` |
| `tirao-general` | Tirao (2000), Thm. | General 2-step nilpotent Betti lower bound | any Field k | verified | `ForMathlib/Algebra/Lie/Cohomology/TiraoGeneral.lean` |
| `rank-cert` | LieCohomology, Cert. | Zero-extra-axiom kernel rank certificate | Field k | verified | `ForMathlib/LinearAlgebra/Matrix/RankCert.lean` |
| `plan-gysin-cup` | Gysin / Hochschild–Serre, Connecting map | Gysin connecting homomorphism δ([β]) = −[β ⌣ ω] | CommRing R | verified | `ForMathlib/Algebra/Lie/Cohomology/GysinCup.lean` |
| `plan-kunneth` | Chevalley–Eilenberg (1948), Ring & Künneth | Bundled cohomology ring & Künneth formula | any Field k | verified | `ForMathlib/Algebra/Lie/Cohomology/Kunneth.lean` |
| `hg-basic` | Aldi–Bevins (2024), Def. 6 | Simple hypergraphs & 2-step nilpotent L∞-algebras | any Field k | verified | `Hypergraph/Basic.lean` |
| `hg-rigidity` | Aldi–Bevins (2024), Thm. 7 | Hypergraph L∞-isomorphism rigidity (any field) | any Field k | verified | `Hypergraph/Rigidity.lean` |
| `hg-symplectic` | Aldi–Bevins (2024), Thm. 13 | Symplectic SDR characterization (incl. char 2) | any Field k | verified | `Hypergraph/Symplectic.lean` |
| `hg-example9` | Aldi–Bevins (2024), Ex. 9 | Connected |V|=|E|=6 hypergraph failing Hall SDR | any Field k | verified | `Hypergraph/Symplectic.lean` |
| `hg-graph-bridge` | Aldi–Bevins (2024), Rem. 7 | Maurer–Cartan to Chevalley–Eilenberg graph bridge | any Field k | verified | `Hypergraph/GraphBridge.lean` |
| `hg-lemma13` | Aldi–Bevins (2024), Lem. 13 | Deleted-vertex exact sequence & singleton cone kernel | Field k / CharZero k | verified | `Hypergraph/SingletonCohom.lean` |
| `hg-thm16` | Aldi–Bevins (2024), Thm. 16 | Degreewise finite-dimensionality of hypergraph cohomology | CharZero k (no 1-edges: any Field) | verified | `Hypergraph/SingletonCohom.lean` |
| `hg-prop20` | Aldi–Bevins (2024), Prop. 20 | Zeroth hypergraph Betti number b₀(G) = 1 | CharZero k (no 1-edges: any Field) | verified | `Hypergraph/LowDegree.lean` |
| `hg-prop25` | Aldi–Bevins (2024), Prop. 25 | Betti numbers below minimum edge cardinality | any Field k (N=1: CharZero) | verified | `Hypergraph/LowDegree.lean` |
| `hg-prop27` | Aldi–Bevins (2024), Prop. 27 | First hypergraph Betti number b₁(G) with 1-edges | CharZero k (no 1-edges: any Field) | verified | `Hypergraph/SingletonCohom.lean` |
| `hg-prop28-erratum3` | Aldi–Bevins (2024), Prop. 28 (Err. #3) | Corrected b_N formula at minimum edge cardinality N ≥ 2 | any Field k | verified | `Hypergraph/LowDegree.lean` |
| `hg-ex21` | Aldi–Bevins (2024), Ex. 21 | Single-edge hypergraph Betti numbers (even & odd) | even: any Field; odd: CharZero | verified | `Hypergraph/SingleEdge.lean` |
| `hg-ex22` | Aldi–Bevins (2024), Ex. 22 | Deleting an isolated singleton edge preserves all Betti numbers | CharZero k | verified | `Hypergraph/SingletonCohom.lean` |
| `hg-ex29` | Aldi–Bevins (2024), Ex. 29 | Complete r-uniform hypergraph Kₙ⁽ʳ⁾ | any Field k | verified | `Hypergraph/LowDegree.lean` |
| `hg-kunneth-du` | Aldi–Bevins (2024), Ex. 30 | Hypergraph disjoint-union Künneth formula (no 1-edges) | any Field k | verified | `Hypergraph/DisjointUnion.lean` |
| `pg-thm310` | arXiv:2611.17014v2, Thm. 3.10 | Coupled (p, q, r, t) essential recursion | any Field k | verified | `DaniMainkar/PathGraphs/EssRecursion.lean` |
| `pg-lem41` | arXiv:2611.17014v2, Lem. 4.1 | Scalar recursion for β_{n,k} (n, k ≥ 4) | any Field k | verified | `DaniMainkar/PathGraphs/EssPoly.lean` |
| `pg-lem42` | arXiv:2611.17014v2, Lem. 4.2 | Essential Poincaré polynomial recursion | any Field k | verified | `DaniMainkar/PathGraphs/EssPoly.lean` |
| `pg-thm43` | arXiv:2611.17014v2, Thm. 4.3 | Explicit essential Poincaré polynomial via Θ_ℓ(x) | any Field k | verified | `DaniMainkar/PathGraphs/EssPoly.lean` |
| `pg-lem52` | arXiv:2611.17014v2, Lem. 5.2 | Path convolution identity | any Field k | verified | `DaniMainkar/PathGraphs/TotalPoly.lean` |
| `pg-lem53` | arXiv:2611.17014v2, Lem. 5.3 | Total Poincaré polynomial recurrence | any Field k | verified | `DaniMainkar/PathGraphs/TotalPoly.lean` |
| `pg-thm54` | arXiv:2611.17014v2, Thm. 5.4 | Explicit total Poincaré polynomial via Ψ_ℓ(x) | any Field k | verified | `DaniMainkar/PathGraphs/TotalPoly.lean` |
| `pg-prop56` | arXiv:2611.17014v2, Prop. 5.6 | Strict unimodality of path Betti numbers | any Field k | verified | `DaniMainkar/PathGraphs/TotalPoly.lean` |
| `pg-thm61` | arXiv:2611.17014v2, Thm. 6.1 | Exact Fibonacci formula for total Betti numbers | any Field k | verified | `DaniMainkar/PathGraphs/TotalPoly.lean` |
| `pg-cor63` | arXiv:2611.17014v2, Cor. 6.3 | Sharp diameter lower bound on all connected graphs | any Field k | verified | `DaniMainkar/PathGraphs/TotalPoly.lean` |
| `plan-cor44` | arXiv:2611.17014v2, Cor. 4.4 | Order of vanishing of essential polynomials βₙ(x) | any Field k | verified | `DaniMainkar/PathGraphs/Asymptotics.lean` |
| `plan-prop51` | arXiv:2611.17014v2; Arocha (1984), Prop. 5.1 | Independent-set composition formula for bₙ(x) | any Field k | verified | `DaniMainkar/PathGraphs/Arocha.lean` |
| `pg-gf-ess` | arXiv:2611.17014v2, Thm. 4.3 (GF) | Rational generating function for essential path polynomials | any Field k | verified | `DaniMainkar/PathGraphs/Asymptotics.lean` |
| `pg-gf-tot` | arXiv:2611.17014v2, Thm. 5.4 (GF) | Rational generating function for total path polynomials | any Field k | verified | `DaniMainkar/PathGraphs/Asymptotics.lean` |
| `plan-thm55` | arXiv:2611.17014v2, Thm. 5.5 | Binet-style algebraic formula for bₙ(x) | any Field k (over ℝ) | verified | `DaniMainkar/PathGraphs/Asymptotics.lean` |
| `pg-asymp-61` | arXiv:2611.17014v2, Thm. 6.1 (Asymp.) | Exact asymptotic growth of total path Betti numbers | any Field k (over ℝ) | verified | `DaniMainkar/PathGraphs/Asymptotics.lean` |
| `pg-tirao-gap` | arXiv:2611.17014v2, Rem. 6.2 | Exponential gap between b(Pₙ, 1) and the Tirao bound | any Field k (over ℝ) | verified | `DaniMainkar/PathGraphs/Asymptotics.lean` |
| `path-thm64` | arXiv:2611.17014v2, Thm. 6.4 | Saddle-point asymptotics for bₙ₊ₖ(Pₙ) | any Field k | verified | `DaniMainkar/PathGraphs/SaddlePoint.lean` |
| `agghk-2026b-base` | AGGHK (2026b), arXiv:2504.19836 | Basic cohomology & Lie independence polynomial | any Field k | verified | `DaniMainkar/Literature/AGGHKBase.lean` |
| `agghk-2026b-graph` | AGGHK (2026b), JPAA 230(7) | Independence polynomial equality for Dani–Mainkar algebras | any Field k | verified | `DaniMainkar/Literature/AGGHK.lean` |
| `agghk-bounds` | AGGHK (2026b), Prop. 20, Thm. 27, Cor. 28 | Lie independence number & abelian subalgebra real upper bounds | any Field k / ℝ | verified | `DaniMainkar/Literature/AGGHKBounds.lean` |
| `hmp-granular` | Hanlon–Moon–Park (2026), 2612.37901v1 | Multidegree cohomology & granularity of star graphs | CharZero k₀ (stars) | verified | `DaniMainkar/Literature/MultidegreeStar.lean` |
| `menet-inv-sym` | Menet (2026a/b), 2612.26226v2 & 2612.33761v1 | Threshold graphs, invariant symmetric forms & weight −3 adjoint cocycles | any Field k | verified | `DaniMainkar/Literature/VicinalAdjoint.lean` |
| `agr-qsat` | Aldi–Gharibian–Rudolph (2026), 2612.20269v1 | QSAT Lie algebra dictionary & basic cohomology satisfiability | any Field k | verified | `DaniMainkar/Literature/QSATDictionary.lean` |

# Appendix B — Tier-4 Lean-Certified 23-Graph Atlas

| ID | g6 | Name | Theorem | Total b |
|---|---|---|---|---:|
| `` | `@` | K₁ = P₁ | `LieCohomology.Compute.AtlasCerts.bettiNumber_k1` | 2 |
| `` | `A?` | 2K₁ | `LieCohomology.Compute.AtlasCerts.bettiNumber_2k1` | 4 |
| `` | `A_` | P₂ = K₂ | `LieCohomology.Compute.AtlasCerts.bettiNumber_p2` | 6 |
| `` | `B?` | 3K₁ | `LieCohomology.Compute.AtlasCerts.bettiNumber_3k1` | 8 |
| `` | `BG` | P₂ + K₁ | `LieCohomology.Compute.AtlasCerts.bettiNumber_p2_k1` | 12 |
| `` | `BW` | P₃ = S₂ | `LieCohomology.Compute.AtlasCerts.bettiNumber_p3` | 20 |
| `` | `Bw` | K₃ = C₃ | `LieCohomology.Compute.AtlasCerts.bettiNumber_k3` | 36 |
| `` | `C?` | 4K₁ | `LieCohomology.Compute.AtlasCerts.bettiNumber_4k1` | 16 |
| `` | `C@` | P₂ + 2K₁ | `LieCohomology.Compute.AtlasCerts.bettiNumber_p2_2k1` | 24 |
| `` | `CB` | P₃ + K₁ | `LieCohomology.Compute.AtlasCerts.bettiNumber_p3_k1` | 40 |
| `` | `CK` | 2P₂ | `LieCohomology.Compute.AtlasCerts.bettiNumber_2p2` | 36 |
| `` | `CF` | S₃ = K₁,₃ | `LieCohomology.Compute.AtlasCerts.bettiNumber_s3` | 70 |
| `` | `CJ` | K₃ + K₁ | `LieCohomology.Compute.AtlasCerts.bettiNumber_k3_k1` | 72 |
| `` | `CL` | P₄ | `LieCohomology.Compute.AtlasCerts.bettiNumber_p4` | 64 |
| `` | `CN` | Paw | `LieCohomology.Compute.AtlasCerts.bettiNumber_paw` | 120 |
| `` | `C]` | C₄ = K₂,₂ | `LieCohomology.Compute.AtlasCerts.bettiNumber_c4` | 116 |
| `` | `C^` | Diamond | `LieCohomology.Compute.AtlasCerts.bettiNumber_diamond` | 220 |
| `` | `C~` | K₄ | `LieCohomology.Compute.AtlasCerts.bettiNumber_k4` | 420 |
| `` | `D?{` | S₄ = K₁,₄ | `LieCohomology.Compute.AtlasCerts.bettiNumber_s4` | 252 |
| `` | `DBg` | P₅ | `LieCohomology.Compute.AtlasCerts.bettiNumber_p5` | 208 |
| `` | `DLo` | C₅ | `LieCohomology.Compute.AtlasCerts.bettiNumber_c5` | 364 |
| `` | `DLs` | House | `LieCohomology.Compute.AtlasCerts.bettiNumber_house` | 700 |
| `` | `E@U_` | P₆ | `LieCohomology.Compute.AtlasCerts.bettiNumber_p6` | 672 |
