# Hypergraphs & L∞-Algebras (Aldi–Bevins 2024)

> Exported from [`monograph/literature/hypergraphs-aldi-bevins.md`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/monograph/literature/hypergraphs-aldi-bevins.md)  
> Online: [https://sjbevins.github.io/LieCohomology/literature/hypergraphs-aldi-bevins/](https://sjbevins.github.io/LieCohomology/literature/hypergraphs-aldi-bevins/)  
> Lean `v4.38.0-rc2` · Mathlib `7faef73f` · 109 modules · 2,908 declarations · 0 `sorry`

This page is the companion guide to **M. Aldi and S. Bevins**, *2-step nilpotent $L_\infty$-algebras and Hypergraphs*, *J. Pure Appl. Algebra* **228**(6) (2024), 107593 ([`arXiv:2212.13608`](https://arxiv.org/abs/2212.13608)), and its verified Lean 4 formalization under [`LieCohomology/Hypergraph/`](https://github.com/sjbevins/LieCohomology/tree/ai-formalization/LieCohomology/Hypergraph) (**17 submodules** re-exported by [`Hypergraph.lean`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/LieCohomology/Hypergraph.lean), **10,345 LOC**, zero `sorry`, standard axioms only).

Whereas a finite simple graph $G$ defines a 2-step nilpotent **Lie algebra** $\mathcal{L}(G)$ (Dani–Mainkar 2005), a finite simple **hypergraph** $G = (V, E)$ with nonempty hyperedges $e \subseteq V$ defines a 2-step nilpotent **$L_\infty$-algebra** $L(G) = V \oplus \mathbb{k}E$ whose multilinear alternating brackets $\ell_m : \Lambda^m V \to \mathbb{k}E$ encode all hyperedges of cardinality $m$.

Try presets (`K₃`, `P₃`, Example 9, `K₄⁽³⁾`, `e₄`, `e₃`, `{{1},{1,2}}`) interactively in the [Hypergraph $L_\infty$ Explorer](https://sjbevins.github.io/LieCohomology/examples/explorer/).

---

## 1. Hypergraphs, L∞-Rigidity & the Graph Bridge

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

## 2. Symplectic L∞-Algebras & SDR Characterization (§3)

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

### Example 9 — Parity Alone Is Not Sufficient

The connected hypergraph `example9Hypergraph` on $V = \{0,1,2,3,4,5\}$ has the $6$ hyperedges

$$
E = \bigl\{\{0,1\},\; \{0,2\},\; \{1,2\},\; \{2,3\},\; \{1,3\},\; \{3,4,5\}\bigr\}.
$$

Here $\lvert V \rvert + \lvert E \rvert = 6 + 6 = 12$ is even, yet $L(G)$ admits **no** symplectic form over any field (`example9_not_hasHyperSymplecticForm`): the $5$-edge subset $F = \{\{0,1\},\{0,2\},\{1,2\},\{2,3\},\{1,3\}\}$ has neighborhood $N(F) = \{0,1,2,3\}$ of size $4 < 5$, violating Hall's condition (`example9_not_hasHyperSDR`).

---

## 3. Deleted-Vertex Exact Sequence & Finite-Dimensionality (§4)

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

## 4. Low-Degree Betti Numbers & Classical Families (§4)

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

### Erratum #3 — Proposition 28, Equation (38)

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

### Worked Examples (Examples 21, 22, 29)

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

## 5. Module Map (`LieCohomology/Hypergraph/`)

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
