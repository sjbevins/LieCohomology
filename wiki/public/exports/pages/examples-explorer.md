# Interactive Explorer

> Exported from [`monograph/examples/explorer.md`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/monograph/examples/explorer.md)  
> Online: [https://sjbevins.github.io/LieCohomology/examples/explorer/](https://sjbevins.github.io/LieCohomology/examples/explorer/)  
> Lean `v4.38.0-rc2` · Mathlib `7faef73f` · 109 modules · 2,908 declarations · 0 `sorry`

Explore both **Dani–Mainkar graph Lie algebras** $\mathcal{L}(G)$ (using exact `BigInt` rational arithmetic and the `(vertex support, weight)` direct-sum decomposition) and **Aldi–Bevins hypergraph $L_\infty$-algebras** (with smooth convex-hull hyperedge drawing, exact bipartite-matching SDR certificates, Hall witnesses, Hilbert series, and Erratum #3 verification).

On **iPhone**, the editor stacks cleanly for one-handed use with 44px touch targets. On **iPhone Duo / foldables** and desktop, the canvas stays anchored on the left while live cohomology tables update on the right — hinge-aware so nothing crosses the fold.

> *Interactive component `DaniMainkarExplorer` — explore live at [https://sjbevins.github.io/LieCohomology/examples/explorer/](https://sjbevins.github.io/LieCohomology/examples/explorer/).*

## What Is Checked Live?

### Graph Mode (L(G))

1. **Symplectic criterion** (Pouseele–Tirao 2009; Aldi–Bevins 2024 Thm. 13): checks that $|V| + |E|$ is even and every connected component satisfies $|E_C| \le |V_C|$.
2. **Diameter Fibonacci bound** (`arXiv:2611.17014v2` Cor. 6.3): $2^{\operatorname{diam}(G)} F_{\operatorname{diam}(G) + 3}$.
3. **Tirao refined TRC bound** (Tirao 2000): $2^{\dim \mathfrak{z} + \lfloor (\operatorname{codim} \mathfrak{z} + 1)/2 \rfloor}$, accounting for isolated vertices in $\mathfrak{z}$.
4. **Euler characteristics** (`arXiv:2611.17014v2` Rem. 2.4): verifies $b(G, -1) = 0$ and $\beta(G, -1) = (-1)^{|V|}$.
5. **Exact bigraded table** $\dim H^{p,w}(\mathcal{L}(G), \mathbb{Q})$ (vertex duals weight 1, edge duals weight 2).

### Hypergraph L∞ Mode

1. **SDR & Hall witness** (Aldi–Bevins 2024 Thm. 13): exact bipartite matching assigning each hyperedge a distinct incident vertex, or an explicit Hall obstruction $|F| > |N(F)|$.
2. **Hilbert series & graded dimensions**: handles both finite-dimensional cochain spaces and infinite-dimensional singleton-edge polynomial factors $k[x_e^*]$.
3. **Erratum #3 / Corrected Prop. 28**: computes $b_N(G) = \binom{|V|}{N} + (|V|-1)|E_N| + |E_{N+1}| - \sum_{|S|=N+1} \min(\nu_N(S) + \mathbf{1}_{S \in E_{N+1}}, 1)$ and compares directly against the printed equation (38).
