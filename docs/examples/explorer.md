# Interactive Dani–Mainkar Cohomology Explorer

Explore the exact rational Chevalley–Eilenberg cohomology of any small Dani–Mainkar Lie algebra
directly in your browser! The engine uses **exact `BigInt` rational arithmetic** (zero
floating-point rounding) and exploits the direct-sum decomposition by `(vertex support, weight)`
so all 15 presets run instantaneously.

- **Click any dashed or solid edge** to add or remove an edge.
- **Click two vertices in sequence** to toggle the edge between them.
- Try comparing **\(P_4\) vs \(S_3\)**, **Paw vs \(C_4\)**, or clicking **\(P_5\)** to verify the
  exact Fibonacci total Betti number `208 = 2^4 * F_7`!
- Open the **Induced-subgraph decomposition** panel to inspect ABGGLP (2025) Theorem 20 term by
  term, or expand **Lean 4 snippet** to copy the graph definition straight into your Lean file.

<div id="dm-explorer-root">
  <p><em>Loading interactive Dani–Mainkar cohomology explorer…</em></p>
</div>

## What Is Checked Live?

1. **Symplectic criterion** (Pouseele–Tirao 2009; Aldi–Bevins 2024 Thm. 13): checks that
   \(\lvert V \rvert + \lvert E \rvert\) is even and every connected component satisfies
   \(\lvert E_C \rvert \le \lvert V_C \rvert\).
2. **Diameter Fibonacci bound** (`arXiv:2611.17014v2` Cor. 6.3):
   \(2^{\operatorname{diam}(G)} F_{\operatorname{diam}(G) + 3}\).
3. **Tirao refined TRC bound** (Tirao 2000):
   \(2^{\dim \mathfrak{z} + \lfloor (\operatorname{codim} \mathfrak{z} + 1)/2 \rfloor}\),
   accounting for isolated vertices in \(\mathfrak{z}\).
4. **Euler characteristics** (`arXiv:2611.17014v2` Rem. 2.4): verifies
   \(b(G, -1) = 0\) and \(\beta(G, -1) = (-1)^{\lvert V \rvert}\).
5. **Exact bigraded table** \(\dim H^{p, w}(\mathcal{L}(G), \mathbb{Q})\) (vertex duals weight 1,
   edge duals weight 2).
