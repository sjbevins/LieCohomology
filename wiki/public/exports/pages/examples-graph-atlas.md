# Graph Cohomology Atlas

> Exported from [`monograph/examples/graph-atlas.md`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/monograph/examples/graph-atlas.md)  
> Online: [https://sjbevins.github.io/LieCohomology/examples/graph-atlas/](https://sjbevins.github.io/LieCohomology/examples/graph-atlas/)  
> Lean `v4.38.0-rc2` · Mathlib `7faef73f` · 109 modules · 2,908 declarations · 0 `sorry`

Complete exact cohomology invariants over $\mathbb{Q}$ for **all 18 non-isomorphic simple graphs on $\le 4$ vertices**, plus notable 5- and 6-vertex examples ($P_5, S_4, C_5$, House, $P_6$). Every entry is backed by kernel-checked `Matrix.rank_eq_of_cert` Lean 4 theorems and cross-verified by our browser `BigInt` engine.

> *Interactive component `GraphAtlas` — explore live at [https://sjbevins.github.io/LieCohomology/examples/graph-atlas/](https://sjbevins.github.io/LieCohomology/examples/graph-atlas/).*

## Spot-Checking Literature Formulas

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
