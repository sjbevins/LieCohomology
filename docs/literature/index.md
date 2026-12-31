# Literature Overview & Timeline

This section indexes the foundational and modern research literature formalized in
`LieCohomology`, from Nomizu's 1954 theorem through the 2026 path-graph Poincaré polynomial paper
([`arXiv:2611.17014v2`](https://arxiv.org/abs/2611.17014)).

## Historical Timeline (1954–2026)

```mermaid
flowchart LR
  N54["1954 Nomizu<br/>Nilmanifold de Rham ≅ CE"]
  D55["1955 Dixmier<br/>Codim-1 exact sequence"]
  K61["1961 Kostant<br/>Free/parabolic cohomology"]
  S96["1996 Sigg<br/>Free 2-step nilpotent"]
  A97["1997 Armstrong / ACJ<br/>Unimodality &amp; stars S_n"]
  T00["2000 Tirao<br/>Refined TRC bound"]
  DM05["2005 Dani–Mainkar<br/>Graph Lie algebras L(G)"]
  PT09["2009 Pouseele–Tirao<br/>Symplectic criterion &amp; b₂"]
  M15["2015 Mainkar<br/>Isomorphism rigidity"]
  AB24["2024 Aldi–Bevins<br/>Hypergraphs &amp; L∞ SDR"]
  ABG25["2025 ABGGLP<br/>Essential H•(G), b₃, S_n"]
  P26["2026 Aldi–Bevins et al.<br/>Path graphs 2611.17014"]

  N54 --> D55 --> S96 --> A97 --> T00 --> DM05 --> PT09 --> M15 --> AB24 --> ABG25 --> P26
  K61 --> S96
```

## Reading Guide

- **[Theorem-to-Lean Index](theorem-index.md)** — single table mapping every major paper theorem to
  its exact Lean declaration and status.
- **[Foundational Papers (1954–2000)](foundational.md)** — Nomizu, Dixmier, Kostant, Sigg,
  Armstrong, Armstrong–Cairns–Jessup, Arocha, and Tirao.
- **[Dani–Mainkar & Essential Cohomology](dani-mainkar-and-essential.md)** — Dani–Mainkar (2005),
  Pouseele–Tirao (2009), Mainkar (2015), Aldi–Bevins (2024), ABGGLP (2025), and AGGHK (2026a/b).
- **[Path Graphs Companion (`arXiv:2611.17014v2`)](path-graphs-2611-17014.md)** — full guide to the
  operators, Dixmier decompositions, coupled recursion, explicit formulas, unimodality, Fibonacci
  total Betti numbers, diameter bound, and saddle-point asymptotics.

## Full Annotated Bibliography

1. **K. Nomizu (1954).** *On the cohomology of compact homogeneous spaces of nilpotent Lie groups.*
   Ann. of Math. (2) 59, 531–538. Proves \(H^\bullet_{\mathrm{dR}}(\mathcal{N}) \cong
   H^\bullet_{\mathrm{CE}}(\mathfrak{g})\).
2. **J. Dixmier (1955).** *Cohomologie des algèbres de Lie nilpotentes.* Acta Sci. Math. (Szeged)
   16, 246–250. Introduces the codimension-1 ideal long exact sequence used recursively throughout
   nilpotent Lie cohomology.
3. **B. Kostant (1961).** *Lie algebra cohomology and the generalized Borel–Weil theorem.* Ann. of
   Math. (2) 74, 329–387. Representation-theoretic computation of Lie algebra cohomology (basis for
   free 2-step nilpotent algebras / complete graphs \(K_n\)).
4. **J. L. Arocha (1984).** *Properties of the independence polynomial of a graph.* Cienc. Mat.
   (Havana) 5(3), 103–110. Gives \(s_k(P_n) = \binom{n - k + 1}{k}\), used in
   `2611.17014v2` Prop. 5.1.
5. **S. Sigg (1996).** *Laplacian and homology of free two-step nilpotent Lie algebras.* J. Algebra
   185(1), 144–161. Computes the complete homology of \(\mathcal{L}(K_n)\) via the Lie algebra
   Laplacian and Schur functors.
6. **G. F. Armstrong (1997).** *Unimodal Betti numbers for a class of nilpotent Lie algebras.*
   Comm. Algebra 25(6), 1893–1915.
7. **G. F. Armstrong, G. Cairns, B. Jessup (1997).** *Explicit Betti numbers for a family of
   nilpotent Lie algebras.* Proc. Amer. Math. Soc. 125(2), 381–385. Gives \(b_k(S_n) =
   \binom{n+1}{\lceil k/2 \rceil} \binom{n}{\lfloor k/2 \rfloor}\).
8. **P. Tirao (2000).** *A refinement of the toral rank conjecture for 2-step nilpotent Lie
   algebras.* Proc. Amer. Math. Soc. 128(10), 2875–2878. Proves the lower bound
   \(b(\mathfrak{g}, 1) \ge 2^{\dim \mathfrak{z} + \lfloor (\operatorname{codim} \mathfrak{z} + 1)/2 \rfloor}\).
9. **S. G. Dani, M. G. Mainkar (2005).** *Anosov automorphisms on compact nilmanifolds associated
   with graphs.* Trans. Amer. Math. Soc. 357(6), 2235–2251. Introduces \(\mathcal{L}(G)\).
10. **H. Pouseele, P. Tirao (2009).** *Compact symplectic nilmanifolds associated with graphs.*
    J. Pure Appl. Algebra 213(9), 1788–1794. Characterizes symplectic graph Lie algebras and gives
    explicit \(b_1(G), b_2(G)\).
11. **P. Flajolet, R. Sedgewick (2009).** *Analytic Combinatorics.* Cambridge University Press.
    Theorem VIII.3 supplies the saddle-point method used in `2611.17014v2` Thm. 6.4.
12. **M. Mainkar (2015).** *Graphs and two-step nilpotent Lie algebras.* Groups Geom. Dyn. 9,
    55–65. Proves \(G \cong H \iff \mathcal{L}(G) \cong \mathcal{L}(H)\).
13. **M. Aldi, S. Bevins (2024).** *2-step nilpotent \(L_\infty\)-algebras and hypergraphs.*
    J. Pure Appl. Algebra 228(6), 107593 ([`arXiv:2212.13608`](https://arxiv.org/abs/2212.13608)).
    Generalizes \(\mathcal{L}(G)\) to hypergraphs, proves rigidity and the SDR symplectic theorem.
14. **M. Aldi, A. Butler, J. Gardiner, D. Grandini, M. Lichtenwalner, K. Pan (2025).** *On the
    cohomology of Lie algebras associated with graphs.* J. Pure Appl. Algebra 229(1), 107838
    ([`arXiv:2402.14188`](https://arxiv.org/abs/2402.14188)). Introduces essential cohomology
    \(\mathcal{H}^\bullet(G)\), proves the induced-subgraph decomposition, computes \(b_3(G)\) and
    full star-graph cohomology.
15. **M. Aldi, T. Gabrielsen, D. Grandini, J. Harris, K. Kelley (2026a, 2026b).**
    *An efficiently computable lower bound for the independence number of hypergraphs*, Ars Combin.
    169, 3–18; *Independence polynomials of 2-step nilpotent Lie algebras*, J. Pure Appl. Algebra
    230(7), 108169.
16. **M. Aldi, S. Bevins, E. Chatzitheodoridis, S. Da Silva, Q. Frias, T. Mejía Gómez (2026).**
    *Poincaré polynomials of nilmanifolds associated with path graphs.*
    [`arXiv:2611.17014v2`](https://arxiv.org/abs/2611.17014).
