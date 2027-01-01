# Literature Overview & Timeline

> Exported from [`monograph/literature/index.md`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/monograph/literature/index.md)  
> Online: [https://sjbevins.github.io/LieCohomology/literature/](https://sjbevins.github.io/LieCohomology/literature/)  
> Lean `v4.38.0-rc2` · Mathlib `7faef73f` · 109 modules · 2,908 declarations · 0 `sorry`

This section indexes the foundational and modern research literature formalized in `LieCohomology`, from Chevalley–Eilenberg (1948) and Nomizu's 1954 theorem through the 2026 path-graph Poincaré polynomial paper ([`arXiv:2611.17014v2`](https://arxiv.org/abs/2611.17014)).

## Historical Timeline (1948–2026)

> *Interactive component `LiteratureTimeline` — explore live at [https://sjbevins.github.io/LieCohomology/literature/](https://sjbevins.github.io/LieCohomology/literature/).*

## Reading Guide

- **[Theorem-to-Lean Index](https://sjbevins.github.io/LieCohomology/literature/theorem-index/)** — searchable cross-reference mapping every verified and planned theorem to its Lean declaration and hypothesis.
- **[Foundational Papers (1954–2000)](https://sjbevins.github.io/LieCohomology/literature/foundational/)** — Nomizu, Dixmier, Kostant, Sigg, Arocha, Armstrong–Cairns–Jessup, and Tirao.
- **[Dani–Mainkar & Essential Cohomology](https://sjbevins.github.io/LieCohomology/literature/dani-mainkar-and-essential/)** — Dani–Mainkar (2005), Pouseele–Tirao (2009), Mainkar (2015), Aldi–Bevins (2024), ABGGLP (2025), and AGGHK (2026a/b).
- **[Hypergraphs & $L_\infty$-Algebras (Aldi–Bevins 2024)](https://sjbevins.github.io/LieCohomology/literature/hypergraphs-aldi-bevins/)** — 2-step nilpotent $L_\infty$-algebras, rigidity, SDR symplectic theorem & Example 9, deleted-vertex exact sequence, finite-dimensionality, corrected Prop. 28 (**Erratum #3**), and classical families.
- **[Path Graphs Companion (`arXiv:2611.17014v2`)](https://sjbevins.github.io/LieCohomology/literature/path-graphs-2611-17014/)** — operators, Dixmier decompositions, coupled recursion, explicit formulas, unimodality, Fibonacci total Betti numbers, diameter bound, and interactive saddle-point asymptotics.
- **[1954–2026 Literature Audit & Recent Preprints](https://sjbevins.github.io/LieCohomology/literature/recent-2026/)** — complete searchable coverage matrix through December 31, 2026, including Hanlon–Moon–Park, Menet, Aldi–Gharibian–Rudolph, Mizoguchi, and Barrionuevo–Tirao–Vera.

## Full Annotated Bibliography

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
