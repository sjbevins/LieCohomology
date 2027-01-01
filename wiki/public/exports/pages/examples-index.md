# Examples & Computational Atlas

> Exported from [`monograph/examples/index.md`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/monograph/examples/index.md)  
> Online: [https://sjbevins.github.io/LieCohomology/examples/](https://sjbevins.github.io/LieCohomology/examples/)  
> Lean `v4.38.0-rc2` · Mathlib `7faef73f` · 109 modules · 2,908 declarations · 0 `sorry`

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
