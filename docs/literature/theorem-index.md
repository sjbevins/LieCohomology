# Theorem-to-Lean Cross-Reference Index

This master index maps every literature theorem formalized in `LieCohomology` to its exact Lean
module and declaration name. On branch `ai-formalization`, all **16/16 top-level modules** (**40
modules**, **1,187 declarations**, standard axioms only) are verified with zero `sorry`
under `LieCohomology/` (`main` preserves the original tutor-mode scaffolds).

## General Lie Algebra Cohomology (`ForMathlib/`)

| Paper / Source | Statement | Module (`LieCohomology/...`) | Declaration | Status |
|---|---|---|---|---|
| Cartan–Eilenberg (1956) | General cochains \(C^n(L, M)\) & \(d_n\) | `ForMathlib/Algebra/Lie/Cohomology/Basic.lean` | `cochain`, `ceDifferential` | Verified |
| Mathlib `Algebra.Lie.Cochain` | Compatibility with `d₁₂`, `d₂₃` | `ForMathlib/Algebra/Lie/Cohomology/LowDegree.lean` | `cochainTwoEquiv_ceDifferential_one`, `ceDifferential_two_eq_d₂₃` | Verified |
| Cartan (1950) | \(\iota_x d + d \iota_x = \mathcal{L}_x\) | `ForMathlib/Algebra/Lie/Cohomology/CartanMagic.lean` | `interiorProduct_ceDifferential_zero`, `interiorProduct_ceDifferential_succ` | Verified |
| Cartan–Eilenberg (1956) | \(d_{n+1} \circ d_n = 0\) & \(H^n(L, M)\) | `ForMathlib/Algebra/Lie/Cohomology/CartanMagic.lean` | `ceDifferential_comp_ceDifferential`, `ceCohomology` | Verified |
| Dixmier (1955) | Codim-1 ideal LES, \(\delta = \mathcal{L}_X\) | `ForMathlib/Algebra/Lie/Cohomology/Dixmier.lean` | `dixmierShortExact`, `dixmier_connecting_eq_lieDeriv` | Verified |
| Gysin / Hochschild–Serre | 1D central ideal LES | `ForMathlib/Algebra/Lie/Cohomology/Gysin.lean` | `gysinShortExact`, `interiorProduct_ceDifferential_of_central` | Verified |
| Chevalley–Eilenberg (1948) | Cup product, graded Leibniz, comm, assoc | `ForMathlib/Algebra/Lie/Cohomology/CupProduct.lean` | `cupProduct`, `ceDifferential_cupProduct`, `scalarCup_comm`, `scalarCup_assoc` | Verified |

## Dani–Mainkar Foundation & Classical Literature

| Paper / Source | Theorem # | Statement | Module | Declaration | Status |
|---|---|---|---|---|---|
| Dani–Mainkar (2005) | §1 | \(\mathcal{L}(G)\), 2-step nilpotency | `LieCohomology/DaniMainkar/Basic.lean` | `DaniMainkar`, `lowerCentralSeries_two_eq_bot`, `isNilpotent` | Verified |
| Mainkar (2015); Aldi–Bevins (2024) | Thm. | \(G \cong H \iff \mathcal{L}(G) \cong \mathcal{L}(H)\) (any field `k`) | `LieCohomology/DaniMainkar/Literature/Rigidity.lean` | `iso_iff_lieEquiv` | Verified |
| Nomizu (1954); Aldi–Bevins (2024) | Prop. 20 | \(b_0(G) = 1\) | `LieCohomology/DaniMainkar/Literature/LowDegree.lean` | `bettiNumber_zero` | Verified |
| Pouseele–Tirao (2009); ABGGLP (2025) | Thm. 26 | \(b_1(G) = \lvert V \rvert\) | `LieCohomology/DaniMainkar/Literature/LowDegree.lean` | `bettiNumber_one` | Verified |
| Pouseele–Tirao (2009); ABGGLP (2025) | Thm. 26 | \(2 b_2 + 2 t_3 = \lvert V \rvert(\lvert V \rvert - 1) + \sum \deg^2\) | `LieCohomology/DaniMainkar/Literature/LowDegree.lean` | `bettiNumber_two` | Verified |
| Pouseele–Tirao (2009); Aldi–Bevins (2024) | Thm. 13 | Symplectic \(\iff\) even dim & SDR | `LieCohomology/DaniMainkar/Literature/Symplectic.lean` | `hasSymplecticForm_iff` | Verified |
| Classical (unimodular) | — | \(b_p(G) = b_{d-p}(G)\) | `LieCohomology/DaniMainkar/Literature/PoincareDuality.lean` | `bettiNumber_poincare_duality` | Verified |
| Classical (abelian) | — | \(b_p(n K_1) = \binom{n}{p}\) | `LieCohomology/DaniMainkar/Literature/LowDegree.lean` | `bettiNumber_bot` | Verified |
| ACJ (1997); ABGGLP (2025) | §4 | \(b_p(S_n) = \binom{n+1}{\lceil p/2 \rceil}\binom{n}{\lfloor p/2 \rfloor}\) (`[CharZero k₀]`) | `LieCohomology/DaniMainkar/Literature/StarGraphs.lean` | `bettiNumber_starGraph` | Verified |
| ABGGLP (2025) | Cor. | \(b(S_n, 1) = 2 \binom{2n+1}{n}\) (`[CharZero k₀]`) | `LieCohomology/DaniMainkar/Literature/StarGraphs.lean` | `totalBetti_starGraph` | Verified |
| ABGGLP (2025) | Lem. | \(\beta_n(S_n) = \binom{n}{\lfloor n/2 \rfloor} - 1\) (`[CharZero k₀]`) | `LieCohomology/DaniMainkar/Literature/StarGraphs.lean` | `essentialBetti_starGraph_diag` | Verified |
| Tirao (2000) | Thm. | \(b(G, 1) \ge 2^{\lvert E \rvert + \lfloor (\lvert V \rvert + 1)/2 \rfloor}\) (any field `k`) | `LieCohomology/DaniMainkar/Literature/TiraoBound.lean` | `totalBetti_ge_tirao` | Verified |

All 11 classical theorems are re-exported from the hub module `LieCohomology/DaniMainkar/Literature.lean`
(backed by 11 modular submodules under `LieCohomology/DaniMainkar/Literature/`: `Common`,
`LowDegreeWt`, `LowDegree`, `PoincareDuality`, `Symplectic`, `RigidityDeriv`, `Rigidity`,
`BooleanLattice`, `StarBool`, `StarGraphs`, and `TiraoBound`). The three star-graph theorems
require `[CharZero k₀]` (via the Boolean-lattice `sl₂` rank proof), whereas `iso_iff_lieEquiv`
and `totalBetti_ge_tirao` are strengthened to hold over every field `k` with no characteristic-zero
assumption.

## Essential Cohomology (ABGGLP 2025, `arXiv:2402.14188`)

| Theorem # | Statement | Module (`LieCohomology/...`) | Declaration | Status |
|---|---|---|---|---|
| Def. 15 | \(\mathcal{C}^\bullet(G, S)\), \(\mathcal{H}^p(G)\), \(\beta_p(G)\) | `DaniMainkar/Essential.lean` | `supportCochain`, `essentialCohomology`, `essentialBetti` | Verified |
| Thm. 20 | \(b_p(G) = \sum_S \beta_p(G[S])\) | `DaniMainkar/Essential.lean` | `bettiNumber_eq_sum_essential` | Verified |
| `2611.17014` Eq. (3) | \(b(G, x) = \sum_S \beta(G[S], x)\) | `DaniMainkar/Essential.lean` | `poincarePoly_eq_sum_essential` | Verified |
| `2611.17014` Eq. (2) | \(\beta(G_1 + G_2, x) = \beta(G_1, x)\beta(G_2, x)\) | `DaniMainkar/Essential.lean` | `essentialPoincarePoly_sum` | Verified |
| `2611.17014` Rem. 2.4 | \(b(G, -1) = 0\), \(\beta(G, -1) = (-1)^{\lvert V \rvert}\) | `DaniMainkar/Essential.lean` | `poincarePoly_eval_neg_one`, `essentialPoincarePoly_eval_neg_one` | Verified |
| `2611.17014` Rem. 2.7 | \(b_p(G[S]) \le b_p(G)\) | `DaniMainkar/Essential.lean` | `bettiNumber_mono_of_induce` | Verified |

## Path Graphs (`arXiv:2611.17014v2`, 2026)

All 10 formalized theorems below hold over an arbitrary field `k` (no `[CharZero k]` needed) and
are re-exported from the hub module `LieCohomology/DaniMainkar/PathGraphs.lean` (backed by 12
submodules under `LieCohomology/DaniMainkar/PathGraphs/`: `Defs`, `Exterior`, `Diff`, `TopSplit`,
`Bridge`, `Operators`, `EssDixmier`, `OperatorRelations`, `OpDInjective`, `EssRecursion`,
`EssPoly`, and `TotalPoly`).

| Theorem # | Statement | Submodule (`PathGraphs/...`) | Declaration | Status |
|---|---|---|---|---|
| Thm. 3.10 | Coupled \((p, q, r, t)\) recursion for \(\beta_k(P_n)\) | `Defs.lean`, `EssRecursion.lean` | `pathPQRT`, `pathEssBettiRec`, `pathEssBetti_eq_rec` | Verified |
| Lem. 4.1 | Scalar recursion for \(\beta_{n, k}\) (\(n, k \ge 4\)) | `EssPoly.lean` | `pathEssBetti_rec_scalar` | Verified |
| Lem. 4.2 | Recursion for \(\beta(P_n, x)\) | `Defs.lean`, `EssPoly.lean` | `pathEssPolyRec`, `pathEssPoincarePoly_rec` | Verified |
| Thm. 4.3 | Explicit \(\beta_{n+1}(x)\) via \(\Theta_\ell(x)\) | `Defs.lean`, `EssPoly.lean` | `thetaPoly`, `pathEssPoincarePoly_explicit` | Verified |
| Lem. 5.2 | Convolution \(b_n = \beta_n + \sum \beta_{n-j} b_{j-1}\) | `TotalPoly.lean` | `pathPoincarePoly_convolution` | Verified |
| Lem. 5.3 | \(b_{n+2} = (1+x^2)b_{n+1} + x(1+x)^2 b_n\) | `Defs.lean`, `TotalPoly.lean` | `pathPolyRec`, `pathPoincarePoly_rec` | Verified |
| Thm. 5.4 | Explicit \(b_{n+1}(x)\) via \(\Psi_\ell(x)\) | `Defs.lean`, `TotalPoly.lean` | `psiPoly`, `pathPoincarePoly_explicit` | Verified |
| Prop. 5.6 | Unimodality: \(b_{n, p-1} < b_{n, p}\) for \(1 \le p \le n-1\) | `TotalPoly.lean` | `pathBetti_unimodal` | Verified |
| Thm. 6.1 | \(b(P_n, 1) = 2^{n-1} F_{n+2}\) | `TotalPoly.lean` | `pathTotalBetti_eq_fib` | Verified |
| Cor. 6.3 | \(b(G, 1) \ge 2^{\operatorname{diam} G} F_{\operatorname{diam} G + 3}\) | `TotalPoly.lean` | `totalBetti_ge_diam_fib` | Verified |
| Thm. 6.4 | Saddle-point asymptotics for \(b_{n+k}(P_n)\) | *Future module (needs complex analysis)* | — | Future |
