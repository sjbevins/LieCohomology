# Architecture

> Exported from [`monograph/guide/architecture.md`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/monograph/guide/architecture.md)  
> Online: [https://sjbevins.github.io/LieCohomology/guide/architecture/](https://sjbevins.github.io/LieCohomology/guide/architecture/)  
> Lean `v4.38.0-rc2` · Mathlib `7faef73f` · 109 modules · 2,908 declarations · 0 `sorry`

This document records the mathematical and Lean 4 design of `LieCohomology`. The project has two coupled goals:

1. Build an upstream-quality, Mathlib-compatible formalization of general Chevalley–Eilenberg cohomology, the Dixmier and Gysin exact sequences, and the cup product.
2. Formalize Dani–Mainkar 2-step nilpotent Lie algebras and pair the abstract cohomology theory with a fast `#eval` computational engine and zero-extra-axiom kernel-verified rank certificates.

## 1. Dani–Mainkar Lie Algebras (`DaniMainkar R G`)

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

## 2. Chevalley–Eilenberg Complex (`LieModule.Cohomology`)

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

## 3. Dixmier and Gysin Exact Sequences

### Dixmier Exact Sequence (Codimension-1 Ideal)

For a codimension-1 ideal `I : LieIdeal R L` with splitting `X : L`, `φ : L →ₗ[R] R` (`φ X = 1`, `ker φ = I`):

$$
0 \longrightarrow C^{\bullet - 1}(I, M) \xrightarrow{\;\varphi \wedge -\;} C^\bullet(L, M) \xrightarrow{\;\mathrm{res}\;} C^\bullet(I, M) \longrightarrow 0.
$$

The long exact sequence has connecting homomorphism $\delta([\alpha]) = [\mathcal{L}_X \alpha]$. For Dani–Mainkar vertex deletion, `h_v ≅ DaniMainkar R (G - v) ⊕ R^{deg(v)}`.

### Gysin Exact Sequence (1-Dimensional Central Ideal)

For a 1D central ideal `I = R·z` acting trivially on `M` with linear section `s : (L ⧸ I) →ₗ[R] L`, Cartan magic yields $\iota_z \circ d = -d \circ \iota_z$ and the short exact sequence:

$$
0 \longrightarrow C^\bullet(L / I, M) \xrightarrow{\;\pi^*\;} C^\bullet(L, M) \xrightarrow{\;\iota_z\;} C^{\bullet - 1}(L / I, M) \longrightarrow 0.
$$

For Dani–Mainkar edge deletion, `DaniMainkar R G ⧸ R·e ≅ DaniMainkar R (G \ e)` with extension 2-cocycle $\omega = x_u^* \wedge x_v^*$.

## 4. Cup Product & Weight Bigrading

- **Cup product:** defined via `AlternatingMap.domCoprod` composed with `finSumFinEquiv` and an $L$-equivariant bilinear pairing $\mu$. Because `domCoprod` sums over $(p, q)$-shuffles without dividing by $p!q!$, it works over **any** commutative ring `R`.
- **Weight bigrading:** vertices carry weight $1$, edges carry weight $2$, so basis $p$-cochains have weight $w = |S \cap V| + 2|S \cap E|$. The differential preserves weight, decomposing the complex into finite-dimensional blocks $C^{\bullet, w}(\mathcal{L}(G), R)$.

## 5. Dual-Layer Computational Engine

Because `Matrix.rank`, `Module.finrank`, and `HomologicalComplex.homology` are `noncomputable`:

1. **Differential matrix layer:** $d_p$ becomes a sparse matrix $D_p$ block-diagonal by weight $w$, with every entry in $\{-1, 0, 1\}$.
2. **Dimension bridge:** over a field $k$, $b_p = \binom{d}{p} - \operatorname{rank}(D_p) - \operatorname{rank}(D_{p-1})$.
3. **Fast `#eval` layer:** computable RREF over $\mathbb{Q}$ and `ZMod p` emitting explicit rank certificates `(r, L, R, U, V)`.
4. **Zero-extra-axiom kernel check:** `Matrix.rank_eq_of_cert` verifies $D = LR$ (`rank ≤ r`) and $UDV = I_r$ (`r ≤ rank`) directly in the kernel without `native_decide`.
