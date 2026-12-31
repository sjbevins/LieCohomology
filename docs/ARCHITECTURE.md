# Architecture: Chevalley–Eilenberg Cohomology, Dixmier/Gysin Sequences, and Dani–Mainkar Lie Algebras

This document records the mathematical and Lean 4 design of `LieCohomology`. The project has two
coupled goals:

1. Build an upstream-quality, Mathlib-compatible formalization of general Chevalley–Eilenberg
   cohomology, the Dixmier and Gysin exact sequences, and the cup product.
2. Formalize Dani–Mainkar 2-step nilpotent Lie algebras and pair the abstract cohomology theory
   with a fast `#eval` computational engine and zero-extra-axiom kernel-verified rank certificates.

## 1. Dani–Mainkar Lie Algebras (`DaniMainkar R G`)

For a commutative ring `R`, a linearly ordered vertex type `V`, and a finite simple graph
`G : SimpleGraph V`, define the canonically oriented edge type:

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
- **Lie bracket:**
  `⁅x, y⁆ = ⟨0, fun e => x.vert e.1.1 * y.vert e.1.2 - x.vert e.1.2 * y.vert e.1.1⟩`.
  Because the `vert` component of every bracket is `0`, the Jacobi identity reduces to `0 = 0`,
  and 2-step nilpotency (`⁅x, ⁅y, z⁆⁆ = 0`, hence `lowerCentralSeries R L L 2 = ⊥`) is immediate.
- **$\mathbb{N}$-grading:** weight `1` on `vertSubmodule` (`edge = 0`) and weight `2` on
  `edgeSubmodule` (`vert = 0`). The bracket maps weight `1 × 1` into weight `2` and vanishes on
  all other pairs.
- **Basis:** for `[Fintype V] [DecidableRel G.Adj]`, `vertGen v` and `edgeGen e` form a canonical
  basis indexed by `V ⊕ OrderedEdge G`.
- **Graph isomorphism invariance:** a graph isomorphism `φ : G ≃g H` induces a Lie algebra
  equivalence `DaniMainkar R G ≃ₗ⁅R⁆ DaniMainkar R H` (introducing a sign `-1` on any edge whose
  orientation is reversed by `φ`).
- **Universal property:** a Lie algebra homomorphism `DaniMainkar R G →ₗ⁅R⁆ L` corresponds to a
  map on vertices whose non-adjacent pairs commute and whose adjacent pairs have central brackets.

## 2. Chevalley–Eilenberg Complex (`LieModule.Cohomology`)

Designed to extend `Mathlib.Algebra.Lie.Cochain` in place (same namespace
`LieModule.Cohomology`, same sign conventions):

- **Cochains:** `cochain R L M n := L [⋀^Fin n]→ₗ[R] M` (`AlternatingMap R L M (Fin n)`).
- **Interior product:** `interiorProduct x : cochain R L M (n + 1) →ₗ[R] cochain R L M n`,
  defined directly via `AlternatingMap.curryLeftLinearMap`.
- **Lie derivative:** for `x : L` and `α : cochain R L M n`,
  $$(L_x \alpha)(v_0, \dots, v_{n-1}) = [x, \alpha(v_0, \dots, v_{n-1})] - \sum_{i : \mathrm{Fin}\, n} \alpha(v_0, \dots, [x, v_i], \dots, v_{n-1}).$$
- **Differential:** pattern-matched on `n = 0` vs `n + 1` to avoid `Fin (n - 1)` casts.
  - For `n = 0`: `(d 0 α) v = ⁅v 0, α Fin.elim0⁆`.
  - For `n + 1`:
    $$(d_{n+1} \alpha)(v_0, \dots, v_{n+1}) = \sum_{i : \mathrm{Fin}\,(n+2)} (-1)^i [v_i, \alpha(\hat{v}_i)] + \sum_{i < j} (-1)^{i+j} \alpha([v_i, v_j], \hat{v}_{i,j}),$$
    where `removeTwo` forms $\hat{v}_{i,j}$ by removing index `j` first and then the preimage of `i`
    in `Fin (n + 1)` via `Fin.removeNth`.
- **Compatibility with Mathlib's `Cochain.lean`:**
  - `n = 0`: `cochain R L M 0 ≃ₗ[R] M`.
  - `n = 1`: `cochain R L M 1 ≃ₗ[R] oneCochain R L M`, intertwining `ceDifferential 1` with `d₁₂`:
    `(d 1 f)(x, y) = ⁅x, f y⁆ - ⁅y, f x⁆ - f ⁅x, y⁆`.
  - `n = 2`: `cochain R L M 2 ≃ₗ[R] twoCochain R L M`, intertwining `ceDifferential 2` with `d₂₃`:
    `(d 2 a)(x, y, z) = ⁅x, a y z⁆ - ⁅y, a x z⁆ + ⁅z, a x y⁆ - a ⁅x, y⁆ z + a ⁅x, z⁆ y - a ⁅y, z⁆ x`.
- **Cartan magic formula proof architecture:** instead of expanding quadruple sums to prove
  $d^2 = 0$, prove by simultaneous induction on degree `n`:
  1. **Cartan magic:** $\iota_x (d \alpha) + d (\iota_x \alpha) = L_x \alpha$ (in degree `0`:
     $\iota_x (d_0 \alpha) = L_x \alpha$).
  2. **Commutator with contraction:** $L_x (\iota_y \alpha) - \iota_y (L_x \alpha) = \iota_{[x,y]} \alpha$.
  3. **Lie module structure on cochains:** $L_{[x,y]} = L_x \circ L_y - L_y \circ L_x$.
  4. **Commutation with `d`:** $L_x \circ d = d \circ L_x$ (using $\iota_y (L_x d \alpha - d L_x \alpha)$).
  5. **Complex property:** $d_{n+1} \circ d_n = 0$ (using $\iota_x (d^2 \alpha) = (L_x d - d L_x) \alpha = 0$).
  A direct bonus is that the induced action of `L` on cohomology `H^n(L, M)` is trivial.
- **Homological packaging:** wrap `(cochain R L M, ceDifferential)` as a
  `CochainComplex (ModuleCat R) ℕ` and define `ceCohomology R L M n` via
  `HomologicalComplex.homology`, immediately unlocking Mathlib's long exact sequence machinery
  in `Mathlib.Algebra.Homology.HomologySequence`.

## 3. Dixmier and Gysin Exact Sequences

### 3.1 Dixmier Exact Sequence (Codimension-1 Ideal)

Let `I : LieIdeal R L` be a codimension-1 ideal with a splitting `CodimOneSplitting R L I`
consisting of `X : L` and `φ : L →ₗ[R] R` such that `φ X = 1` and `LinearMap.ker φ = I.toSubmodule`.
Then `L = I ⊕ R·X` as `R`-modules, yielding a short exact sequence of cochain complexes:

$$0 \longrightarrow C^{\bullet - 1}(I, M) \xrightarrow{\;\varphi \wedge -\;} C^\bullet(L, M) \xrightarrow{\;\mathrm{res}\;} C^\bullet(I, M) \longrightarrow 0.$$

(With `C^{-1}(I, M) = 0`.) The associated long exact sequence in cohomology (from
`HomologicalComplex.ShortExact`) has connecting homomorphism
$$\delta : H^p(I, M) \longrightarrow H^p(I, M), \qquad \delta([\alpha]) = [L_X \alpha].$$

**Dani–Mainkar specialization (vertex deletion):** for any vertex `v : V`, the ideal
`h_v = { x | x.vert v = 0 } = span(V \ {v}) ⊕ E` has codimension `1` with splitting `X = vertGen v`
and `φ x = x.vert v`. Moreover `h_v ≅ DaniMainkar R (G - v) ⊕ R^{deg(v)}` (where the abelian
summand is spanned by edges incident to `v`).

### 3.2 Gysin Exact Sequence (1-Dimensional Central Ideal)

Let `I : LieIdeal R L` be a 1-dimensional central ideal with `z ∈ LieAlgebra.center R L` generating
`I`, acting trivially on `M`, and a linear section `s : (L ⧸ I) →ₗ[R] L` of the quotient map
(with associated extension 2-cocycle `ω` from `LieAlgebra.Extension.twoCocycleOf`). Because `z` is
central and acts trivially on `M`, $L_z = 0$, so Cartan's magic formula gives
$$\iota_z \circ d = - d \circ \iota_z.$$
Thus contraction by `z` is a cochain map (up to sign), producing a short exact sequence of
cochain complexes:

$$0 \longrightarrow C^\bullet(L \mathbin{\!/\!} I, M) \xrightarrow{\;\pi^*\;} C^\bullet(L, M) \xrightarrow{\;\iota_z\;} C^{\bullet - 1}(L \mathbin{\!/\!} I, M) \longrightarrow 0.$$

The connecting homomorphism in the resulting long exact sequence is
$$\delta : H^{p-1}(L \mathbin{\!/\!} I, M) \longrightarrow H^{p+1}(L \mathbin{\!/\!} I, M), \qquad \delta([\beta]) = -[\beta \smile \omega].$$

**Dani–Mainkar specialization (edge deletion):** for any `e : OrderedEdge G`, the line
`R · edgeGen e` is a 1-dimensional central ideal with quotient `DaniMainkar R G ⧸ I ≅ DaniMainkar R (G \ e)`
and extension 2-cocycle `ω = e.1.1* ∧ e.1.2*`.

## 4. Cup Product and Weight Bigrading

- **Cup product:** for an `L`-equivariant bilinear pairing `μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃` (in particular,
  multiplication `R →ₗ[R] R →ₗ[R] R` for trivial coefficients), define
  `cupProduct μ : cochain R L M₁ p →ₗ[R] cochain R L M₂ q →ₗ[R] cochain R L M₃ (p + q)`
  using `AlternatingMap.domCoprod` composed with `AlternatingMap.domDomCongr finSumFinEquiv` and
  `μ`. Because `domCoprod` sums over `(p, q)`-shuffles without dividing by `p! q!`, it works over
  **any** commutative ring `R`.
- **Properties:**
  - Graded derivation for $\iota_x$: $\iota_x(\alpha \smile \beta) = (\iota_x \alpha) \smile \beta + (-1)^p \alpha \smile (\iota_x \beta)$.
  - Derivation for $L_x$: $L_x(\alpha \smile \beta) = (L_x \alpha) \smile \beta + \alpha \smile (L_x \beta)$.
  - Graded Leibniz rule for $d$: $d(\alpha \smile \beta) = (d\alpha) \smile \beta + (-1)^p \alpha \smile (d\beta)$ (proved by induction via $\iota_x$ and Cartan magic).
  - Graded-commutativity (when `μ` is symmetric): $\alpha \smile \beta = (-1)^{pq} (\beta \smile \alpha)$ (up to `Fin.cast`).
  - Associativity (when `μ` is associative): $(\alpha \smile \beta) \smile \gamma = \alpha \smile (\beta \smile \gamma)$ (up to `Fin.cast`).
  - Descent to an associative, graded-commutative product on `ceCohomology`.
- **Weight bigrading on `DaniMainkar R G`:** assign weight `1` to each vertex dual basis element
  and weight `2` to each edge dual basis element. A basis `p`-cochain indexed by a subset
  `S ⊆ V ⊕ OrderedEdge G` of size `p` has weight `w = |S ∩ V| + 2 |S ∩ E|`. The differential `d`
  preserves weight (it replaces one edge dual of weight `2` by a wedge of two vertex duals of
  weight `1 + 1 = 2`), so the complex splits as a direct sum of finite-dimensional weight
  subcomplexes `C^{•, w}(g_G, R)`.

## 5. Dual-Layer Computational Engine

Because `Matrix.rank`, `Module.finrank`, and `HomologicalComplex.homology` are `noncomputable` in
Mathlib, computations use two cleanly separated layers:

1. **Differential matrix layer:** given a finite basis of `L` (indexed by a linearly ordered type
   `I`, such as `V ⊕ OrderedEdge G`), the ordered basis of `cochain R L R p` is indexed by
   `Finset.powersetCard p univ` (subsets of size `p`). The differential `d_p` becomes an explicit
   matrix `D_p` over `R`. For `DaniMainkar R G`, `D_p` is block-diagonal by weight `w`, and every
   entry of each block `D_{p,w}` lies in `{-1, 0, 1}`!
2. **Dimension bridge:** over a field `k`,
   $$b_p = \dim_k H^p(L, k) = \binom{d}{p} - \operatorname{rank}(D_p) - \operatorname{rank}(D_{p-1}),$$
   and similarly for each bigraded Betti number $b_{p,w}$.
3. **Fast `#eval` exploration layer:** computable RREF over `ℚ` and `ZMod p` supporting Betti
   numbers, Poincaré polynomials, explicit cocycle/cohomology basis representatives, coboundary
   reduction, and explicit matrices of the Dixmier connecting map $\theta_X$ on concrete graphs.
4. **Zero-extra-axiom kernel verification:** instead of running Gaussian elimination inside the
   kernel or trusting `native_decide`, the `#eval` engine emits a **rank certificate**
   `(L, R, U, V)` satisfying
   $$D = L R \quad (L : m \times r,\; R : r \times n) \qquad \text{and} \qquad U D V = I_r \quad (U : r \times m,\; V : n \times r).$$
   The kernel checks those two matrix multiplications directly (or with sparse verification) and
   applies `Matrix.rank_eq_of_cert`:
   - `D = L * R` implies `D.rank ≤ r` via `Matrix.rank_mul_le`.
   - `U * D * V = 1` implies `r = (1 : Matrix (Fin r) (Fin r) k).rank ≤ D.rank` via
     `Matrix.rank_one` and `Matrix.rank_mul_le`.
   This yields kernel-checked Betti numbers using only Lean's standard axioms (`propext`,
   `Classical.choice`, `Quot.sound`).
