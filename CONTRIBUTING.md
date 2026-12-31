# Contributing to LieCohomology

Thank you for contributing! This project aims to keep its general Lie algebra cohomology modules
directly compatible with [Mathlib](https://github.com/leanprover-community/mathlib4) so they can
be upstreamed cleanly.

## Setup

1. Install [elan](https://github.com/leanprover/elan).
2. Clone the repository and fetch prebuilt Mathlib artifacts (**never** build Mathlib from source):

   ```sh
   lake exe cache get
   ```

3. Confirm the baseline checks pass:

   ```sh
   lake build --wfail
   lake test
   lake lint
   lake build Experimental
   ```

## Repository Structure

* `LieCohomology/`: **Verified library** — zero `sorry`, zero extra axioms, Mathlib style linters
  enabled. General upstream-ready modules live under `LieCohomology/ForMathlib/` at the exact
  path they would occupy in Mathlib (without the extra `Mathlib/` prefix).
* `Experimental/`: **Active workbench** mirroring `LieCohomology/` 1-to-1. Incomplete proofs
  (`sorry`) and tutor scaffolds are allowed here. Nothing in `LieCohomology/` may import from
  `Experimental/`.

## Promoting a Module from `Experimental/` to `LieCohomology/`

When a module compiles with zero `sorry` and zero extra axioms:

1. Move it 1-to-1:

   ```sh
   git mv Experimental/<path>.lean LieCohomology/<path>.lean
   ```

2. Update imports from `Experimental.*` to `LieCohomology.*`.
3. Regenerate the root aggregator:

   ```sh
   lake exe mk_all --lib LieCohomology
   ```

4. Run the full verification suite:

   ```sh
   lake build --wfail
   lake test
   lake lint
   lake env leanchecker LieCohomology
   ```

## Mathematical & Style Standards

* Start every `.lean` file with the Apache-2.0 copyright header, `module`, precise `public import`
  lines (never `import Mathlib`), a `/-! ... -/` module docstring, and `@[expose] public section`.
* Keep lines at most **100 characters** and follow Mathlib naming and docstring conventions.
* Never place `sorry`, `admit`, `axiom`, `native_decide`, or `bv_decide` in `LieCohomology/`.
  State unproved conjectures or published results as `def Foo : Prop := ...` with citations.
* Kernel-check computations with `decide`, `decide +kernel`, or algebraic certificates such as
  `Matrix.rank_eq_of_cert`.

## Upstreaming to Mathlib

General results under `LieCohomology/ForMathlib/` are structured for small, self-contained PRs
(see [wiki/src/content/docs/guide/roadmap.mdx](wiki/src/content/docs/guide/roadmap.mdx)). Please check Mathlib `master` and open PRs first, write
your own PR description, and follow Mathlib's AI-disclosure policy.
