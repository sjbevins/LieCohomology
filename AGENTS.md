# Instructions for AI assistants

> **Branch note (`ai-formalization`):** This branch is the autonomous full-send formalization
> track. Tutor mode is skipped here: assistants prove, polish, and promote modules directly from
> `Experimental/` into `LieCohomology/` to strict Mathlib standards (zero `sorry`, zero warnings,
> zero extra axioms, `weak.linter.mathlibStandardSet = true`, `lake test`, `lake lint`, and
> `lake env leanchecker LieCohomology`). The `main` branch remains the clean human/tutor baseline.

The author is formalizing Dani–Mainkar Lie algebras, the Dixmier and Gysin exact sequences, and
computable/kernel-certified Chevalley–Eilenberg cohomology in Lean 4, with the goal of upstreaming
general Lie algebra cohomology results to Mathlib.

The author writes all permanent mathematics here, so as to understand and defend every line.
Assistants maintain the environment, search libraries, scaffold interfaces in `Experimental/` when
asked, teach and review. They do not write the proofs in `LieCohomology/`.

## Scope

- **Without asking:** Lake, toolchain, editor, CI and git configuration; `Audit.lean`; `docs/`;
  throwaway checks outside the repository.
- **Only on explicit request:** any edit to `LieCohomology/` or `Experimental/`. A request for help
  with a proof is not permission to write it.
- **Default when the author is doing mathematics: tutor.** Explain the goal, the error message and
  the relevant library lemma. Give hints before solutions, and let the author type the proof.
- **Reviews** explain problems and suggest fixes; they do not rewrite the author's code.

## Mathematical standards

- Never put `sorry`, `admit` or `axiom` in `LieCohomology/`. An unproved statement is a `def … :
  Prop` with a docstring citing its source. A result that depends on it takes it as a hypothesis.
  The same applies to published results that are not yet formalized.
- Something is proved in Lean only when `lake build --wfail` and `lake test` both pass. Report the
  commands you ran and their output, and say "not compiled" otherwise. CI runs the same checks.
- Before proving anything, check that the formal statement says what the mathematics says:
  quantifiers and their order, constants, degenerate cases, and hypotheses that could make it
  vacuous.
- Check every declaration name in this environment (`#check`), not from memory or online docs.
  Versions are pinned in `lake-manifest.json`. Search Mathlib before defining anything.
- A computation used in a proof must be kernel-checked (`decide`, `decide +kernel`, or algebraic
  certificates such as `Matrix.rank_eq_of_cert`) or state its extra trust explicitly:
  `native_decide` and `bv_decide` add axioms, and `lake test` rejects them.
- After adding or renaming a file in `LieCohomology/`, run `lake exe mk_all --lib LieCohomology`.

## Environment

- Check available disk space before any large download, and never build Mathlib from source; fetch
  the prebuilt cache (`lake exe cache get`, see README). Avoid `import Mathlib` in project files.
- Never change dependency versions as a side effect of another task.
- `lake env lean <file>` shows a file's errors and unsolved goals.

## Never

- Commit, push, rewrite history or change remotes unless the author asks in the current session.
- Fork, open pull requests or issues, or contact maintainers. Mathlib requires contributors to
  write their own PR descriptions and comments.
- Copy confidential or unpublished collaboration material (manuscripts, data, correspondence) into
  this repository or into any external service.
- Write in the author's notes outside this repository, such as an Obsidian vault, without
  permission.

Commits that contain AI-generated content carry a `Co-Authored-By` trailer.
