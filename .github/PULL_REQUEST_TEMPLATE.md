## Summary

Describe the mathematical or engineering changes in this PR.

## Checklist

- [ ] No `sorry`, `admit`, `axiom`, `native_decide`, or `bv_decide` added to `LieCohomology/`.
- [ ] Every modified `.lean` file has the Apache-2.0 header, `module`, precise `public import`s,
      docstrings, and lines `≤ 100` characters.
- [ ] If files were added/renamed under `LieCohomology/`, ran `lake exe mk_all --lib LieCohomology`.
- [ ] `lake build --wfail` passed.
- [ ] `lake test` passed.
- [ ] `lake lint` passed.
- [ ] `lake build Experimental` passed (if `Experimental/` was touched).

## AI Disclosure

Briefly note any AI assistance used, following Mathlib's policy if this change targets `ForMathlib/`.
