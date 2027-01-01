# Community Contributions

> Exported from [`monograph/contributions/README.md`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/monograph/contributions/README.md)  
> Online: [https://sjbevins.github.io/LieCohomology/contributions/](https://sjbevins.github.io/LieCohomology/contributions/)  
> Lean `v4.38.0-rc2` · Mathlib `7faef73f` · 109 modules · 2,908 declarations · 0 `sorry`

This directory holds **community-contributed monograph notes** written in pure, portable CommonMark (`*.md`). Anyone contributing a verified theorem to `LieCohomology` can drop a note right here without touching Astro, React, or existing chapters.

## How to Add a Note

1. Add your verified theorem metadata to [`theorems/contributions.yml`](https://github.com/sjbevins/LieCohomology/blob/ai-formalization/theorems/contributions.yml) (validated against `schema/theorem.schema.json`).
2. Create `monograph/contributions/<short-slug>.md` with YAML frontmatter:

   ```markdown
   ---
   title: Your Topic Title
   description: One-sentence summary of the formalized result.
   author: Your Name (@github-handle)
   ---

   Introduce the paper or theorem, cite its arXiv identifier, and embed your
   registered theorem box directly from YAML:

   :::theorem{id="your-theorem-id"}
   Mathematical statement in standard `$...$` / `$$...$$` LaTeX.
   :::
   ```

3. Keep prose free of JSX/MDX imports, and use Unicode subscripts/superscripts in headings (`## Bounds for Gₙ`) rather than raw `$...$` math.
4. Run `python scripts/audit_lean_pr.py --all`, `python scripts/compile_monograph.py`, and `python scripts/export_monograph.py` — your note is automatically included in the website, the standalone `.md` book, and the `.tex` book.

See [Contributing Lean Proofs & Notes](https://sjbevins.github.io/LieCohomology/guide/contributing-lean/) for the full Lean verification checklist and PR Audit Bot reference.
