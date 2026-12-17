# Grothendieck–Katz Conjecture Proved in Every Rank for Generic Curves of Large Genus

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)  
**Zenodo Concept DOI:** [10.5281/zenodo.25320581](https://doi.org/10.5281/zenodo.25320581)

This repository contains the frozen manuscript (`v1`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Grothendieck–Katz Conjecture Proved in Every Rank for Generic Curves of Large Genus*.

## Summary

We prove the Grothendieck–Katz `p`-curvature conjecture in every rank `r` on the generic curve of genus `g >= 8r²`, with arbitrarily many generic punctures: every algebraic connection of rank `r` with vanishing `p`-curvature at almost all primes becomes trivial on a finite étale cover, with no semisimplicity, rigidity, or geometric-origin hypothesis. The same conclusion holds in this range for generic smooth complete intersection curves of every multidegree and generic members of nonhyperelliptic ample linear systems on smooth projective toric surfaces, via a surface-group trace-finiteness criterion on nonseparating simple loops (and winding-number-zero loops for any fixed finite spin structure).

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/grothendieck_katz_p_curvature_generic_curves_v1.pdf` | Frozen `v1` manuscript PDF (16 pages) |
| `paper/grothendieck_katz_p_curvature_generic_curves.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`GrothendieckKatz`, `17` unconditional `PROVED` + `5` conditional `PROVED GIVEN` = `22` mapped declarations across `18` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`17` unconditional `PROVED` + `5` conditional `PROVED GIVEN` = `22` mapped declarations, `0` custom axioms; Theorems A and B kept in paper):** Key algebraic and analytic steps of the proofs in Sections 1–7 and 9 are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) and checked with `lake comparator` using `nanoda 0.4.32`, including Lemma 2.1 short-word bound, Lemmas 2.2 and 3.1 linear identities, Sections 4–5 genus counts and winding identities (assuming `[Sa]` boundary formula and reversal), Section 6 finite trace test list, conjugacy of semisimple representations, finite orbit and torsion-trace finiteness, Proposition 7.1 constant traces, solvable image, and passage to finite image (assuming dense-parameter finiteness from `[Bo]`/`[K]`), and the numerical conditions of Sections 1 and 9 (assuming genus formula / `[BS]` adjunction). See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
