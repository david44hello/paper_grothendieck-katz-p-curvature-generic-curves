# Grothendieck–Katz Conjecture Proved in Every Rank for Generic Curves of Large Genus

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/ULGKH.JAVDG  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25563048  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25320581  
**Hexagon:** https://hexagonmath.org/2612.03669  

## Summary

We prove the Grothendieck–Katz `p`-curvature conjecture in every rank `r` on the generic curve of genus `g >= 8r²`, with arbitrarily many generic punctures: every algebraic connection of rank `r` with vanishing `p`-curvature at almost all primes becomes trivial on a finite étale cover, with no semisimplicity, rigidity, or geometric-origin hypothesis. The same conclusion holds in this range for generic smooth complete intersection curves of every multidegree and generic members of nonhyperelliptic ample linear systems on smooth projective toric surfaces, via a surface-group trace-finiteness criterion on nonseparating simple loops (and winding-number-zero loops for any fixed finite spin structure).

## Repository Contents

- `paper/grothendieck_katz_p_curvature_generic_curves_v2.pdf` — Frozen `v2` manuscript PDF (16 pages).
- `paper/grothendieck_katz_p_curvature_generic_curves_v2.tex` — Standalone public LaTeX source for `v2`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v1`](https://github.com/david44hello/paper_grothendieck-katz-p-curvature-generic-curves/tree/v1/lean), Apache License 2.0).
- Earlier release: tag [`v1`](https://github.com/david44hello/paper_grothendieck-katz-p-curvature-generic-curves/tree/v1).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_grothendieck-katz-p-curvature-generic-curves/tree/v1/lean (checked with `lake comparator` using `nanoda` 0.4.32). 17 of 22 checked statements are proved unconditionally (the trace-difference dimension identity in display 3, the short-word bound of Lemma 2.1, linear identities in Lemmas 2.2 and 3.1, genus counts in Propositions 4.2 and 5.3, the Euclidean shear step in Lemma 5.1, finite trace test lists, semisimple conjugacy, finite-orbit, rank-range, and torsion-trace steps in Section 6 and Corollary 6.1, and constant-trace, solvable-image, and finite-order unipotent steps in Section 7), and 5 (the plane-curve genus bound in Section 1, winding identities in display 12 and Lemma 5.2, passage to finite image in Proposition 7.1, and positivity of s in display 18 of Section 9.1) are proved from the plane-curve genus formula, the boundary winding formula cited from Salter, 2019 and reversal rule, finite image on a dense parameter set obtained from Bost, 2001, and Katz, 1970, and the adjunction formula cited from Banerjee and Salter, 2026, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems A and B, algebraic connections and p-curvature, moduli of curves, mapping class groups, spin structures, surface topology, and the unformalized geometric arguments of Sections 1–9 are not formalized as stated.

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 11:35:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
