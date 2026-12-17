# Lean proofs: steps of the proof of the Grothendieck–Katz p-curvature conjecture for generic curves in the stable range

This folder proves in Lean 4 selected steps of the paper's proofs, stated with Lean's mathematical library: the linear algebra that replaces a crossing of two strands by disjoint detours through handles (Lemmas 2.1, 2.2 and 3.1), the genus counts and winding identities of Sections 4 and 5, the algebraic steps of Section 6 (a finite list of trace tests that works for every pair of representations, conjugacy of semisimple representations with equal characters, the finite orbit, and finiteness of the traces of torsion images in Corollary 6.1), the analytic steps of Proposition 7.1 and the solvability of a group acting unipotently on a chain of subspaces, the fact that a unipotent matrix of finite order is the identity, and the numerical conditions of Sections 1 and 9. Every theorem is proved from Lean's standard axioms, with its hypotheses stated in full. Theorems A and B themselves are not formalized.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 22 distinct declarations across 20 mapped rows (11 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
