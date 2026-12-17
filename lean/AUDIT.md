# Kernel axiom audit

Lean reported dependencies for 22 distinct declarations in 20 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 11.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `GrothendieckKatz.cor_6_1_finite_traces` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrothendieckKatz.cor_6_1_torsion_traces` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrothendieckKatz.formula_12` | 15 | `Quot.sound`, `propext` |
| `GrothendieckKatz.formula_13` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrothendieckKatz.formula_14` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrothendieckKatz.formula_3_dim` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrothendieckKatz.lemma_2_1` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrothendieckKatz.lemma_2_2` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrothendieckKatz.lemma_3_1` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrothendieckKatz.lemma_5_1_shears` | 16 | `Quot.sound`, `propext` |
| `GrothendieckKatz.prop_4_2_genus_count` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrothendieckKatz.prop_7_1_finite_image` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrothendieckKatz.prop_7_1_solvable` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrothendieckKatz.prop_7_1_trace_constant` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrothendieckKatz.sec1_plane_curve_bound` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrothendieckKatz.sec6_LL_range` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrothendieckKatz.sec6_equal_characters` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrothendieckKatz.sec6_finite_orbit` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrothendieckKatz.sec6_finite_sublist` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrothendieckKatz.sec6_finite_test_list` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrothendieckKatz.sec7_2_unipotent` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `GrothendieckKatz.sec9_1_s_pos` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
