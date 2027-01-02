# Release notes

## 2027-01-01 · Part I complete on standard Lean axioms; period, Betti, and crystalline comparisons

Part I now has **301 of 301 clauses proved outright**, up from 275 in the 24 December release. All five clauses of the proper Betti comparison and all six clauses on the comparison torsors and lattices have proofs on the standard Lean axioms. All printed clauses of Part I pass the same check.

| Scope | Printed claims proved outright | With citations | Model only | Remaining |
|---|---:|---:|---:|---:|
| Part I | 301/301 | 0 | 0 | 0 |
| Part II | 198/206 | 0 | 2 | 6 |
| Part II priorities | 66/68 | 0 | 2 | 0 |
| All priority clauses | 133/135 | 0 | 2 | 0 |
| Whole book | 1,163/1,609 | 4 | 40 | 402 |

The priority rows overlap the other rows. Each clause belongs to a single proof category within its row. The last column includes partial statements and open proofs. Of the 447 numbered results, **296** have every printed clause proved outright.

### What the comparisons establish

- [I.3.5.3.1](Complete/I.3.md#r-i-3-5-3-1) (5/5 outright) gives the period comparison. The comparison is functorial as an equivalence of algebras on the specified completed sources.
- [I.3.5.3.2](Complete/I.3.md#r-i-3-5-3-2) (5/5 outright) and [I.3.5.3.3](Complete/I.3.md#r-i-3-5-3-3) (6/6 outright) treat the Betti comparison and its moduli.
- The three later prismatic comparisons in Part II are [II.3.8.2.1](Complete/II.3.md#r-ii-3-8-2-1) (8/8 outright), [II.3.8.3.1](Complete/II.3.md#r-ii-3-8-3-1) (3/3 outright) and [II.3.8.4.1](Complete/II.3.md#r-ii-3-8-4-1) (1/3 outright). See the [coverage guide](Complete/COVERAGE.md) for the remaining clauses.

For smooth proper schemes, the isomorphism over L exists in each degree. The specified period comparison β is natural in all morphisms. Over L, compatible choices for a single map under the torsion-free hypotheses coexist with a Gaussian example obstructing simultaneous descent of the specified β. The comparison torsors and the affine Grassmannian quotient use the same Betti rank.

The proof constructs the global q-crystalline comparison on finite covers. For the integral Artin comparison it proves the case of the complex fibres used here. The general proper comparison for arbitrary torsion sheaves remains a separate declaration in the library.

### Verification

A clause counts as proved outright when a matching theorem, or a group of theorems that establish it together, has been reviewed against the statement in the book and its proof uses at most `propext`, `Classical.choice` and `Quot.sound`. The counts cover the 13 December 2026 edition.

The library contains **235,019** theorems with proofs, of which **233,934** are proved outright. Of the others, 286 depend on cited results and 799 still use an open input. The library has 497 open declarations. The four [comparator targets](../Statements.lean) pass the standard-axiom check independently.

[Build instructions](../README.md) explain how to reconstruct the Tau Ceti dependency. The expected Git tree is `a3e3002ad0047b5f77b96d1178f6ba81688940b6`. The [source checksums](../LEAN_SOURCE_SHA256) identify the Lean sources in this release.

### Literature declarations

The library contains 11 kernel-tracked literature declarations. The links lead to their exact statements and sources. For every credited clause in Parts I and II the reviewed proof, including its existence requirements, is independent of these declarations. The four conditional clauses elsewhere are [III.3.2.1.11](Complete/III.3.md#r-iii-3-2-1-11) c2 and c3 and [III.3.2.1.13](Complete/III.3.md#r-iii-3-2-1-13) c1 and c2. They require `exists_cmUniformization`.

- [`bhattMathew_arc`](../Masullo/PartII/Chapter3/Comparisons/Interpolation/NearbyCycles/Descent/ArcLiterature.lean#L32)
- [`bms_5_7_proper_smooth_constants_comparison`](../Masullo/PartI/Chapter3/Periods/Analytic/ConstantsToAInfLiterature.lean#L40)
- [`bs_16_10_smallEnvelopes`](../Masullo/Foundations/PrismaticSite/Literature.lean#L51)
- [`bs_4_12`](../Masullo/Foundations/PrismaticSite/Literature.lean#L39)
- [`cmWeberValue_generates`](../Masullo/PartIII/Chapter3/AnalyticGroups/ComplexMultiplication.lean#L758)
- [`exists_cmUniformization`](../Masullo/PartIII/Chapter3/AnalyticGroups/ComplexMultiplication.lean#L79)
- [`exists_cm_integral_data`](../Masullo/PartIII/Chapter3/AnalyticGroups/ComplexMultiplication.lean#L983)
- [`punctured_j_transcendental`](../Masullo/PartIII/Chapter3/AnalyticGroups/WeberObstruction.lean#L1949)
- [`scholze1_9_3_proper_etale_comparison`](../Masullo/PartI/Chapter3/Periods/Analytic/ProperAnalyticEtaleBridgeLiterature.lean#L30)
- [`scholze_weinstein`](../Masullo/PartIV/Chapter2/OrdinarySupersingular.lean#L404)
- [`sga4_xvi_4_1_proper`](../Masullo/PartI/Chapter3/Periods/EtaleComparison/ArtinLiterature.lean#L27)

### Earlier releases

The [24 December 2026 release notes](https://github.com/mccorvie/arithmetic-deformations-masullo/blob/a0852ff6fbcc1fdabc900322c76afe42dd07e67e/docs/RELEASE_NOTES.md) also include the 20 December release. Their counts and line references describe those versions.
