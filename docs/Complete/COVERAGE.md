# What has been formalized

This is a partial Lean formalization of the manuscript dated 13 December 2026. The [chapter index](README.md) locates each numbered result. The [priority guide](PRIORITIES.md) matches earlier references to the current edition.

| Scope | Printed claims proved outright | With citations | Model only | Remaining |
|---|---:|---:|---:|---:|
| Part I | 301/301 | 0 | 0 | 0 |
| Part II | 198/206 | 0 | 2 | 6 |
| Part II priorities | 66/68 | 0 | 2 | 0 |
| All priority clauses | 133/135 | 0 | 2 | 0 |
| Whole book | 1,163/1,609 | 4 | 40 | 402 |

The priority rows are subsets. **Outright** means a proof of the printed claim on the standard Lean axioms. **With citations** means the proof uses at least one kernel-tracked literature result. **Model only** means a proof for a substitute object or formulation. **Remaining** includes unfinished proofs, partial statements and missing formulations.

## Part I

The affine comparison [I.3.5.3.1](I.3.md#r-i-3-5-3-1) (5/5 outright) relates the Habiro and Taylor constructions to AΩ. The comparison is functorial as an equivalence of algebras on the specified completed sources.

For smooth proper schemes, the isomorphism over L exists in each degree. The specified period comparison β is natural in all morphisms. Over L, compatible choices for a single map under the torsion-free hypotheses coexist with a Gaussian example obstructing simultaneous descent of the specified β. The comparison torsors and the affine Grassmannian quotient use the same Betti rank.

The proof constructs the global q-crystalline comparison on finite covers. For the integral Artin comparison it proves the case of the complex fibres used here. The general proper comparison for arbitrary torsion sheaves remains a separate declaration in the library.

See [I.3.5.3.2](I.3.md#r-i-3-5-3-2) (5/5 outright) for β and [I.3.5.3.3](I.3.md#r-i-3-5-3-3) (6/6 outright) for torsors and lattices. For the derived algebra constructions, see [I.1.6.4.3](I.1.md#r-i-1-6-4-3) (3/3 outright), [I.3.2.4.1](I.3.md#r-i-3-2-4-1) (6/6 outright) and [I.3.5.5.1](I.3.md#r-i-3-5-5-1) (7/7 outright).

## Part II

The [primewise comparison](II.3.md#r-ii-3-7-1-2) relates the completed construction to prismatic cohomology. Its applications include the crystalline comparison [II.3.8.2.1](II.3.md#r-ii-3-8-2-1) (8/8 outright), Hodge–Tate comparison [II.3.8.3.1](II.3.md#r-ii-3-8-3-1) (3/3 outright) and étale comparison [II.3.8.4.1](II.3.md#r-ii-3-8-4-1) (1/3 outright). The latter asks for a comparison on the étale site, including its canonicity.

## Clauses still awaiting a proof on standard axioms

- **Part I** · All clauses verified.
- **Part II** · [II.3.5.2.2](II.3.md#r-ii-3-5-2-2) c1, c4, c6 · [II.3.5.2.3](II.3.md#r-ii-3-5-2-3) c1, c2 · [II.3.5.2.4](II.3.md#r-ii-3-5-2-4) c3 · [II.3.8.4.1](II.3.md#r-ii-3-8-4-1) c1, c2

## Four comparator statements

[Statements.lean](../../Statements.lean) gives the exact contracts and [Main.lean](../../Main.lean) gives their proofs. [Challenge.lean](../../Challenge.lean) contains the comparison harness. The rightmost column describes what has to be checked beyond each individual contract. The chapter links include later work on those requirements.

| Book result | Lean proof in `Masullo` | What the proof establishes | What the book also asks for |
|---|---|---|---|
| [I.3.3.1.1](I.3.md#r-i-3-3-1-1), p. 89 | `main_target` | If multiplication by a prime is injective on the original ring, it stays injective in the factorial completion of the divided-power system. Reduction modulo every power of the prime is bijective. | This is a classical reduction step. The proposition compares completed q-divided power envelopes and identifies the augmentation. |
| [II.1.4.3.2](II.1.md#r-ii-1-4-3-2) | `adiv_3_2_2` | Under the stated factorial divisibility bound, the indicated divided-power level lies in the image of the weighted ideal. The bound works for all smooth schemes, diagonal charts and cosimplicial degrees in the statement. | Check both filtrations for both algebras and the factorials used in the final text. |
| [II.3.3.3.2](II.3.md#r-ii-3-3-3-2) | `adiv_3_2_4` | For a normalized I-crystalline global prism, there exists a de Rham comparison natural on Zariski opens and compatible with the global unit. | Identify this isomorphism with the canonical maps in the book and check the completed étale construction for both algebras. |
| [II.3.7.1.2](II.3.md#r-ii-3-7-1-2), p. 202 | `adiv_5_1_2` | Given an affine chart, a prime, two specified resolutions and an evaluation map, the induced map on alternating cochain complexes of modules is a quasi-isomorphism. | Identify the totals with site cohomology and construct a canonical multiplicative equivalence on all smooth schemes, compatible with étale restriction. |

The four contracts have independent axiom checks. Full-book counts and the list of [literature declarations](../RELEASE_NOTES.md) cover the broader development.
