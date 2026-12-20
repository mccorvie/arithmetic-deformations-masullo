# What has been formalized

This is a **partial formalization** of the 13 December 2026 manuscript. Start with the [chapter index](README.md) to find a printed result. The [statement comparison](../Concordance/scope.md) describes the mathematical differences for [28 priority results](PRIORITIES.md). The [chapter import guide](MODULES.md) links each module to its implementation. Lean namespaces can still reflect the earlier papers. In particular, ADIV concerns prismatic cohomology in **Part II**. Part IV of the book concerns arithmetic crystals.

## Four machine-checked statements

[Statements.lean](../../Statements.lean) gives the exact types. [Main.lean](../../Main.lean) contains the proofs. [Challenge.lean](../../Challenge.lean) restates the four goals with placeholders for the comparison tool. The rest of the library includes unfinished proofs.

| Book result | Lean proof in `Masullo` | What the proof establishes | What the book also asks for |
|---|---|---|---|
| [I.3.3.1.1](I.3.md#r-i-3-3-1-1), p. 89 | `main_target` | If multiplication by a prime is injective on the original ring, it stays injective in the factorial completion of the divided-power system. Reduction modulo every power of the prime is bijective. | This is a classical reduction step. The proposition compares completed q-divided power envelopes and identifies the augmentation. |
| [II.1.4.3.2](II.1.md#r-ii-1-4-3-2) | `adiv_3_2_2` | Under the stated factorial divisibility bound, the indicated divided-power level lies in the image of the weighted ideal. The bound works for all smooth schemes, diagonal charts and cosimplicial degrees in the statement. | Check both filtrations for both algebras and the factorials used in the final text. |
| [II.3.3.3.2](II.3.md#r-ii-3-3-3-2) | `adiv_3_2_4` | For a normalized I-crystalline global prism, there exists a de Rham comparison natural on Zariski opens and compatible with the global unit. | Identify this isomorphism with the canonical maps in the book and check the completed étale construction for both algebras. |
| [II.3.7.1.2](II.3.md#r-ii-3-7-1-2), p. 202 | `adiv_5_1_2` | Given an affine chart, a prime, two specified resolutions and an evaluation map, the induced map on alternating cochain complexes of modules is a quasi-isomorphism. | Identify the totals with site cohomology and construct a canonical multiplicative equivalence on all smooth schemes, compatible with étale restriction. |

The fourth proof illustrates the distinction between a theorem and its inputs. [The affine development](ADIV.md#r-adiv-5-1-2) also proves existence of both resolutions, existence and uniqueness of the evaluation map under the stated hypotheses, and its description on the crystalline fibre. Passing from these affine comparisons of complexes to a global equivalence of algebras still requires a comparison with site cohomology and descent.

## Further machine-checked results

The following results have proofs in the library with no admitted steps in their dependencies. The links give the individual declarations and their precise hypotheses.

- [Affine functoriality](ADII.md#r-adii-7-1-3) includes the zigzag of quasi-isomorphisms, independence of extra generators and composition of pullbacks in the derived category. [Totalization](ADII.md#r-adii-7-2-1) constructs a strict I-algebra model over the Taylor completion Ŝ. [Reduction](ADII.md#r-adii-7-2-2) gives a natural comparison with the de Rham complex.
- [Étale descent](ADII.md#r-adii-7-3-1) includes affine hyperdescent, a global algebra model, functorial pullbacks and specialization. The proof of `globalization` constructs the model by comparing the bar construction on smooth charts with its values on an affine étale hypercover.
- [Taylor stratifications](ADIV.md#r-adiv-4-1-4) exist for the specified finite locally free integrable PD quasi-nilpotent connections. For fixed charts, the identification with the connection determines a unique comparison isomorphism over the identity. [The lifting criterion](ADIV.md#r-adiv-4-1-6) compares lifts and compatible adic extensions given an adic realization equivalence.

## Recent comparisons

The [individual statements](PRIORITIES.md#individual-statements-in-parts-i-and-ii) link to the proofs and show the dependency scan for each declaration.

- **Rational comparison.** The calculations for [I.3.1.3.1](I.3.md#r-i-3-1-3-1) include the enlarged envelopes and the original envelope at prime-power orders. The affine Taylor comparison is natural on smooth ℤ-algebras. A further calculation treats both enlargements object by object.
- **Relative cohomology.** The chosen relative complex carries a q-connection in every degree. The full existence result in [I.3.5.5.1](I.3.md#r-i-3-5-5-1) still requires comparisons of the special fibre, rational diagrams and framed complexes.
- **Change of frame.** All six clauses of [I.3.5.6.1](I.3.md#r-i-3-5-6-1) are proved as printed: Taylor transport for three lifts satisfies the integral cocycle (including at 2), and the canonical symmetric monoidal frame-change equivalence satisfies four-frame coherence.
- **Prismatic comparisons.** The [Hodge–Tate comparison and spectral sequence](II.3.md#r-ii-3-8-3-1) are proved for stand-in objects; the general crystalline comparison ([II.3.8.2.1](II.3.md#r-ii-3-8-2-1)) and generic-fibre étale comparison ([II.3.8.4.1](II.3.md#r-ii-3-8-4-1)) remain open.

## Reading proof status

A declaration can have a proof while a lemma it uses still has a placeholder. The [priority results table](PRIORITIES.md) and the [status tracker](../status/index.html) grade every printed result **clause by clause** (proved as printed, given cited theorems, in the E∞ model or for another stand-in, stated with proof open, or partly stated/unstated), rather than by raw declaration counts. A supporting lemma and a theorem can cite the same printed number; for example, [I.3.5.3.1](I.3.md#r-i-3-5-3-1) has [Lean results on period-ring coefficients](ADII.md#r-adii-9-2-1) while the functorial comparison with AΩ remains open.

When using the formalization, check the hypotheses and conclusions as well as the dependencies. Three examples illustrate why.

- [I.3.2.4.1](I.3.md#r-i-3-2-4-1) has a derived-category cocycle and a further assertion about higher compatibilities. The cocycle proves the first of these.
- [I.1.6.4.3](I.1.md#r-i-1-6-4-3) and [I.1.7.2.1](I.1.md#r-i-1-7-2-1) require a comparison with Habiro coefficients before Taylor expansion. [I.3.2.1.4](I.3.md#r-i-3-2-1-4) also calls for a derived limit of reductions and a comparison between the étale and Zariski constructions as algebras.
- [II.3.4.1.3](II.3.md#r-ii-3-4-1-3), p. 182, asks for a tensor equivalence on the special fibre. Uniqueness of the comparison over a fixed connection leaves functoriality for arbitrary morphisms and compatibility with tensor products to check. [II.3.4.2.1](II.3.md#r-ii-3-4-2-1) concerns the category of lifts.
