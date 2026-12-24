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

- **Part I period and Betti comparisons.** **287 / 301** clauses in Part I are proved (**275** proved outright + **12** proved given kernel-tracked external literature theorems across **55 / 64** complete results, with the remaining **14** clauses in the E∞ chain-algebra / model layer). In particular, all five clauses of [I.3.5.3.2](I.3.md#r-i-3-5-3-2) (objectwise crystalline–étale comparison, pullback naturality in every integer degree, single-morphism compatibility, and non-descent over L at the Gaussian double cover and p = 3) and all six clauses of [I.3.5.3.3](I.3.md#r-i-3-5-3-3) are proved with zero `sorry` modulo cited literature theorems; four of five clauses of [I.3.5.3.1](I.3.md#r-i-3-5-3-1) are proved (`c1`, `c5` outright; `c2`, `c3` modulo literature; `c4` E∞-algebra structure deferred).
- **Rational comparison.** All eleven clauses of [I.3.1.3.1](I.3.md#r-i-3-1-3-1) are proved outright, including enlarged and original envelopes at prime-power orders and functorial affine comparison.
- **Relative cohomology.** Five of seven clauses of [I.3.5.5.1](I.3.md#r-i-3-5-5-1) are proved outright, with the remaining two (`c1`, `c4`) proved in the E∞ chain-algebra model.
- **Change of frame.** All six clauses of [I.3.5.6.1](I.3.md#r-i-3-5-6-1) are proved outright: Taylor transport for three lifts satisfies the integral cocycle (including at 2), and the canonical symmetric monoidal frame-change equivalence satisfies four-frame coherence.
- **Prismatic comparisons (Part II).** The [Hodge–Tate comparison and spectral sequence](II.3.md#r-ii-3-8-3-1) are proved for stand-in objects; the general crystalline comparison ([II.3.8.2.1](II.3.md#r-ii-3-8-2-1)) and generic-fibre étale comparison ([II.3.8.4.1](II.3.md#r-ii-3-8-4-1)) remain open.

## Reading proof status

A declaration can have a proof while a lemma it uses still has a placeholder or depends on a kernel-tracked cited literature theorem (`standard_result`). The [priority results table](PRIORITIES.md) and the [status tracker](../status/index.html) grade every printed result **clause by clause** (proved as printed, given cited theorems, in the E∞ model or for another stand-in, stated with proof open, or partly stated/unstated), rather than by raw declaration counts.

When using the formalization, check the hypotheses, cited literature theorems (listed in the [release notes](../RELEASE_NOTES.md)), and model layer as well as the dependencies. Three examples illustrate why.

- [I.3.5.3.1](I.3.md#r-i-3-5-3-1) has four of its five clauses proved (`c1`, `c5` outright and `c2`, `c3` modulo cited literature theorems), while `c4` (E∞-algebra compatibility) remains deferred.
- [I.1.6.4.3](I.1.md#r-i-1-6-4-3) (`c1`–`c2`) and [I.3.2.1.4](I.3.md#r-i-3-2-1-4) (`c5`) are formalized in the E∞ chain-algebra model layer rather than as intrinsic ∞-categorical algebra equivalences.
- In Part II, the general crystalline ([II.3.8.2.1](II.3.md#r-ii-3-8-2-1)) and generic-fibre étale ([II.3.8.4.1](II.3.md#r-ii-3-8-4-1)) prismatic comparisons remain open.
