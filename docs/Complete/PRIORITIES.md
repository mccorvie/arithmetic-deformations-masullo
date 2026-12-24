# Priority results

[All chapters](README.md) · [Proof coverage](COVERAGE.md) · [Exact comparator statements](../../Statements.lean)

Follow an earlier number for the Lean names and a complete manuscript number for the chapter. Each row breaks the corresponding current-manuscript result into its printed clauses and grades each clause against source revision `a0dbf64ca2b1`. Across the 27 priority results with active current-manuscript counterparts (135 clauses total): **104** proved as printed, **3** given cited theorems, **6** in the E∞ model, **7** for another stand-in, **5** stated with proof open, and **10** partly stated or unstated.

**In the E∞ model** counts the seven clauses proved in the project's commutative chain-algebra model of E∞-algebras (I.1.6.4.3 c1–c2; I.3.2.4.1 c6; I.3.5.1.1 c4; I.3.5.2.2 c2; I.3.5.5.1 c1, c4). **For another stand-in** counts clauses proved for another stand-in object rather than the printed object. **Stated, proof open** combines clauses stated as printed or for a stand-in whose proof remains open. The final column (**Lean declarations filed under this number**) counts individual declarations citing the earlier number and is not a completion status. [Compare the 28 statements with the final manuscript](../Concordance/scope.md) and see the [individual statements](#individual-statements-in-parts-i-and-ii) below.

## ADII

| Earlier result | Complete | Clauses | Proved as printed | Given cited theorems | In the E∞ model | For another stand-in | Stated, proof open | Partly stated or unstated | Lean declarations filed under this number |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| [ADII 7.1.3](ADII.md#r-adii-7-1-3) | [I.3.2.4.1](I.3.md#r-i-3-2-4-1) | 6 | 6 | 0 | 0 | 0 | 0 | 0 | 11 |
| [ADII 7.2.1](ADII.md#r-adii-7-2-1) | [I.1.6.4.3](I.1.md#r-i-1-6-4-3) | 3 | 1 | 0 | 2 | 0 | 0 | 0 | 37 |
| [ADII 7.2.2](ADII.md#r-adii-7-2-2) | [I.1.7.2.1](I.1.md#r-i-1-7-2-1) | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 126 |
| [ADII 7.3.1](ADII.md#r-adii-7-3-1) | [I.3.2.1.4](I.3.md#r-i-3-2-1-4) | 7 | 6 | 0 | 0 | 0 | 1 | 0 | 219 |
| [ADII 9.1.1](ADII.md#r-adii-9-1-1) | [I.3.5.1.1](I.3.md#r-i-3-5-1-1) | 6 | 4 | 0 | 1 | 1 | 0 | 0 | 8 |
| [ADII 9.1.2](ADII.md#r-adii-9-1-2) | [I.3.5.2.2](I.3.md#r-i-3-5-2-2) | 7 | 6 | 0 | 1 | 0 | 0 | 0 | 127 |
| [ADII 9.2.1](ADII.md#r-adii-9-2-1) | [I.3.5.3.1](I.3.md#r-i-3-5-3-1) | 5 | 2 | 2 | 0 | 0 | 0 | 1 | 15 |
| [ADII 9.3.1](ADII.md#r-adii-9-3-1) | [I.3.5.5.1](I.3.md#r-i-3-5-5-1) | 7 | 5 | 0 | 2 | 0 | 0 | 0 | 88 |
| [ADII 9.3.2](ADII.md#r-adii-9-3-2) | [I.3.5.5.2](I.3.md#r-i-3-5-5-2) | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 16 |
| [ADII 9.4.1](ADII.md#r-adii-9-4-1) | [I.3.5.6.1](I.3.md#r-i-3-5-6-1) | 6 | 6 | 0 | 0 | 0 | 0 | 0 | 74 |
| [ADII 10.1.1](ADII.md#r-adii-10-1-1) | [I.3.2.1.3](I.3.md#r-i-3-2-1-3) | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 29 |
| [ADII 10.3.1](ADII.md#r-adii-10-3-1) | — | — | — | — | — | — | — | — | 8 |
| [ADII 10.5.1](ADII.md#r-adii-10-5-1) | [I.3.1.3.1](I.3.md#r-i-3-1-3-1) | 11 | 11 | 0 | 0 | 0 | 0 | 0 | 94 |
| **Subtotal (ADII)** | — | **67** | **56** | **2** | **6** | **1** | **1** | **1** | **852** |

### Scope of the ADII comparisons

- **7.1.3** · The affine zigzag, independence of presentation and composition of pullbacks are checked. Compare the Taylor completion in the final statement.
- **7.2.1** · The final statement starts with Habiro coefficients. Check strict totalization and the comparison with normalization after Taylor expansion.
- **7.2.2** · The reduction must be natural in all algebra maps. Check the change of coefficients and the mixed complex.
- **7.3.1** · The final theorem also carries the label of AD-II 8.2.1. Check refinement, global pullbacks, specialization, completion and the change of site.
- **9.1.1** · Route through §7 for the framed complex and special fibre. Also identify the inverse limit of Habiro reductions and the completed structure sheaf on the final site.
- **9.1.2** · Check semilinearity, naturality, the derived p-completion for Frobenius and the unit condition on the integer b for change of parameter.
- **9.2.1** · Include the map from the Habiro complex. Both coefficient maps send q to the Teichmüller element and both completions use the indicated two-generator ideal.
- **9.3.1** · Separate the affine comparison from proper smooth projectivity. Retain the finite projectivity assumption in all degrees. Compare the relative Habiro input.
- **9.3.2** · The item is a corollary. Read the hypothesis at line 8508 and require the additional identification with the ordinary Gauss–Manin connection after reduction.
- **9.4.1** · Check the symmetric monoidal equivalence, three-frame composition, four-frame coherence and integrality at 2. The logarithm lemma moved to line 6956.
- **10.1.1** · Compare the definition at line 6306. The final statement identifies the completed site sections, Taylor complex and normalized diagonal.
- **10.3.1** · No active replacement identified for the U-filtration statement. Keep the original proof task identifiable under v1. The related sixth-root remark at line 5808 concerns a different claim.
- **10.5.1** · Separate prime-power orders for the original algebra from all orders for the enlargements. Check Bockstein normalization, the décalage parameter and descent.

## ADIV

| Earlier result | Complete | Clauses | Proved as printed | Given cited theorems | In the E∞ model | For another stand-in | Stated, proof open | Partly stated or unstated | Lean declarations filed under this number |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| [ADIV 3.1.2](ADIV.md#r-adiv-3-1-2) | [II.1.3.3.1](II.1.md#r-ii-1-3-3-1) | 7 | 7 | 0 | 0 | 0 | 0 | 0 | 9 |
| [ADIV 3.2.1](ADIV.md#r-adiv-3-2-1) | [II.1.4.3.1](II.1.md#r-ii-1-4-3-1) | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 2 |
| [ADIV 3.2.2](ADIV.md#r-adiv-3-2-2) | [II.1.4.3.2](II.1.md#r-ii-1-4-3-2) | 6 | 6 | 0 | 0 | 0 | 0 | 0 | 6 |
| [ADIV 3.2.3](ADIV.md#r-adiv-3-2-3) | [II.1.5.3.2](II.1.md#r-ii-1-5-3-2) | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 14 |
| [ADIV 3.2.4](ADIV.md#r-adiv-3-2-4) | [II.3.3.3.2](II.3.md#r-ii-3-3-3-2) | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 21 |
| [ADIV 3.2.5](ADIV.md#r-adiv-3-2-5) | [II.3.3.3.4](II.3.md#r-ii-3-3-3-4) | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 11 |
| [ADIV 4.1.2](ADIV.md#r-adiv-4-1-2) | [II.2.2.1.1](II.2.md#r-ii-2-2-1-1) · [II.2.2.2.2](II.2.md#r-ii-2-2-2-2) | 7 | 7 | 0 | 0 | 0 | 0 | 0 | 7 |
| [ADIV 4.1.4](ADIV.md#r-adiv-4-1-4) | [II.3.4.1.3](II.3.md#r-ii-3-4-1-3) | 7 | 7 | 0 | 0 | 0 | 0 | 0 | 53 |
| [ADIV 4.1.5](ADIV.md#r-adiv-4-1-5) | [II.3.4.1.4](II.3.md#r-ii-3-4-1-4) | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 38 |
| [ADIV 4.1.6](ADIV.md#r-adiv-4-1-6) | [II.3.4.2.1](II.3.md#r-ii-3-4-2-1) | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 17 |
| [ADIV 4.2.2](ADIV.md#r-adiv-4-2-2) | [II.3.5.1.2](II.3.md#r-ii-3-5-1-2) | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 47 |
| [ADIV 5.1.2](ADIV.md#r-adiv-5-1-2) | [II.3.7.1.2](II.3.md#r-ii-3-7-1-2) | 4 | 0 | 0 | 0 | 0 | 3 | 1 | 39 |
| [ADIV 5.3.1](ADIV.md#r-adiv-5-3-1) | [II.3.8.2.1](II.3.md#r-ii-3-8-2-1) | 8 | 0 | 1 | 0 | 1 | 0 | 6 | 30 |
| [ADIV 5.4.1](ADIV.md#r-adiv-5-4-1) | [II.3.8.3.1](II.3.md#r-ii-3-8-3-1) · [II.3.8.3.2](II.3.md#r-ii-3-8-3-2) | 5 | 0 | 0 | 0 | 5 | 0 | 0 | 53 |
| [ADIV 5.5.1](ADIV.md#r-adiv-5-5-1) | [II.3.8.4.1](II.3.md#r-ii-3-8-4-1) | 3 | 0 | 0 | 0 | 0 | 1 | 2 | 40 |
| **Subtotal (ADIV)** | — | **68** | **48** | **1** | **0** | **6** | **4** | **9** | **387** |

### Scope of the ADIV comparisons

- **3.1.2** · Distinguish the fractions before completion from their completed versions. Check the change from M to G for the factorial bound and comparison at each order.
- **3.2.1** · Reuse the integral estimate only after checking the input algebra and divisibility condition.
- **3.2.2** · Check uniformity in the presentation, both fractions and the refinement for the lower bound.
- **3.2.3** · Separate factorial completion from coefficient completion. Compare injectivity and reduction and the coefficient diagram at line 14779.
- **3.2.4** · Prove the completed étale and Zariski comparisons and affine independence. Check the scalar ring for derived reduction.
- **3.2.5** · Perfectness and finite generation are over the completed base. Check the identification of the global complex before reusing the finiteness argument.
- **4.1.2** · Check the stratification first, then recover the connection by taking the difference of pullbacks. Compare the site and precisions.
- **4.1.4** · Check the completed coefficient system at line 15022 and distinguish the earlier result on successive factorial quotients.
- **4.1.5** · Track the connection in the differential and the change of sites and coefficients.
- **4.1.6** · Require finite local freeness, integrability, divided power quasi-nilpotence and compatible lifts over all charts and precisions with the specified fibre.
- **4.2.2** · Identify the restriction from the larger diagram with the completed étale construction and compare the actual pullbacks.
- **5.1.2** · Keep affine evaluation, existence of resolutions and global multiplicative descent separate. Check the completed factorial comparison II.3.7.1.4 separately.
- **5.3.1** · Track Frobenius, its scalar twist on affine charts and derived p-completion through descent.
- **5.4.1** · The sheaf comparison is the theorem. The spectral sequence and twist are now a distinct proposition with an explicit twisted abutment.
- **5.5.1** · Check the site and the Frobenius fixed points after inversion for every precision. Retain the affine consequence.

## Individual statements in Parts I and II

Some equations and examples have their own Lean statements. Their proofs can remain open even when all declarations citing the corresponding earlier theorem are clear. Each row below reports the dependency scan for just the linked declaration. Its hypotheses still apply.

| Complete | Mathematical scope | Lean declaration | Dependency scan |
|---|---|---|---|
| [I.3.1.2.1](I.3.md#r-i-3-1-2-1) | Taylor comparison for the two enlarged envelopes, for each smooth algebra | [`ADII.Hab.enlarged_taylor_comparison`](../../Masullo/PartI/Chapter3/HodgeTate/EnlargedCompletions.lean#L1146) | No gap found |
| [I.3.1.3.1](I.3.md#r-i-3-1-3-1) | Naturality of the rational comparison for the enlarged envelopes | [`ADII.Hab.rational_natural`](../../Masullo/PartI/Chapter3/HodgeTate/RationalComparison.lean#L36) | No gap found |
| [I.3.1.3.1](I.3.md#r-i-3-1-3-1) | The original envelope at prime-power orders | [`ADII.Hab.Original.prime_deRham`](../../Masullo/PartI/Chapter3/HodgeTate/RationalComparison/PrimeComparison.lean#L99) | No gap found |
| [I.3.1.3.3](I.3.md#r-i-3-1-3-3) | Earlier sixth-root calculation related to the remark | [`ADII.Hab.torus_fibre`](../../Masullo/PartI/Chapter3/HodgeTate/TorusSixthRoot.lean#L24) | No gap found |
| [I.3.2.1.3](I.3.md#r-i-3-2-1-3) | Unique natural equivalence from affine Taylor completion | [`ADII.Hab.TaylorNatural.existsUnique_completedComparison`](../../Masullo/PartI/Chapter3/QDeRham/TaylorComparison/CompletedComparison.lean#L55) | No gap found |
| [I.3.5.3.1](I.3.md#r-i-3-5-3-1) | Finite reductions of the additive period map | [`ADII.Hab.PeriodNormalization.isIso_periodMap_reduction`](../../Masullo/PartI/Chapter3/Periods/PeriodRing/PeriodNormalization.lean#L204) | No gap found |
| [I.3.5.5.1](I.3.md#r-i-3-5-5-1) | Model construction assuming rational diagrams, special fibre and framed comparison | [`ADII.Scholze.RelativeTotal.chainModel_of_comparisons`](../../Masullo/PartI/Chapter3/Relative/ProperCohomology/ChainModel.lean#L46) | No gap found |
| [I.3.5.5.1](I.3.md#r-i-3-5-5-1) | Existence of the full relative complex | [`ADII.Scholze.exists_relativeComplex`](../../Masullo/PartI/Chapter3/Relative/ProperCohomology/Results.lean#L26) | No gap found |
| [I.3.5.5.2](I.3.md#r-i-3-5-5-2) | Connection on the specific relative complex in every degree | [`ADII.Scholze.RelativeTotal.relCoh_connection`](../../Masullo/PartI/Chapter3/Relative/ProperCohomology/ConnectionModel.lean#L180) | No gap found |
| [I.3.5.5.2](I.3.md#r-i-3-5-5-2) | A model and connection together | [`ADII.Scholze.exists_relativeComplex_connection`](../../Masullo/PartI/Chapter3/Relative/ProperCohomology/Results.lean#L51) | No gap found |
| [I.3.5.6.1](I.3.md#r-i-3-5-6-1) | Integral composition for three lifts of a single frame | [`ADII.Scholze.pdTaylorTransport_cocycle`](../../Masullo/PartI/Chapter3/FrameChange/Equivalence/TripleTransport.lean#L217) | No gap found |
| [I.3.5.6.1](I.3.md#r-i-3-5-6-1) | Equivalence between different frames | [`ADII.Scholze.exists_frameChange`](../../Masullo/PartI/Chapter3/FrameChange/Coherence.lean#L30) | No gap found |
| [I.3.5.6.1](I.3.md#r-i-3-5-6-1) | Compatible equivalences for a family of frames | [`ADII.Scholze.exists_frameChange_cocycle`](../../Masullo/PartI/Chapter3/FrameChange/Coherence.lean#L52) | No gap found |
| [II.3.7.1.2](II.3.md#r-ii-3-7-1-2) | Existence of the two affine diagrams | [`ADIV.PrimeComparison.resolutions_exist`](../../Masullo/PartII/Chapter3/PrimewiseComparison.lean#L4032) | No gap found |
| [II.3.7.1.2](II.3.md#r-ii-3-7-1-2) | Existence and uniqueness of evaluation | [`ADIV.PrimeComparison.evaluation_existsUnique`](../../Masullo/PartII/Chapter3/PrimewiseComparison.lean#L1880) | No gap found |
| [II.3.7.1.2](II.3.md#r-ii-3-7-1-2) | Quasi-isomorphism on the marked affine diagrams | [`ADIV.PrimeComparison.p_comparison`](../../Masullo/PartII/Chapter3/PrimewiseComparison.lean#L3254) | No gap found |
| [II.3.8.2.1](II.3.md#r-ii-3-8-2-1) | Global comparison with crystalline cohomology | [`ADIV.PrimeComparison.crystalline_comparison`](../../Masullo/PartII/Chapter3/Comparisons/Classical/CrystallineComparison.lean#L27) | No gap found |
| [II.3.8.2.1](II.3.md#r-ii-3-8-2-1) | Affine Frobenius formula in equation (II.3.8.2.4) | [`ADIV.Interpolation.crystalline_frobenius_pullback`](../../Masullo/PartII/Chapter3/Comparisons/Interpolation.lean#L290) | No gap found |
| [II.3.8.2.1](II.3.md#r-ii-3-8-2-1) | Further specialization along a divided power base in equation (II.3.8.2.5) | [`ADIV.PrimeComparison.affine_dividedPower_specialization`](../../Masullo/PartII/Chapter3/Comparisons/Classical.lean#L625) | Open here |
| [II.3.8.3.1](II.3.md#r-ii-3-8-3-1) | Affine Hodge–Tate calculation | [`ADIV.PrimeComparison.affine_hodgeTate`](../../Masullo/PartII/Chapter3/Comparisons/Classical/HodgeTateComparison.lean#L61) | No gap found |
| [II.3.8.3.1](II.3.md#r-ii-3-8-3-1) | Multiplicative symbols on the affine chart | [`ADIV.Interpolation.hodgeTate_symbols`](../../Masullo/PartII/Chapter3/Comparisons/Interpolation.lean#L454) | No gap found |
| [II.3.8.3.2](II.3.md#r-ii-3-8-3-2) | Spectral sequence including the twist and abutment filtration | [`ADIV.Interpolation.hodgeTate_spectralSequence`](../../Masullo/PartII/Chapter3/Comparisons/Interpolation.lean#L532) | No gap found |
| [II.3.8.3.3](II.3.md#r-ii-3-8-3-3) | The dlog class on the multiplicative group | [`ADIV.Interpolation.torus_hodgeTate`](../../Masullo/PartII/Chapter3/Comparisons/Interpolation.lean#L572) | Open here |
| [II.3.8.4.1](II.3.md#r-ii-3-8-4-1) | Affine comparison over the generic fibre | [`ADIV.PrimeComparison.affine_etale`](../../Masullo/PartII/Chapter3/Comparisons/EtaleComparison.lean#L30) | Uses literature assumption |
| [II.3.8.4.1](II.3.md#r-ii-3-8-4-1) | Compatibility along the tower of coefficients on the affine basis | [`ADIV.Interpolation.nearbyCycles_affineBasis`](../../Masullo/PartII/Chapter3/Comparisons/EtaleComparison.lean#L73) | Uses literature assumption |
| [II.3.8.4.2](II.3.md#r-ii-3-8-4-2) | The cyclotomic perfect point | [`ADIV.Interpolation.cyclotomic_perfect_point`](../../Masullo/PartII/Chapter3/Comparisons/Interpolation.lean#L810) | Open here |
