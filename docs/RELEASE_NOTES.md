# Release Notes

## 24 December 2026 (`a0dbf64c`)

This release brings **Part I** of the 13 December 2026 manuscript to **287 / 301** proved clauses (`275` proved outright + `12` proved given kernel-tracked external literature theorems across `55 / 64` complete results, with the remaining `14` clauses deferred to the E∞-algebra model), closes every clause of Theorems **I.3.5.3.2** (`5 / 5`) and **I.3.5.3.3** (`6 / 6`), reduces open declarations across the library from `590` to `500`, and refreshes the [formalization status tracker](https://mccorvie.github.io/arithmetic-deformations-masullo/status/), [chapter guide](Complete/README.md), and [priority results table](Complete/PRIORITIES.md).

### Highlights

- **Part I coverage (audited at `91654186`, code revision `a0dbf64c`):**
  - **287 / 301** printed clauses proved (**275** proved outright using only standard Lean axioms + **12** proved given the existing cited literature theorems below, with zero transitive `sorryAx`), closing **55 / 64** numbered results in Part I.
  - **14 / 301** remaining Part I clauses are deferred to the E∞ chain-algebra / model layer (`12` proved for a model, `1` stated for a model with proof open, `1` partly stated).
  - **Theorem I.3.5.3.2 (`5 / 5` clauses closed):** unconditional crystalline–étale period comparison `properBetaObjectwise`, full pullback naturality in all integer degrees `i : ℤ` ([ProperBetaUnconditionalNatural.lean](../Masullo/PartI/Chapter3/Periods/Analytic/ProperBetaUnconditionalNatural.lean#L69)), single-morphism pullback compatibility `exists_comparison_single` ([BettiPullbacksExact.lean](../Masullo/PartI/Chapter3/Periods/BettiPullbacksExact.lean#L972)), and unconditional non-descent of `β_{Y,p}` over `L` at the Gaussian double cover `Spec(ℤ[1/2][z]/(z² + 1))` and `p = 3` ([GaussianSplitPoint_Final.lean](../Masullo/PartI/Chapter3/Periods/Analytic/GaussianSplitPoint_Final.lean#L106-L145)).
  - **Proposition I.3.5.3.3 (`6 / 6` clauses closed):** torsor structure, trivialization, canonical lattice, and compatible comparison families ([BettiLatticesExact.lean](../Masullo/PartI/Chapter3/Periods/BettiLatticesExact.lean)).
  - **Theorem I.3.5.3.1 (`4 / 5` clauses closed):** clauses `c1` and `c5` proved outright, clauses `c2` and `c3` proved given cited literature theorems (`c4` deferred to E∞-algebra structure).
- **Full-manuscript clause-graded coverage (`447` numbered results, `1,609` printed clauses):**
  - **276 / 447** numbered results have every printed clause proved (`+32` complete results since 20 December; `64` partial, `106` open, `1` unstated).
  - **1,094 / 1,609** printed clauses proved outright (`+97` since 20 December), **17** proved given cited literature theorems (`1,111 / 1,609` total proved), **61** proved for a stand-in/model, **217** stated with proof open (`138` waiting on an upstream open theorem, `79` missing their own proof), **102** stated for a stand-in with proof open, and **118** partly stated or unstated (`0` awaiting re-review).
  - **Priority results ([PRIORITIES.md](Complete/PRIORITIES.md)):** **107 / 135** clauses proved (**104** proved as printed + **3** given cited theorems, `6` in the E∞ model, `7` for another stand-in, `5` stated with proof open, `10` partly stated or unstated).
  - **Lean totals:** **174,635** theorems proved outright (+**502** proved given cited literature theorems) across **5,958** Lean modules, with **500** open declarations (`sorry`, down from `590`), and **0** `sorry` in definitions or statements.
  - **Four audited comparator targets** ([Statements.lean](../Statements.lean) / [Main.lean](../Main.lean)) remain proved outright with only `[propext, Classical.choice, Quot.sound]`.
  - **Dependency update:** `vendor/tauceti.patch` and `scripts/prepare-tauceti.sh` are updated to the Phase 3 Stacks-compatibility Tau Ceti tree (`1919c345e28b9946772db4d9d08aefe52eba94be`) so `bash scripts/prepare-tauceti.sh && lake build Masullo Challenge Main` reproduces the exact audited build.

### Cited Literature Theorems (`standard_result`)

Every external theorem accepted without Lean proof in this release is declared via `standard_result` and tracked mechanically in the kernel axiom audit. **15 `standard_result` declarations** are present across the entire library (6 from the 20 December release plus 9 Part I prismatic / $p$-adic Hodge theory / Artin comparison theorems):

| Declaration | Status vs. 20 Dec release | Source, theorem number, and page | Manuscript location |
|---|---|---|---|
| [`Masullo.Foundations.PrismaticSite.bs_4_12`](../Masullo/Foundations/PrismaticSite/Literature.lean#L37) | **New** | B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, Theorem 1.8(5), p. 4 (smooth affine base change after derived $(p, J)$-completion) | Part I, §I.3.5.3 |
| [`Masullo.Foundations.PrismaticSite.bs_16_10_smallEnvelopes`](../Masullo/Foundations/PrismaticSite/Literature.lean#L49) | **New** | B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, Remark 16.16, p. 113 & Lemma 16.10(2), p. 110 | Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104 |
| [`Masullo.Foundations.PrismaticSite.bs_16_16`](../Masullo/Foundations/PrismaticSite/Literature.lean#L62) | **New** | B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, Remark 16.16, p. 113 | Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104 |
| [`Masullo.Foundations.PrismaticSite.AOmega.bs_17_2_combined_prismatic_aomega_comparison`](../Masullo/PartI/Chapter3/Periods/Analytic/CoherentPrismaticAOmegaLiterature.lean#L34) | **New** | B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Annals of Math. 196 (2022) / arXiv:1905.08229v4, Theorem 17.2, pp. 117–120 | Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104 |
| [`Masullo.Foundations.PrismaticSite.AOmega.bms_5_5_tilted_acyclicity`](../Masullo/PartI/Chapter3/Periods/Analytic/TiltedAcyclicityLiterature.lean#L37) | **New** | B. Bhatt, M. Morrow, and P. Scholze, *Integral $p$-adic Hodge theory*, Publ. Math. IHÉS 128 (2018), Lemma 5.6, p. 47 | Theorem I.3.5.3.2, p. 103 |
| [`Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.bms_5_7_proper_smooth_constants_comparison`](../Masullo/PartI/Chapter3/Periods/Analytic/ConstantsToAInfLiterature.lean#L40) | **New** | B. Bhatt, M. Morrow, and P. Scholze, *Integral $p$-adic Hodge theory*, Publ. Math. IHÉS 128 (2018), Theorem 5.7, p. 47 | Theorem I.3.5.3.2, pp. 103–104 |
| [`Masullo.Foundations.PrismaticSite.AOmega.GlobalComparison.bms_9_4_iii_proEtale_to_formalSections`](../Masullo/PartI/Chapter3/Periods/Analytic/GlobalQOmegaToAOmegaLiterature.lean#L36) | **New** | B. Bhatt, M. Morrow, and P. Scholze, *Integral $p$-adic Hodge theory*, Publ. Math. IHÉS 128 (2018), Theorem 9.4(iii) & Proposition 9.14, pp. 70, 79–80 | Theorem I.3.5.3.2, p. 103 |
| [`Masullo.Complete.BettiLattices.ProperBeta.scholze1_9_3_proper_etale_comparison`](../Masullo/PartI/Chapter3/Periods/Analytic/ProperAnalyticEtaleBridgeLiterature.lean#L30) | **New** | P. Scholze, *$p$-adic Hodge theory for rigid-analytic varieties*, Forum Math. Pi 1 (2013), Theorem 9.3, p. 75 (citing R. Huber, Theorem 3.7.2) | Theorem I.3.5.3.2, pp. 103–104 |
| [`Masullo.Complete.BettiLattices.EtaleComparison.sga4_xvi_4_1_proper`](../Masullo/PartI/Chapter3/Periods/EtaleComparison/ArtinLiterature.lean#L27) | **New** | SGA 4 III, Exposé XVI, Théorème 4.1, pp. 232–233 (proper Artin comparison) | Theorem I.3.5.3.2, pp. 103–104 |
| [`Masullo.EtaleDescent.bhattMathew_arc`](../Masullo/PartII/Chapter3/Comparisons/Interpolation/NearbyCycles/Descent/ArcLiterature.lean#L32) | Present previously | B. Bhatt and A. Mathew, *The arc-topology*, arXiv:1807.04725v4, Theorem 5.4, p. 38 | §II.3.8.4 |
| [`Masullo.ADIII.exists_cmUniformization`](../Masullo/PartIII/Chapter3/AnalyticGroups/ComplexMultiplication.lean#L79) | Present previously | J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves* (GTM 151, Springer, 1994), Ch. II, §§4–5; *The Arithmetic of Elliptic Curves* (GTM 106), Ch. VI, Thm. 5.1 & Prop. 3.6 | Definition III.3.2.1.10, p. 290 |
| [`Masullo.ADIII.cmWeberValue_generates`](../Masullo/PartIII/Chapter3/AnalyticGroups/ComplexMultiplication.lean#L758) | Present previously | J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves* (GTM 151, Springer, 1994), Ch. II, Thm. 5.6 | Lemma III.3.2.1.13, p. 291 |
| [`Masullo.ADIII.exists_cm_integral_data`](../Masullo/PartIII/Chapter3/AnalyticGroups/ComplexMultiplication.lean#L983) | Present previously | J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves* (GTM 151, Springer, 1994), Ch. II, §§9–10 | Lemma III.3.2.1.15, p. 291 |
| [`Masullo.ADIII.punctured_j_transcendental`](../Masullo/PartIII/Chapter3/AnalyticGroups/WeberObstruction.lean#L1949) | Present previously | K. Barré-Sirieix, G. Diaz, F. Gramain, and G. Philibert, *"Une preuve de la conjecture de Mahler–Manin"*, Invent. Math. 124 (1996), pp. 1–9, Théorème, p. 1 | Example III.3.2.1.25, p. 294 |
| [`Masullo.PartIV.Shtukas.scholze_weinstein`](../Masullo/PartIV/Chapter2/OrdinarySupersingular.lean#L404) | Present previously | P. Scholze and J. Weinstein, *Moduli of $p$-divisible groups*, arXiv:1211.6357, Theorem B; *Berkeley Lectures on $p$-adic Geometry* (Annals of Math. Studies 207, Princeton Univ. Press, 2020), Thm. 12.1.5, Prop. 12.4.6, and Rem. 12.4.7 | §IV.2.9.3, p. 440 |

---

## 20 December 2026 (`496b0331`)

This release introduces clause-by-clause grading across the entire 13 December 2026 manuscript (`447` numbered results, `1,609` printed clauses), expands formalization coverage through all of Parts I–IV and Appendices A–B, and updates both the [formalization status tracker](https://mccorvie.github.io/arithmetic-deformations-masullo/status/) and the [priority results table](Complete/PRIORITIES.md) to report exact clause counts rather than raw declaration counts.

### Highlights

- **Clause-graded coverage (audited at `496b0331`):**
  - **244 / 447** numbered results have every printed clause proved (`76` partial, `125` open, `2` unstated).
  - **997 / 1,609** printed clauses are proved as printed, **4** proved given cited literature theorems, **81** proved for a stand-in, **271** stated with proof open (`181` waiting on an upstream open theorem, `90` missing their own proof), **121** stated for a stand-in with proof open, and **135** partly stated or unstated (`0` awaiting re-review).
  - **Priority results ([PRIORITIES.md](Complete/PRIORITIES.md)):** **99 / 135** clauses proved as printed (`0` given cited theorems, `7` in the E∞ chain-algebra model, `8` for another stand-in, `8` stated with proof open, `13` partly stated or unstated).
  - **Lean totals:** **129,728** theorems proved outright across **4,258** Lean modules, with **590** open declarations (`sorry`).
  - **Four audited comparator targets** ([Statements.lean](../Statements.lean) / [Main.lean](../Main.lean)) remain proved outright with only `[propext, Classical.choice, Quot.sound]`.
- **Why the count of open proofs increased since the 16 December release (`521` → `590`):**
  - Between the 16 December release (`faee089`) and this cut, a systematic clause-by-clause audit identified places where earlier Lean declarations carried extra hypotheses, proved weaker or stand-in versions, or omitted clauses of the printed statement. Those declarations were restated to match the printed manuscript faithfully, creating genuine open proof obligations where earlier declarations had closed weaker statements.
  - In particular, [`Masullo.Complete.CrystallineSite.QOmegaAlgebra.intrinsic_algebra_limit`](../Masullo/PartI/Chapter3/QDeRham/QOmegaChainAlgebraExact.lean#L1167) (and its companion `limit_witness`) was corrected to the model-independent derived-category limit statement matching Complete Theorem I.3.5.1.1 rather than requiring a strict chain-level cone map.

### Cited Literature Theorems (`standard_result`)

Every external theorem accepted without Lean proof in this release is declared via `standard_result` and tracked mechanically in the kernel axiom audit. **This release contains no Bhatt–Scholze prismatic cohomology citations.** Six `standard_result` declarations are present in total (five added since the 16 December release `faee089`):

| Declaration | Status vs. 16 Dec release | Source, theorem number, and page | Manuscript location |
|---|---|---|---|
| [`Masullo.EtaleDescent.bhattMathew_arc`](../Masullo/PartII/Chapter3/Comparisons/Interpolation/NearbyCycles/Descent/ArcLiterature.lean#L32) | Present previously | B. Bhatt and A. Mathew, *The arc-topology*, arXiv:1807.04725v4, Theorem 5.4, p. 38 | §II.3.8.4 |
| [`Masullo.ADIII.exists_cmUniformization`](../Masullo/PartIII/Chapter3/AnalyticGroups/ComplexMultiplication.lean#L79) | **New** | J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves* (GTM 151, Springer, 1994), Ch. II, §§4–5; *The Arithmetic of Elliptic Curves* (GTM 106), Ch. VI, Thm. 5.1 & Prop. 3.6 | Definition III.3.2.1.10, p. 290 |
| [`Masullo.ADIII.cmWeberValue_generates`](../Masullo/PartIII/Chapter3/AnalyticGroups/ComplexMultiplication.lean#L758) | **New** | J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves* (GTM 151, Springer, 1994), Ch. II, Thm. 5.6 | Lemma III.3.2.1.13, p. 291 |
| [`Masullo.ADIII.exists_cm_integral_data`](../Masullo/PartIII/Chapter3/AnalyticGroups/ComplexMultiplication.lean#L983) | **New** | J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves* (GTM 151, Springer, 1994), Ch. II, §§9–10 | Lemma III.3.2.1.15, p. 291 |
| [`Masullo.ADIII.punctured_j_transcendental`](../Masullo/PartIII/Chapter3/AnalyticGroups/WeberObstruction.lean#L1949) | **New** | K. Barré-Sirieix, G. Diaz, F. Gramain, and G. Philibert, *"Une preuve de la conjecture de Mahler–Manin"*, Invent. Math. 124 (1996), pp. 1–9, Théorème, p. 1 | Example III.3.2.1.25, p. 294 |
| [`Masullo.PartIV.Shtukas.scholze_weinstein`](../Masullo/PartIV/Chapter2/OrdinarySupersingular.lean#L404) | **New** | P. Scholze and J. Weinstein, *Moduli of $p$-divisible groups*, arXiv:1211.6357, Theorem B; *Berkeley Lectures on $p$-adic Geometry* (Annals of Math. Studies 207, Princeton Univ. Press, 2020), Thm. 12.1.5, Prop. 12.4.6, and Rem. 12.4.7 | §IV.2.9.3, p. 440 |
