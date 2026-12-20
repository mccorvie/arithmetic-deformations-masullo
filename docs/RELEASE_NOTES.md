# Release Notes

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
