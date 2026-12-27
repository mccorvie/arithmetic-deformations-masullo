# Arithmetic Deformations of Crystalline Cohomology

This repository contains Alessandro Maria Masullo’s *Arithmetic Deformations of Crystalline Cohomology* (revised 13 December 2026) and a partial Lean 4 formalization.

The current progress in the formalization, by chapter and section, with dependencies and Lean statistics can be found here: **[Formalization status tracker](https://mccorvie.github.io/arithmetic-deformations-masullo/status/)**

Part I covers global $q$-crystalline cohomology including Scholze's conjectures on $q$-de Rham cohomology (section I.3.5).  All the statements in Part I are formally verified, conditional on six statements assumed from the literature and one stand in for $E_\infty$ algebras (see below for more details).

- [Read the manuscript](paper/Arithmetic-Deformations-Complete.pdf) or [browse the formalization by chapter](docs/Complete/README.md).
- [See what the proofs cover](docs/Complete/COVERAGE.md), read the [release notes](docs/RELEASE_NOTES.md), and [compare the Lean statements with the manuscript](docs/Concordance/scope.md).
- [Inspect the four audited statements](Statements.lean) and [their proofs](Main.lean).

The [Lean modules](docs/Complete/MODULES.md) follow the book’s [Part I](Masullo/PartI), [Part II](Masullo/PartII), [Part III](Masullo/PartIII), [Part IV](Masullo/PartIV), [Appendix A](Masullo/AppendixA) and [Appendix B](Masullo/AppendixB). [Supplement](Masullo/Supplement) collects related material outside those chapters. To find a proof by its printed number, open the [chapter guide](docs/Complete/README.md) and follow the **Lean** link or the citation in the last column.

The library includes unfinished proofs. [Challenge.lean](Challenge.lean) is a comparison harness with placeholders for the four statements.

## Contents

- `paper/Arithmetic-Deformations-Complete.tex` — Complete LaTeX source of the manuscript.
- `paper/Arithmetic-Deformations-Complete.pdf` — Compiled PDF of the manuscript.


### Manuscript Overview

- **Part I:** Global $q$-crystalline cohomology ($q$-divided power envelopes and $h$-factorial filtration, the $q$-crystalline theory, comparison isomorphisms)
- **Part II:** Global Prismatic Cohomology (filtered Adams envelopes, the global Prismatic site, comparison isomorphisms)
- **Part III:** Global Lubin–Tate structures (global Lubin–Tate formal modules, local division schemes and geometric quotients, Kronecker–Weber, Lubin–Tate cohomology)
- **Part IV:** Arithmetic crystals (Lubin–Tate unit discs, shtukas)
- **Appendices:** Global $q$-de Rham cohomology via $\lambda$-operations; the Borger–de Smit incarnation of Kronecker's Jugendtraum


### Part I — Literature assumptions and remaining stand-ins

Of the 301 individual mathematical claims in Part I, 287 have been independently verified against the manuscript. Of these, 275 are proved from standard Lean axioms alone, and 12 depend on six explicitly recorded literature inputs.  The remaining 14 of 301 are proved for a model which is a stand-in for $E_\infty$ algebras.

Literature assumptions

| Source | Result used |
|---|---|
| [Bhatt–Scholze](https://arxiv.org/abs/1905.08229), Lemma 16.10(2) and Remark 16.16 | Existence of the small simplicial nerve of q-PD envelopes. |
| [Bhatt–Scholze](https://arxiv.org/abs/1905.08229), Remark 16.16 | Computation of q-crystalline cohomology by this nerve. |
| [Bhatt–Scholze](https://arxiv.org/abs/1905.08229), Theorem 17.2 | Canonical comparison of q-crystalline cohomology with AΩ. |
| [Bhatt–Morrow–Scholze](https://arxiv.org/abs/1602.03148), Theorem 5.7 | Almost comparison between étale and pro-étale period-sheaf cohomology. |
| [Scholze0(https://arxiv.org/abs/1205.3463), Theorem 9.3 (Huber 3.7.2) | Proper algebraic-to-rigid-analytic étale comparison. |
| [SGA 4](https://grothendiecksga.com/read/sga4/en/), XVI, Theorem 4.1 | Proper Artin comparison between étale and classical cohomology. |

All twelve conditional claims occur in §I.3.5.3. From these inputs, we construct the specified comparison $\beta_{Y,p}$, prove its naturality, and establish the non-descent obstruction using the Gaussian double cover at p=3.

Remaining stand-ins

All fourteen outstanding claims concern $E_\infty$-algebra structures. We use the Richter–Sagave model of commutative ℐ-chain algebras and, in several constructions, algebras over the Barratt–Eccles operad.

We have constructed the target ∞-category $CAlg(D(R))$ in Lean. The remaining work includes transporting these concrete models, their limits and comparison maps into that category with the required higher coherences.

- 12 clauses have proofs in the concrete models.
- 1 clause remains open even in the model, concerning global multiplicative comparison in I.3.2.1.4.
- 1 clause is partly stated, concerning multiplicativity of the period comparison in I.3.5.3.1.

None of these fourteen is counted among the 287 verified claims.


## Building the formalization

Use Git, Bash, Python 3 and Lean via elan. The Lean version is pinned in [lean-toolchain](lean-toolchain). Run these commands from the repository root.

```sh
bash scripts/prepare-tauceti.sh
lake build Masullo Challenge Main
python3 scripts/check-targets.py
```

The first command reconstructs the pinned Tau Ceti dependency using the supplied patch and verifies its Git tree. The final command checks the four audited targets. For additional proofs and open statements, see the [individual comparisons](docs/Complete/PRIORITIES.md#individual-statements-in-parts-i-and-ii). See [SOURCE_REVISION](SOURCE_REVISION) and [LEAN_SOURCE_SHA256](LEAN_SOURCE_SHA256) for the source revision and file hashes.

## Building the paper

Run these commands from the repository root. The rebuilt PDF goes into `build/paper/`.

```bash
mkdir -p build/paper
latexmk -pdf -outdir=build/paper -usepretex='\def\bmmax{0}\def\hmmax{0}' paper/Arithmetic-Deformations-Complete.tex
```

The build command limits the math alphabets reserved by the `bm` package. This avoids a font allocation error with pdfLaTeX on TeX Live 2025. The TeX source contains its preamble inline. The separate `packages.tex` is included as supplied. Page references in the guide follow the supplied PDF. Local builds can differ slightly in layout.

## Manuscript and dependencies

The manuscript files in `paper/` remain separate from the licensing of the Lean code and its dependencies. See the [upstream Tau Ceti license](vendor/LICENSE-TauCeti).
