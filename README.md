# Arithmetic Deformations of Crystalline Cohomology

This repository contains Alessandro Maria Masullo’s *Arithmetic Deformations of Crystalline Cohomology* (revised 13 December 2026) and a partial Lean 4 formalization.

- **[Formalization status tracker](https://mccorvie.github.io/arithmetic-deformations-masullo/status/)**: progress by chapter and section, with dependencies and Lean statistics.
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
