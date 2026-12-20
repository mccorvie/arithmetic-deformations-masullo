module

public import Masullo.PartIII.Chapter4.SplitFramedComplex.PathMap
public import Masullo.PartIII.Chapter4.SplitFramedComplex.PathHelpers
public import Masullo.PartIII.Chapter4.SplitFramedComplex.GradedReduction
public import Masullo.PartIII.Chapter4.SplitFramedComplex.SimultaneousCompletion
public import Masullo.PartIII.Chapter4.SplitFramedComplex.Obstruction
public import Masullo.PartIII.Chapter4.SplitFramedComplex.Witnesses

/-! Complete, Part III, Chapter 4, §III.4.6 ("The framed complex at split primes"), pp. 356–360.

Re-export of the layers of the section:

* `…SplitFramedComplex.PathMap` — §III.4.6.1: the moment functional, the path map `ρ^a` on
  polynomial jets and Lemma III.4.6.1.1 (`3lt:bdry`), in the polynomial form and in the full
  étale-chart form `fullJets` (with `missingH`);
* `…SplitFramedComplex.PathHelpers` — the cancellation of the division factors, the étale Taylor
  formula and the arithmetic square;
* `…SplitFramedComplex.GradedReduction` — Remark III.4.6.1.2 at every place (`reductionAtAnyPlace`,
  `gradedReductionAtAnyPlace`);
* `…SplitFramedComplex.SimultaneousCompletion` — §III.4.6.2.2 (III.4.6.2.2): the flat helper
  `supportedLimit` and the derived statement `derivedCRT`;
* `…SplitFramedComplex.Obstruction` — §III.4.6.2: the functorial pullbacks at split places, the
  first division fibre (`sourceAction`, `targetCoordinates`, `autoCont`), **Proposition
  III.4.6.2.1** (`3lt:inert`), `obstructionAtPlace` and the ramified obstruction;
* `…SplitFramedComplex.Witnesses` — the joint non-vacuity witnesses. -/
