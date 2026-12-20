module

public import Masullo.Foundations.ChartSite.Basic
public import Masullo.Foundations.ChartSite.Topology
public import Masullo.Foundations.ChartSite.RingSheaf
public import Masullo.Foundations.ChartSite.Zariski
public import Masullo.Foundations.ChartSite.Cohomology
public import Masullo.Foundations.ChartSite.Comparison
public import Masullo.Foundations.ChartSite.NaturalComparison

/-!
# The site of étale charts over a diagram of rings

Shared form of the sites of Complete, Part I and Part II, Chapter 2 (for Part II see
Definition II.2.1.1.1, p. 158, Lemma II.2.1.2.1 and Proposition II.2.1.2.2, p. 159). The input is a
diagram of `A`-algebras `D : I ⥤ CommAlgCat A` on an index category `I`; an object of the site is an
affine étale map `W → Spec (D i)`. Only Mathlib is imported.

This module only re-exports the submodules, all in the namespace `Masullo.Foundations.ChartSite`:

* `Basic`: the schemes `T_i = Spec (D i)`, the category `EtaleChart D`, the rings `Γ(W, O_W)`;
* `Topology`: the étale topology with fixed index and étale descent;
* `RingSheaf`: the structure sheaf, the action of `A`, essential smallness;
* `Zariski`: the Zariski version of the site;
* `Cohomology`: derived sections, `siteCohomology`, and for the index category `(C × Δ) × ℕ+ᵒᵈ` the
  Čech–Alexander diagram `cechDiagram`;
* `Comparison`: quasi-coherent cohomology in the étale and Zariski topologies;
* `NaturalComparison`: the natural comparison with the derived limit over `C`.

To instantiate it, supply `D`; from `Cohomology` on also `EssentiallySmall I` (or
`EssentiallySmall C`), and for `comparison_natural` a proof of `SurjectivePrecision D`.

Five theorems are open: `sections_over_charts`, `exists_zariskiModel`,
`zariski_hypercohomology_iso`, `presentationRestriction_of_iso` and `comparison_natural`.
-/
