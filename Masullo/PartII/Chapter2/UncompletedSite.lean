module

public import Masullo.PartII.Chapter2.UncompletedSite.Substitution
public import Masullo.PartII.Chapter2.UncompletedSite.Charts
public import Masullo.PartII.Chapter2.UncompletedSite.Topology
public import Masullo.PartII.Chapter2.UncompletedSite.RingSheaf
public import Masullo.PartII.Chapter2.UncompletedSite.Cohomology
public import Masullo.PartII.Chapter2.UncompletedSite.Zariski
public import Masullo.PartII.Chapter2.UncompletedSite.Comparison
public import Masullo.PartII.Chapter2.UncompletedSite.Tower
public import Masullo.PartII.Chapter2.UncompletedSite.NaturalComparison
public import Masullo.PartII.Chapter2.UncompletedSite.Audit

/-!
# The global prismatic site without completion along `I`

Complete, Part II, §II.2.1.1–II.2.1.2, pp. 158–159, and Lemma II.2.2.3.1, p. 163.

The base is the one of Part II, Chapter 1: normalized global prisms with divisors of all orders
(`ADIV.AllOrders.Prism`, `ADIV.AllOrders.Normalized`), the uncompleted Adams algebras `F`, `F⁺`
(`ADIV.AllOrders.adams`, with the choice `.primePower` or `.all`) and the ideals `G_r`
(`ADIV.AllOrders.Normalized.factorialLevel`) of Definitions II.1.2.1.1–2, II.1.3.1.1 and
II.1.4.1.1.

This module only re-exports the submodules of `Masullo/PartII/Chapter2/UncompletedSite/`, all
except `Substitution` in the namespace `Masullo.PartII.Chapter2`:

* `Substitution`: substitution of variables on the Adams algebras and the ideals `G_r`, in the
  namespace `Masullo.ADIV.AllOrders` of the base;
* `Charts`, `Topology`, `RingSheaf`: the charts `(U, V)`, the rings `B^a_{U,V,r}`, the site of
  étale charts `(i, W)` with its topology and structure sheaf (Definition II.2.1.1.1);
* `Cohomology`, `NaturalComparison`: `siteCohomology_iso_derivedLimit` and the natural
  comparison `comparison_natural` with the derived limit over the presentations `(U, V)`
  (Lemma II.2.1.2.1);
* `Zariski`, `Comparison`: `zariski_hypercohomology_iso` (Proposition II.2.1.2.2): one may use the
  Zariski topology on the `T_i`;
* `Tower`: `finiteProjective_equivalence`, `limitModule_finiteProjective`,
  `boundedGenerators_of_nil` (Lemma II.2.2.3.1) and the presentation towers;
* `Audit`: joint non-vacuity witnesses (`nilWitness`, `jointWitness`).

The site, its cohomology and the comparisons are instances of the generic site of étale charts
`Masullo.Foundations.ChartSite`, applied to the diagram of rings `levelFunctor f N k`. The prism
enters only through `Substitution`, the charts and rings in `Charts`, and `Tower`.

Deviation (generality): `Chart`, `EtaleChart` and `siteCohomology` are defined for an arbitrary
morphism `f : X ⟶ Spec (A/I)`; the paper works with `X` smooth over `A₀ = A/I`. The smooth
specialization is the form used by the theorems (`[Smooth f]` on every comparison). For
non-smooth `f` the definitions are not claimed to be the paper's objects; e.g. at
`Spec 𝔽₂` over `ℤ` with `I = 0` the rational first jet vanishes and the first level is zero.

The rings `B^a_{U,V,r} = F^a_{U,V}/G_r` of Definitions II.1.3.1.1, II.1.4.1.1 and II.1.6.1.1 are
built from the uncompleted Adams algebras, since `A` need not be `I`-complete.
-/
