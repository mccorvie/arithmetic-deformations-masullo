module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Diagram
public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Colimit
public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Divisor
public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Fibre
public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison
public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Charts
public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Spectral
public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Example
public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Witnesses
import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate_Imports

/-!
# The Hodge–Tate comparison before completion

Complete, Part II, §II.3.1, pp. 173–176 and §II.3.2, pp. 176–178.

The base is the unified one of Part II, Chapter 1: normalized global prisms with divisors of all
orders (`ADIV.AllOrders.Prism`, `ADIV.AllOrders.Normalized`), the uncompleted Adams algebras `F`,
`F⁺` (`ADIV.AllOrders.adams` with the choice `.primePower` or `.all`) and the ideals `G_r`
(`ADIV.AllOrders.Normalized.factorialLevel`). No completeness along `I` is assumed anywhere in
this module.

This module only re-exports the submodules of
`Masullo/PartII/Chapter3/Prismatic/UncompletedHodgeTate/`, all in the namespace
`Masullo.PartII.Chapter3.UncompletedHodgeTate`:

* `Diagram`, `Colimit`: the smooth `A₀`-algebras `R` with their generating sets `V`, the
  presentations and the cosimplicial algebras `D^•_{U,V}` of (II.1.6.1.1), their colimit
  `C_{H_A}` over the generating sets, and the normalized cochains;
* `Divisor`: the coefficient ring `D = (A/J_p) ⊗ ℤ_(p)` and `E_n = (A/J_n) ⊗ ℚ` of (II.3.1.1.1)
  and (II.3.2.1.1), the Adams residue `σ`, the base change `R_D`, its de Rham complex, and the
  conormal line `L` with its twists `L^{⊗(−i)}`;
* `Fibre`: the complex `C_D = M ⊗ᴸ_A D` of (II.3.1.1.2), the classes of cocycles modulo `t`, the
  Bockstein `β_t` of (II.3.1.1.3), and `RespectsClasses`, the rules (II.3.1.1.3)–(II.3.1.1.4)
  which pin the comparison on functions, products and differentials;
* `Comparison`: Lemma II.3.1.2.1 (`bockstein_inverted`), Theorem II.3.1.3.1 (`hodgeTate`,
  `hodgeTate_decalage`) and Proposition II.3.2.1.1 (`rational_hodgeTate`, `rational_decalage`);
* `Charts`, `Spectral`: the chart algebras of the small affine étale site, the hypersheaf
  `𝒞_{H_A,D}`, and Proposition II.3.1.3.2 (`hodgeTate_spectralSequence`, with
  `cohomologySheaf_twistedForms` for (II.3.1.3.4) and `hodgeTate_spectralSequence_natural` for
  the naturality on smooth finite-type schemes, where `geometricMaps` fixes the pullbacks). These
  are stated at a prime, for `F`; the `_choice` versions, for `F` or `F⁺`, are generalizations;
* `Example`: Example II.3.2.1.2, the comparison of the Part I envelopes with `F` and `F⁺`
  (`envelope_bridge`), and the torus calculation at `n = 6` which separates `F` from `F⁺`;
* `Witnesses`: joint non-vacuity of the standing hypotheses, on the integral prism and, with
  nonzero coefficient rings, on the cyclotomic one (`joint`, `witnessEta`, `witnessClasses`).

Deviation (universes): everything is stated in universe `0`. The décalage, the Bockstein and the
derived base change of Part I (`Masullo.ADII.Hab.decalageCycles`, `IsLEta`,
`derivedBaseChange`), which the comparison theorems use, are available only for
`DerivedCategory (ModuleCat.{0} _)`.

Deviation (generality): the coefficient ring is the localization of `A/J_n` at an arbitrary
multiplicative set `M` (`Coeff n M`), with the printed rings recovered by
`primeDenominators`/`rationalDenominators` and `primeCoeff_tensor`/`rationalCoeff_tensor`. On
p. 173 `D` may be localized further; on p. 176 the paper inverts specifically the other
denominators `d_m`, `m ≠ n`, in `E_n`. Any further flat localization of the rational comparison
follows from it by base change. Statements of nonvanishing need in addition that the coefficient
ring is nonzero, and assume it (`torus_six_all`, `torus_six_differ`).
-/
