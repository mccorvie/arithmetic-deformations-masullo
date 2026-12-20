module

public import Masullo.PartI.Chapter2.CrystallineSite.Scalars
public import Masullo.PartI.Chapter2.CrystallineSite.Diagram
public import Masullo.PartI.Chapter2.CrystallineSite.Residue
public import Masullo.PartI.Chapter2.CrystallineSite.AlgebraSheaf
public import Masullo.PartI.Chapter2.CrystallineSite.Site
public import Masullo.PartI.Chapter2.CrystallineSite.Squares
public import Masullo.PartI.Chapter2.CrystallineSite.Affine
public import Masullo.PartI.Chapter2.CrystallineSite.DerivedLimit
public import Masullo.PartI.Chapter2.CrystallineSite.Cohomology
public import Masullo.PartI.Chapter2.CrystallineSite.QuasiCoherent
public import Masullo.PartI.Chapter2.CrystallineSite.Zariski
public import Masullo.PartI.Chapter2.CrystallineSite.Witnesses
public import Masullo.PartI.Chapter2.CrystallineSite.Example
public import Masullo.PartI.Chapter2.CrystallineSite.Comparison

/-!
# The `q`-crystalline site (Complete §I.2.1, pp. 54–56)

Complete Definition I.2.1.1.1, Example I.2.1.1.2 and Theorem I.2.1.2.1. The generic site of étale charts over a diagram of
rings (`Masullo.Foundations.ChartSite`) is applied to the chart rings `B^a_{U,V,r} = B^a_V / G_r B^a_V`
of Part I, as algebras over Habiro's ring `ℋ`. This module re-exports the submodules:

* `Scalars`, `Diagram`: the `ℋ`-algebra structure on the chart rings, the diagram
  `Crystals.chartAlgebras` and the surjectivity of its transitions in `r`;
* `Residue`: the augmentation `B^a_{U,V,r} → A_U` at `q = 1`;
* `Site`, `AlgebraSheaf`: the site `CrisQ X`, its topology, the sheaf of `ℋ`-algebras `O_{q,X}`;
* `Squares`: the closed subschemes `U_W` and the diagrams (I.2.1.1.2) and (I.2.1.1.4);
* `Affine`: the equivalence with the small model `Crystals.CrisAffine`, with its topology and sheaf;
* `Cohomology`, `DerivedLimit`: the two equivalences of (I.2.1.2.1);
* `Zariski`, `QuasiCoherent`: the comparison with the Zariski topology on the charts;
* `Witnesses`: non-vacuity at `Spec(ℤ)` and `Spec(ℤ[1/2])`;
* `Example`: Example I.2.1.1.2, two opens of a chart inducing the same open on the diagonal;
* `Comparison`: the comparison of Theorem I.2.1.2.1 natural in `X` and multiplicative
  (`comparison_natural_mul`), and a joint non-vacuity witness at `Spec(ℤ)` (`specZ_joint`).
-/
