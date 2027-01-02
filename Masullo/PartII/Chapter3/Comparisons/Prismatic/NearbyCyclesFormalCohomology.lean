module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalComparison
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalSheaf
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalArc

/-!
# The formal étale cohomology sheaves of the fixed points

Complete II.3.8.4.1, pp. 211–212. The specified affine comparison
identifies these sheaves with those obtained from the cohomology of
the punctured completions. The latter are also computed by derived arc
sections of finite constants. No descent property of the fixed points
on the arc site is used here.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open NearbyLaurent NearbyCoverage NearbyRoof NearbyIntegral
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation Masullo.ADIV.Interpolation.NearbyCycles
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open FiniteFixed CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard

universe u

open ArcTopology
local notation "H" => DerivedCategory.homologyFunctor

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}
    (X : PadicFormalTarget P) (o : P.obj.prism.Orientation)

local notation:max "K" r:arg => Functor.obj Q (fixedPresheaf P X r)
local notation:max "C₀" r:arg => modelCoefficients X ((Subtype.val p) ^ (PNat.val r))
local notation:max "B" r:arg => Functor.obj (arcSections X) (C₀ r)
local notation:max "T" n:arg => chartCohomology X o n

/-- Paper: Complete II.3.8.4.1, p. 211. The comparison on cohomology
presheaves includes the action of every map of formal charts. -/
@[expose] def fixedChartCohomology (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ+) (n : ℤ) :
    (T n).obj (K r) ≅ etaleValues X o r.val ⋙ H _ n :=
  (Functor.isoWhiskerLeft (etaleCharts X o ⋙ formalModel X).op
    (presheafValuesCohomology P X r n)).symm ≪≫
      Functor.isoWhiskerRight (formalComparisonNat X o hp r) (H _ n)

/-- On affine charts this is computed by the original roof, after commuting
cohomology with evaluation. -/
theorem fixedChartCohomology_app (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ+) (n : ℤ)
    (V : EtaleLaurentChart X o) :
    (fixedChartCohomology X o hp r n).hom.app (op V) =
      (valueCohomologyIso (evalAt P X (affineModel V.chart.toTarget))
        (fixedPresheaf P X r) n).inv ≫ (H _ n).map (comparison V hp r).hom := by
  rfl

/-- The arc sections here are those of the constants, on the entire
site of models over the target. -/
@[expose] def fixedArcCohomology (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ+) (n : ℤ) :
    (T n).obj (K r) ≅ (T n).obj (B r) :=
  fixedChartCohomology X o hp r n ≪≫ (arcChartCohomology X r.val n o).symm

/-- Paper: Complete II.3.8.4.1, p. 211. On the entire formal étale site
the cohomology sheaves of the fixed points are the associated sheaves
of the small étale cohomology of punctured completions. -/
@[expose] def fixedEtaleSheafIso (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ+) (n : ℤ)
    (hs : SmoothPadic P X) :
    (H _ n).obj (fixedAt P X hs r o) ≅
      (chartSheaf X o hs).obj (etaleValues X o r.val ⋙ H _ n) :=
  ((chartSheafIso X o hs n).app (K r)).symm ≪≫
    (chartSheaf X o hs).mapIso (fixedChartCohomology X o hp r n)

/-- Paper: Complete II.3.8.4.1, p. 211. An unconditional identification
on the formal étale site with the cohomology of derived arc sections
of the constants followed by formal sheafification. -/
@[expose] def fixedArcSheafIso (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ+) (n : ℤ)
    (hs : SmoothPadic P X) :
    (H _ n).obj (fixedAt P X hs r o) ≅
      (H _ n).obj ((formalSheaf X).mapDerivedCategory.obj (B r)) :=
  ((chartSheafIso X o hs n).app (K r)).symm ≪≫
    (chartSheaf X o hs).mapIso (fixedArcCohomology X o hp r n) ≪≫
      (chartSheafIso X o hs n).app (B r)

end Masullo.Foundations.PrismaticSite.NearbyAssembly
