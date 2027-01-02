module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineAssembly_Charts
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineConeUnit
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineMarkedUnit

/-!
# The unit on Laurent charts

Complete II.3.8.4.1, p. 211. Identify the specific map from the scalar
cone under the formal comparison.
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

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}
    {X : PadicFormalTarget P} {o : P.obj.prism.Orientation}

/-- Paper: Complete II.3.8.4.1, p. 211. The image of the fixed unit is
the ordinary étale constant cochain on the punctured completion. -/
theorem formalComparison_unit (V : EtaleLaurentChart X o)
    (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ+) :
    (evalAt P X (affineModel V.chart.toTarget)).mapDerivedCategory.map (fixedUnit P X r) ≫
        (evalAt P X (affineModel V.chart.toTarget)).mapDerivedCategoryFactors.hom.app _ ≫
          (comparison V hp r).hom =
      ((evalAt P X (affineModel V.chart.toTarget)).mapDerivedCategorySingleFunctor 0).hom.app
          ((modelConstant P X).obj (AddCommGrpCat.of (ZMod (p.val ^ r.val)))) ≫
        (constantConeIso (modelConstant P X ⋙ evalAt P X (affineModel V.chart.toTarget))
          (p.val ^ r.val)).inv ≫ (scalarCone (p.val ^ r.val)).inv ≫
          GenericNatural.etaleOne P.obj.prism V.chart.ring r.val := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  exact comparison_unit_of V hp r (hcone V r)
    (MarkedUnit.constantsOne_restriction P.obj.prism V.chart.ring o.ideal_eq hp.bijective r.val _)

end Masullo.Foundations.PrismaticSite.NearbyAssembly
