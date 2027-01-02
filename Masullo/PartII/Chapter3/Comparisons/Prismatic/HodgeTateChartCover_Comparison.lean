module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartCover_LocallyFull
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateDensity

/-!
# Hodge–Tate comparison on the full formal étale site

Paper: Complete Theorem II.3.8.3.1, pp. 209–210. With both density conditions proved, the comparison and its characterization require only the printed data.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Opposite
open Masullo.Foundations.PrismaticSite Prismatic HodgeTateCup
open Masullo.Foundations.PrismaticSite.HodgeTate Masullo.Foundations.PrismaticSite.ContinuousForms
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes) [Fact p.val.Prime]
  (N : Normalization G) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
  (j : ℕ)

local notation "Y" => adamsOver p N f
local notation "Z" => adamsCharts p N f
local notation "Q" => ObjectProperty.FullSubcategory.obj (completedBP p N)
local notation "C" => PrismCat.carrier Q ⧸ Prism.ideal (PrismCat.prism Q)

attribute [local instance] adamsCharts_coverDense adamsCharts_locallyFull

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The isomorphism in
all degrees between twisted continuous forms and the cohomology sheaves
on the full formal étale site of the Adams pullback. -/
def adamsHodgeTateIso : twistedOmega (Y) j 0 ≅ adamsCohomologySheaf p N f j :=
  adamsForms p N f j

theorem adamsHodgeTateIso_unique :
    ∃! z : twistedOmega (Y) j 0 ≅ adamsCohomologySheaf p N f j,
      Functor.whiskerLeft (Z).op z.hom.hom = formsToCohomologySheaf p N f j :=
  adamsForms_unique p N f j

theorem adamsHodgeTateIso_restrict :
    Functor.whiskerLeft (Z).op (adamsHodgeTateIso p N f j).hom.hom =
      formsToCohomologySheaf p N f j :=
  adamsForms_restrict p N f j

theorem adamsHodgeTateIso_formula
    (M : (U : X.AffineEtaleᵒᵖ) → Presentation N p ((chartRings f).obj U)) (U : X.AffineEtaleᵒᵖ) :
    (adamsTwistedFormsIso p N f j).hom.app U ≫ (adamsHodgeTateIso p N f j).hom.hom.app ((Z).op.obj U) =
      (ModuleCat.uliftFunctor.{u + 1, u} C).map ((M U).iso j).hom ≫
        (chartClasses p N f (U := U.unop) (M U) j).inv ≫
          (adamsToCohomologySheaf p N f j).app ((Z).op.obj U) :=
  adamsForms_formula p N f j M U

end Masullo.ADIV.PrimeComparison.HodgeTateChart
