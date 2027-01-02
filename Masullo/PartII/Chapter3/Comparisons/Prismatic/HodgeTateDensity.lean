module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateDensity_Restriction
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateSheafification

/-!
# From induced charts to the formal étale site

Paper: Complete Theorem II.3.8.3.1, pp. 209–210. Under precisely the two density tests the named comparison on the induced charts extends uniquely to an isomorphism on the full site.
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

variable [Functor.IsCoverDense (adamsCharts p N f) (JEt (adamsOver p N f))]
  [Functor.IsLocallyFull (adamsCharts p N f) (JEt (adamsOver p N f))]

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The sheaf isomorphism
is forced by its formula on induced charts once the geometric tests hold. -/
theorem adamsForms_unique :
    ∃! z : twistedOmega (Y) j 0 ≅ adamsCohomologySheaf p N f j,
      Functor.whiskerLeft (Z).op z.hom.hom = formsToCohomologySheaf p N f j := by
  have h := adamsToCohomologySheaf_transpose p N f j
  refine dense_classes (Z) (adamsToCohomologySheaf p N f j) ?_ (chartHodgeTate p N f j)
  rw [h]
  infer_instance

/-- The unique extension in degree j. -/
def adamsForms : twistedOmega (Y) j 0 ≅ adamsCohomologySheaf p N f j :=
  (adamsForms_unique p N f j).exists.choose

theorem adamsForms_restrict :
    Functor.whiskerLeft (Z).op (adamsForms p N f j).hom.hom = formsToCohomologySheaf p N f j :=
  (adamsForms_unique p N f j).exists.choose_spec

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. On each induced chart,
evaluation of the full sheaf comparison is given by the affine
Hodge–Tate class map, for every choice of presentations. -/
theorem adamsForms_formula
    (M : (U : X.AffineEtaleᵒᵖ) → Presentation N p ((chartRings f).obj U)) (U : X.AffineEtaleᵒᵖ) :
    (adamsTwistedFormsIso p N f j).hom.app U ≫ (adamsForms p N f j).hom.hom.app ((Z).op.obj U) =
      (ModuleCat.uliftFunctor.{u + 1, u} C).map ((M U).iso j).hom ≫
        (chartClasses p N f (U := U.unop) (M U) j).inv ≫
          (adamsToCohomologySheaf p N f j).app ((Z).op.obj U) := by
  have h := formsToCohomologySheaf_formula p N f j M U
  rw [← adamsForms_restrict] at h
  exact h

end Masullo.ADIV.PrimeComparison.HodgeTateChart
