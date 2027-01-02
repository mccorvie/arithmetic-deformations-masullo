module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_DiagramRetraction

/-!
# Degree bounds for the two reindexing operations

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The first functor is left t-exact, and the second is exact. We also
record the scalar linearity of the second one.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Power

open CategoryTheory CategoryTheory.Limits DerivedCategory
open Stacks.DerivedFunctor
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

open Stacks.Cohomology.SiteCohomologyPresheaf

variable {B : Type 1} [Category.{0} B] (J : GrothendieckTopology B)
    (A : Type 1) [CommRing A]

local instance diagramModuleSheavesGrothendieck :
    IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J _

local notation "M" => (ModuleCat A : Type 2)
local notation "S" => Sheaf J M

theorem toSmall_lower (X : DerivedCategory S) (b : ℤ) [X.IsGE b] :
    ((toSmall J A).obj X).IsGE b := by
  have := derived_lower_bound (sheafToPresheaf J M) X b
  exact map_lower_bound ((Functor.whiskeringLeft (AsSmall.{1} Bᵒᵖ) Bᵒᵖ M).obj
    AsSmall.down) _ b

theorem fromSmall_lower (X : DerivedCategory (AsSmall.{1} Bᵒᵖ ⥤ M))
    (b : ℤ) [X.IsGE b] : ((fromSmall J A).obj X).IsGE b := by
  let r := (Functor.whiskeringLeft Bᵒᵖ (AsSmall.{1} Bᵒᵖ) M).obj AsSmall.up
  have := map_lower_bound r X b
  exact map_lower_bound (presheafToSheaf J M) (r.mapDerivedCategory.obj X) b

theorem fromSmall_linear : (fromSmall J A).Linear A := by
  let r := (Functor.whiskeringLeft Bᵒᵖ (AsSmall.{1} Bᵒᵖ) M).obj AsSmall.up
  have : r.Linear A := by
    rw [Functor.linear_iff]
    intro X a
    rfl
  have := sheafification_linear (A := A) J
  change (r.mapDerivedCategory ⋙ (presheafToSheaf J M).mapDerivedCategory).Linear A
  infer_instance

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Power
