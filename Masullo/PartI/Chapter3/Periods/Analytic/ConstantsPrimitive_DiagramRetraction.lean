module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_LinearSections

/-!
# Computing without the middle décalage functor

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Forgetting to the small diagram of derived presheaf sections, returning
to the original indexing category and sheafifying recovers the input.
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

local instance moduleSheavesGrothendieck :
    IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J _

local notation "M" => (ModuleCat A : Type 2)
local notation "S" => Sheaf J M

/-- The part of the décalage construction before applying η. -/
@[expose] def toSmall : DerivedCategory S ⥤ DerivedCategory (AsSmall.{1} Bᵒᵖ ⥤ M) :=
  let i := (Functor.whiskeringLeft (AsSmall.{1} Bᵒᵖ) Bᵒᵖ M).obj AsSmall.down
  totalRightDerived (sheafToPresheaf J M) ⋙ i.mapDerivedCategory

/-- The part after applying η. -/
@[expose] def fromSmall : DerivedCategory (AsSmall.{1} Bᵒᵖ ⥤ M) ⥤ DerivedCategory S :=
  let r := (Functor.whiskeringLeft Bᵒᵖ (AsSmall.{1} Bᵒᵖ) M).obj AsSmall.up
  r.mapDerivedCategory ⋙ (presheafToSheaf J M).mapDerivedCategory

private def forget_retract :
    totalRightDerived (sheafToPresheaf J M) ⋙
      (presheafToSheaf J M).mapDerivedCategory ≅ 𝟭 _ := by
  let W := HomotopyCategory.quasiIso S (.up ℤ)
  let H := 𝟭 S
  have := Functor.isRightDerivedFunctor_of_inverts W H.mapDerivedCategory
    H.mapDerivedCategoryFactorsh
  exact totalRightDerivedMapDerivedCategoryIsoOfIso _ _ H
    (asIso (sheafificationAdjunction J M).counit) ≪≫
    Functor.rightDerivedUnique (totalRightDerived H) H.mapDerivedCategory
      ((homotopyMap H).totalRightDerivedUnit Qh W)
      H.mapDerivedCategoryFactorsh.inv W ≪≫ Functor.mapDerivedCategoryIdIso S

/-- Removing the middle operation gives an isomorphism to the identity. -/
def retractIso : toSmall J A ⋙ fromSmall J A ≅ 𝟭 _ := by
  let i := (Functor.whiskeringLeft (AsSmall.{1} Bᵒᵖ) Bᵒᵖ M).obj AsSmall.down
  let r := (Functor.whiskeringLeft Bᵒᵖ (AsSmall.{1} Bᵒᵖ) M).obj AsSmall.up
  let e : i.mapDerivedCategory ⋙ r.mapDerivedCategory ≅ 𝟭 _ :=
    Functor.mapDerivedCategoryCompIso i r ≪≫ Functor.mapDerivedCategoryIdIso _
  exact Functor.isoWhiskerLeft (totalRightDerived (sheafToPresheaf J M))
    (Functor.isoWhiskerRight e (presheafToSheaf J M).mapDerivedCategory) ≪≫ forget_retract J A

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Power
