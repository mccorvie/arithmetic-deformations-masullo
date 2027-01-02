module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_DerivedFive
import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow
import StacksFrontier.Algebra.Homology.DerivedCategory.ExactIdentityComparison
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedPlusExactSquare

/-!
# The comparison isomorphism of derived cohomological functors

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Direct image preserves injectives. The derived functor of a
composite and the exact change of coefficients give one choice
of comparison in every degree.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Pretriangulated ConstantsArrow DerivedCategory.Plus
open Stacks.DerivedIndexing
attribute [local instance] HasDerivedCategory.standard Functor.commShiftRightDerivedFunctorPlus
  Functor.isTriangulated_rightDerivedFunctorPlus
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C D : Type 2} [Category.{1} C] [Category.{1} D] [Abelian C] [Abelian D]
    [EnoughInjectives C] [EnoughInjectives D] (P : D ⥤ C) [P.Additive]
local notation "I(" C ")" => DerivedCategory.Plus.singleFunctor C 0

variable {R S : Type 1} [CommRing R] [CommRing S] (f : R →+* S)
    (G : C ⥤ ModuleCat.{1} R) [G.Additive] (H : D ⥤ ModuleCat.{1} S) [H.Additive]

local notation "MR" => (ModuleCat R : Type 2)
local notation "MS" => (ModuleCat S : Type 2)
local notation "L" => (ModuleCat.extendScalars f : MR ⥤ MS)
local notation "W" => (ModuleCat.restrictScalars f : MS ⥤ MR)

private def derived_identity :
    (𝟭 D).mapDerivedCategoryPlus ≅ 𝟭 (DerivedCategory.Plus D) :=
  (Functor.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus (𝟭 D)).symm ≪≫
    Functor.rightDerivedFunctorPlusIdIsoOf _ (Iso.refl _)

/-- Comparison of the two ways of taking sections. -/
def sectionsComparison [P.PreservesInjectiveObjects] (e : P ⋙ G ≅ H ⋙ W) :
    P.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus ≅
      H.rightDerivedFunctorPlus ⋙ (W).mapDerivedCategoryPlus := by
  let e' := e.symm ≪≫ (Functor.leftUnitor (P ⋙ G)).symm
  have h : ∀ I : D, Injective I → (P ⋙ G).rightAcyclic ((𝟭 D).obj I) :=
    fun I _ => (P ⋙ G).rightAcyclic_of_injective I
  exact (Functor.rightDerivedFunctorPlusCompIso P G).symm ≪≫
    (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (derived_identity (D := D)).symm (P ⋙ G).rightDerivedFunctorPlus ≪≫
    (Functor.rightDerivedFunctorPlusExactSquareIso e' h).symm

/-- Existence of the comparison isomorphism used to test the
annihilator criterion on sheaves. -/
def groupsComparison [P.PreservesInjectiveObjects] (e : P ⋙ G ≅ H ⋙ W) (i : ℤ) :
    P.rightDerivedFunctorPlus ⋙ groups G i ≅ groups H i ⋙ W :=
  Functor.isoWhiskerRight (sectionsComparison P f G H e)
      (ι ⋙ DerivedCategory.homologyFunctor MR i) ≪≫
    Functor.isoWhiskerLeft (H.rightDerivedFunctorPlus ⋙ ι)
      ((W).mapDerivedCategoryHomologyIso i)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
