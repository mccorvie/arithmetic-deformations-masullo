module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_BoundaryEstimate
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Shift
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_FixedSections
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_BoundaryGroups

/-!
# Cohomology of the inverse limit before reduction

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Take cohomology directly after the derived limit. Include the shift
and constant-tower identifications for the length-one calculation.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open ConstantsArrow TiltedCech Masullo.ADIV.PrimeComparison.FiniteFixed

attribute [local instance] HasDerivedCategory.standard enoughModuleTowers
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C : Type 2} [Category.{1} C] [Abelian C] [EnoughInjectives (ℕᵒᵖ ⥤ C)]
    {R : Type 1} [CommRing R] (G : C ⥤ ModuleCat.{1} R) [G.Additive]

local notation "T" => (ℕᵒᵖ ⥤ C)
local notation "I" => Plus.singleFunctor (ℕᵒᵖ ⥤ C) 0
local notation "H(" i ")" => homologyFunctor (ModuleCat R : Type 2) i
local notation "limR" => (lim : (ℕᵒᵖ ⥤ (ModuleCat R : Type 2)) ⥤ (ModuleCat R : Type 2))


/-- Integral cohomology in degree i. -/
@[expose] def towerGroups (i : ℤ) : DerivedCategory.Plus T ⥤ ModuleCat.{1} R :=
  towerLimit G ⋙ H(i)

theorem towerGroups_homological (i : ℤ) : (towerGroups G i).IsHomological := by
  let : (limR).Additive := Functor.additive_of_preserves_binary_products _
  unfold towerGroups towerLimit RlimModules
  infer_instance

/-- Shift identification used to define the connecting maps. -/
def towerGroupsShift (i : ℤ) :
    shiftFunctor (DerivedCategory.Plus T) (1 : ℤ) ⋙ towerGroups G i ≅
      towerGroups G (i+1) := by
  let : (limR).Additive := Functor.additive_of_preserves_binary_products _
  let F := (levelwise G).rightDerivedFunctorPlus ⋙ (limR).rightDerivedFunctorPlus ⋙ Plus.ι
  exact Functor.isoWhiskerRight (F.commShiftIso (1 : ℤ)) H(i) ≪≫
    Functor.isoWhiskerLeft F ((H(0)).shiftIso 1 i (i+1) (add_comm _ _))

theorem towerGroups_transition [(levelwise G).PreservesInjectiveObjects] (i : ℤ) (X : T) :
    IsIso ((I ⋙ towerGroups G i).map (transition X)) := by
  have := towerLimit_transition G X
  exact (H(i)).map_isIso ((towerLimit G).map ((I).map (transition X)))

/-- Specialization to a constant tower agrees with ordinary cohomology. -/
def towerGroups_fixed [EnoughInjectives C] (i : ℤ) (X : C) :
    (I ⋙ towerGroups G i).obj ((Functor.const ℕᵒᵖ).obj X) ≅
      (ordinaryGroups G i).obj X :=
  (Plus.ι ⋙ H(i)).mapIso (fixedSections G X).symm

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
