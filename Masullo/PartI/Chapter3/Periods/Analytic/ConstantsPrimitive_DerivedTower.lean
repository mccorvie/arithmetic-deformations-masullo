module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_FirstProjection
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Transpose
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Limit

/-!
# Reduced cohomology of the limit of sections

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The functor on bounded below complexes of sheaf towers is homological
and takes values in modules killed by p.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open ConstantsArrow TiltedCech Masullo.ADIV.PrimeComparison.FiniteFixed

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] enoughModuleTowers
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C : Type 2} [Category.{1} C] [Abelian C] [EnoughInjectives (ℕᵒᵖ ⥤ C)]
    {R : Type 1} [CommRing R] (G : C ⥤ ModuleCat.{1} R) [G.Additive]
    (q : ℕ) (i : ℤ)

local notation "T" => (ℕᵒᵖ ⥤ C)
local notation "I" => Plus.singleFunctor (ℕᵒᵖ ⥤ C) 0
local notation "H" => homologyFunctor (ModuleCat R : Type 2) i


/-- Apply the same derived functors as in the definition of the constants
comparison to complexes of towers. -/
@[expose] def towerLimit :
    DerivedCategory.Plus T ⥤ DerivedCategory (ModuleCat.{1} R) :=
  (levelwise G).rightDerivedFunctorPlus ⋙ RlimModules R ⋙ Plus.ι

/-- Cohomology after reduction of the derived limit of sections. -/
@[expose] def reducedSections :
    DerivedCategory.Plus T ⥤ ModuleCat.{1} R :=
  towerLimit G ⋙ derivedReduction q ⋙ H

theorem reducedSections_homological : (reducedSections G q i).IsHomological := by
  let : (lim : (ℕᵒᵖ ⥤ ModuleCat.{1} R) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  have := reduced_homological q (H)
  unfold reducedSections towerLimit RlimModules
  infer_instance

theorem reducedSections_killed (X : DerivedCategory.Plus T) :
    q • 𝟙 ((reducedSections G q i).obj X) = 0 := by
  have h := congrArg (H).map (annihilate_reduction q ((towerLimit G).obj X))
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero] at h
  exact h

theorem towerLimit_map {X Y : T} (f : X ⟶ Y) :
    (towerLimit G).map ((I).map f) =
      Plus.ι.map ((RlimModules R).map ((derivedSections (levelwise G)).map f)) := rfl

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
