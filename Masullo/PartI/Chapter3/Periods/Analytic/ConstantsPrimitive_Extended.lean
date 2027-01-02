module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Shift

/-!
# Reduction followed by flat extension

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Exactness and annihilation also hold for the extension of the
reduced cohomology groups.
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
    {S : Type 1} [CommRing S] (f : R →+* S)
    (q : ℕ) (i : ℤ)

local notation "T" => (ℕᵒᵖ ⥤ C)
local notation "I" => Plus.singleFunctor (ℕᵒᵖ ⥤ C) 0
local notation "H" => homologyFunctor (ModuleCat R : Type 2) i


local notation "J" => reducedSections G q i


/-- Ordinary extension of scalars on reduced cohomology. -/
@[expose] def extendedSectionsH :
    DerivedCategory.Plus T ⥤ ModuleCat.{1} S :=
  J ⋙ ModuleCat.extendScalars.{1,1,1} f

theorem extendedSectionsH_homological (hf : f.Flat) :
    (extendedSectionsH G f q i).IsHomological := by
  let E := ModuleCat.extendScalars.{1,1,1} f
  have : E.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).isLeftAdjoint
  have : E.Additive := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).left_adjoint_additive
  have : PreservesFiniteLimits E := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  have := reducedSections_homological G q i
  change (J ⋙ E).IsHomological
  exact { exact := fun t ht => ((J).map_distinguished_exact t ht).map E }

theorem extendedSectionsH_killed (X : DerivedCategory.Plus T) :
    q • 𝟙 ((extendedSectionsH G f q i).obj X) = 0 := by
  let E := ModuleCat.extendScalars.{1,1,1} f
  have : E.Additive := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).left_adjoint_additive
  have hn := congrArg E.map (reducedSections_killed G q i X)
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero] at hn
  exact hn

theorem extendedSectionsH_transition [(levelwise G).PreservesInjectiveObjects] (X : T) :
    IsIso ((I ⋙ extendedSectionsH G f q i).map (transition X)) := by
  have := reducedSections_transition G q i X
  exact (ModuleCat.extendScalars.{1,1,1} f).map_isIso
    ((I ⋙ reducedSections G q i).map (transition X))

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
