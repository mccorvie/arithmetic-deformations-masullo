module

public import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.ModuleSheafAcyclicity
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PlainPush

/-!
# Exactness of restriction of scalars for module sheaves

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Both forgetful functors to abelian sheaves are exact. Use reflection
by the functor from modules over the smaller coefficient ring.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory.Plus ConstantsArrow ProEtale
attribute [local instance] HasDerivedCategory.standard enoughModuleTowers
attribute [local instance] enoughSheaves ConstantsArrow.enoughTowers levelLex levelRex
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso


open Stacks.Cohomology.ModuleSheaf

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
    {R A : Type 1} [CommRing R] [CommRing A] (f : R →+* A)

local notation "B" => sheafCompose J (ModuleCat.restrictScalars f :
    (ModuleCat A : Type 2) ⥤ (ModuleCat R : Type 2))
local notation "U(" S ")" => sheafCompose J (forget₂ (ModuleCat S : Type 2)
  (AddCommGrpCat : Type 2))


theorem restrict_additive : (B).Additive := ⟨by intros; rfl⟩

theorem restrict_lex : PreservesFiniteLimits B := by
  have := preservesFiniteLimits_sheafCompose_forget₂.{1} J R
  have : PreservesFiniteLimits (B ⋙ U(R)) :=
    preservesFiniteLimits_sheafCompose_forget₂.{1} J A
  exact preservesFiniteLimits_of_reflects_of_preserves _ U(R)

theorem restrict_rex : PreservesFiniteColimits B := by
  have := preservesFiniteColimits_sheafCompose_forget₂.{1} J R
  have : PreservesFiniteColimits (B ⋙ U(R)) :=
    preservesFiniteColimits_sheafCompose_forget₂.{1} J A
  exact preservesFiniteColimits_of_reflects_of_preserves _ U(R)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
