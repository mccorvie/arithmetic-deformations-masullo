module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ConstantUnit
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaFiniteComparison_Sheaves
public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleConstantsAcyclicity
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Acyclic

/-!
# Direct image acyclicity after restriction to abelian sheaves

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The module forgetful functor is exact and preserves injectives
when the coefficient ring is flat over the integers. Acyclicity of
the group direct image then implies module direct image acyclicity.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory.Plus ConstantsArrow ProEtale
attribute [local instance] HasDerivedCategory.standard enoughModuleTowers
attribute [local instance] enoughSheaves ConstantsArrow.enoughTowers levelLex levelRex
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso



variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
    {R : Type 1} [CommRing R]

local notation "J" => constantSheaf (EtaleSite S) (ModuleCat R : Type 2)
local notation "L" => constantSheaf (ProEtaleSite S) (ModuleCat R : Type 2)
local notation "P" => directImage S R
local notation "adj" => constantSheafAdj (EtaleSite S) (ModuleCat R : Type 2)
  (terminalIsTerminal (C := C))
local notation "adp" => constantSheafAdj (ProEtaleSite S) (ModuleCat R : Type 2)
  (terminal_image S)


open Masullo.Complete.BettiLattices.ProperBetaBMS57.FiniteStage

local notation "Ab" => (AddCommGrpCat : Type 2)
local notation "Ur" => forget₂ (ModuleCat R : Type 2) Ab
local notation "V" => sheafCompose (EtaleSite S) Ur
local notation "W" => sheafCompose (ProEtaleSite S) Ur
local notation "Z" => pushforward S
local notation "J₀" => EtaleSite S
local notation "J₁" => ProEtaleSite S
local notation "T₀" => terminalIsTerminal (C := C)
local notation "T₁" => terminal_image S


open Stacks.Cohomology Stacks.Cohomology.ModuleSheaf


theorem module_acyclic [Module.Flat ℤ R] (N : Sheaf J₁ (ModuleCat R : Type 2))
    (h : (Z).rightAcyclic ((W).obj N)) : (P).rightAcyclic N := by
  have := forget_preservesInjectiveObjects J₁ R
  have := preservesFiniteLimits_sheafCompose_forget₂.{1} J₁ R
  have := preservesFiniteColimits_sheafCompose_forget₂.{1} J₁ R
  have : (V).Additive := ⟨by intros; rfl⟩
  refine (P).le_rightAcyclic (fun N' => (Z).rightAcyclic ((W).obj N'))
    (fun N' => ⟨Injective.under N', ?_, Injective.ι N', inferInstance⟩)
    (fun T hT h₁ h₂ => ?_) N h
  · exact (Z).rightAcyclic_of_injective ((W).obj _)
  · obtain ⟨h₃,hm⟩ := ((Z).rightAcyclic_and_shortExact_map_of_shortExact (T.map W)
      (hT.map_of_exact W)).2.1 h₁ h₂
    exact ⟨h₃, CategoryTheory.ShortExact.reflects_shortExact_of_faithful V hm⟩

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
