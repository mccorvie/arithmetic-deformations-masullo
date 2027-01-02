module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PositiveImage
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ConstantAcyclic
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_OrdinaryAcyclic
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ConstantUnitIso

/-!
# The actual comparison on analytic constants

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
For flat coefficients over the integers, the prescribed map on
constant étale cohomology is invertible on passage to the pro-étale
site. The unit and positive-degree arguments are separate.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory.Plus ConstantsArrow ProEtale
attribute [local instance] HasDerivedCategory.standard enoughModuleTowers
attribute [local instance] enoughSheaves ConstantsArrow.enoughTowers levelLex levelRex
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso



open TauCeti AnalyticSite ProEtaleAcyclicity

variable (X : AdicSpace.{0}) (R : Type 1) [CommRing R] [Module.Flat ℤ R]

local notation "S(" h ")" => ProEtale.analyticData X h
local notation "U" => forget₂ (ModuleCat R : Type 2) (AddCommGrpCat : Type 2)


/-- The actual derived site arrow for constant coefficients in
every cohomological degree. -/
theorem analytic_constants (hX : X.IsLocallyNoetherianAnalytic) (M : ModuleCat.{1} R) :
    letI := AnalyticEtale.finiteLimits hX
    ∀ i, IsIso (ordinarySite (directImage S(hX) R) (global S(hX) R)
      (acyclic_projection S(hX)) (constantUnit S(hX) M) i) := by
  let := AnalyticEtale.finiteLimits hX
  let E := (sheafCompose (EtaleSite S(hX)) U).obj
    ((constantSheaf (EtaleSite S(hX)) (ModuleCat R : Type 2)).obj M)
  have := constantUnit_iso S(hX) M (analytic_unit X hX E)
  have hm := inverse_acyclic S(hX) M (analytic_comparison X hX E)
  have hy := module_acyclic S(hX) (R := R) _ hm
  exact ordinarySite_acyclic (directImage S(hX) R) (global S(hX) R) _
    (constantUnit S(hX) M) hy

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
