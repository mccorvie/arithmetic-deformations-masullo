module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_UnitAdjoint

/-!
# The degree-zero unit on module constants

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Recover the original morphism from its adjoint, and reflect its
invertibility through the forgetful functor.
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


theorem constantUnit_iso (M : ModuleCat.{1} R)
    (h : IsIso ((stageUnit S).app ((V).obj ((J).obj M)))) :
    IsIso (constantUnit S M) := by
  have h₀ : stageUnit S = (adjunction S).unit :=
    Adjunction.unit_leftAdjointUniq_hom _ _
  rw [h₀] at h
  have := adjointUnit_iso S M
  have he : (V).map (constantUnit S M) =
      (adjunction S).unit.app ((V).obj ((J).obj M)) ≫ (Z).map (adjointUnit S M) := by
    erw [← Adjunction.homEquiv_unit, adjointUnit, Equiv.apply_symm_apply]
  have hi : IsIso ((V).map (constantUnit S M)) := by
    rw [he]
    exact IsIso.comp_isIso' h ((Z).map_isIso (adjointUnit S M))
  exact isIso_of_reflects_iso (constantUnit S M) V

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
