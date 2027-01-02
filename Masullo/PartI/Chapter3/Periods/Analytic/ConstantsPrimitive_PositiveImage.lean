module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_UnitAdjoint
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Acyclic

/-!
# Acyclicity from an unbounded direct image comparison

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Use the unbounded comparison only to show the higher direct images
of the specified object vanish. In degree zero we use the original
unit itself.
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


theorem comparison_acyclic (N : Sheaf J₁ Ab) (E : Sheaf J₀ Ab)
    (h : Nonempty ((DerivedCategory.singleFunctor _ 0).obj E ≅
      (Rν S).obj ((DerivedCategory.singleFunctor _ 0).obj N))) :
    (Z).rightAcyclic N := by
  obtain ⟨e⟩ := h
  refine (rightAcyclic_iff_isZero_rightDerived _ _).mpr fun n hn => ?_
  let H := DerivedCategory.homologyFunctor (Sheaf J₀ Ab) (n : ℤ)
  have hz : IsZero (H.obj ((DerivedCategory.singleFunctor _ 0).obj E)) :=
    (DerivedCategory.isLE_iff _ 0).mp inferInstance (n : ℤ) (by omega)
  exact hz.of_iso ((RνCohomology S N n).symm ≪≫ H.mapIso e.symm)

theorem inverse_acyclic (M : ModuleCat.{1} R)
    (h : Nonempty ((DerivedCategory.singleFunctor _ 0).obj ((V).obj ((J).obj M)) ≅
      (Rν S).obj ((DerivedCategory.singleFunctor _ 0).obj
        ((inverseImage S).obj ((V).obj ((J).obj M)))))) :
    (Z).rightAcyclic ((W).obj ((L).obj M)) := by
  have := adjointUnit_iso S M
  obtain ⟨e⟩ := h
  exact comparison_acyclic S _ _ ⟨e ≪≫ (Rν S).mapIso
    ((DerivedCategory.singleFunctor _ 0).mapIso (asIso (adjointUnit S M)))⟩

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
