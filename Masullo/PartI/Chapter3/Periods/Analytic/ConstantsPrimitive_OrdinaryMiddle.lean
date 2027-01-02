module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_OrdinarySections
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_CoefficientTest

/-!
# Extension of a finite almost comparison across the two sites

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Apply the general theorem on coefficient sequences to direct image
and restriction of scalars.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory.Plus ConstantsArrow ProEtale
attribute [local instance] HasDerivedCategory.standard enoughModuleTowers
attribute [local instance] enoughSheaves ConstantsArrow.enoughTowers levelLex levelRex
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
    {R A : Type 1} [CommRing R] [CommRing A] (f : R →+* A)

local notation "G" => global S R
local notation "H" => (directImage S A ⋙ global S A)
local notation "P" => push S f
local notation "X" => Sheaf (EtaleSite S) (ModuleCat R : Type 2)
local notation "Y" => Sheaf (ProEtaleSite S) (ModuleCat A : Type 2)
local notation "W" => (ModuleCat.restrictScalars f : (ModuleCat A : Type 2) ⥤ (ModuleCat R : Type 2))
local notation "L(" i ")" => DerivedCategory.homologyFunctor (ModuleCat R : Type 2) i
local notation "T(" i ")" => DerivedCategory.homologyFunctor (ModuleCat A : Type 2) i

theorem ordinarySections_middle (hf : f.Flat) (I : Set A)
    (hI : ∀ x ∈ I, ∃ y ∈ I, ∃ z ∈ I, x = y * z)
    {T : ShortComplex X} {U : ShortComplex Y}
    (hT : T.ShortExact) (hU : U.ShortExact) (a : T ⟶ U.map P)
    (h₁ : ∀ i : ℤ, ∀ x ∈ I, killsDefect x (ordinarySections S f hf a.τ₁ i))
    (h₃ : ∀ i : ℤ, ∀ x ∈ I, killsDefect x (ordinarySections S f hf a.τ₃ i)) :
    ∀ i : ℤ, ∀ x ∈ I, killsDefect x (ordinarySections S f hf a.τ₂ i) := by
  have := push_injective S f hf
  have := sections_linear S A
  exact ordinary_middle P f G H hf I hI (Iso.refl _) (acyclicImage_inj _ _)
    hT hU a h₁ h₃

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
