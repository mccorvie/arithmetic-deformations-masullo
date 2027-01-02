module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_DerivedGroups

/-!
# The almost comparison for a short exact sequence

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The unit comparison gives a morphism of triangles to which we
apply the five-term diagram in each degree.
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

/-- A uniform cohomological comparison for a map of coefficients. -/
@[expose] def derivedTest (I : Set S) {X : C} {Y : D} (a : X ⟶ P.obj Y) : Prop :=
  ∀ i : ℤ, almostAt f P.rightDerivedFunctorPlus (groups G i) (groups H i) I
    (directToDerived P a)

/-- Dévissage in the coefficient sheaves. -/
theorem derivedTest_middle (hf : f.Flat) (I : Set S)
    (hI : ∀ x ∈ I, ∃ y ∈ I, ∃ z ∈ I, x = y * z)
    {T : ShortComplex C} {U : ShortComplex D} (hT : T.ShortExact) (hU : U.ShortExact)
    (a : T ⟶ U.map P)
    (h₁ : derivedTest P f G H I a.τ₁) (h₃ : derivedTest P f G H I a.τ₃) :
    derivedTest P f G H I a.τ₂ := by
  intro i
  have := groups_homological H i
  have := extension_homological f G hf i
  exact almostAt_triangle f P.rightDerivedFunctorPlus (groups G i) (groups H i)
    I hI (singleTrianglePlus_distinguished hT) (singleTrianglePlus_distinguished hU)
    (coefficientTriangle P hT hU a)
    (groups_shift_test P f G H I _ h₃ (-1) i) (h₁ i) (h₃ i)
    (groups_shift_test P f G H I _ h₁ 1 i)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
