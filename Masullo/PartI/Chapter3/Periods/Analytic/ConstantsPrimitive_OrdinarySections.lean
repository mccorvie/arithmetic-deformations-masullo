module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PlainPush
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ConstantTest

/-!
# The ordinary map on cohomology of the two sites

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Use the actual single-degree map to the direct image of an analytic
coefficient sheaf with restricted scalars.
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

/-- The ordinary comparison on the cohomology of the two sheaves.
Scalar extension is taken after cohomology. -/
@[expose] def ordinarySections (hf : f.Flat) {M : X} {N : Y} (a : M ⟶ (P).obj N) (i : ℤ) :
    (ModuleCat.extendScalars.{1,1,1} f).obj
        ((L(i)).obj (ι.obj ((derivedSections G).obj M))) ⟶
      (T(i)).obj (ι.obj ((derivedSections H).obj N)) := by
  have := push_injective S f hf
  exact plainTranspose f i (ordinaryComparison f P G H (Iso.refl _) (acyclicImage_inj _ _) a)

/-- The ordinary test implies the corresponding test on the constant
tower. The two comparisons have explicitly identified arrows. -/
theorem ordinarySections_suffice (hf : f.Flat)
    {M : X} {N : Y} (a : M ⟶ (P).obj N) (i : ℤ) (x : A)
    (ha : killsDefect x (ordinarySections S f hf a i)) :
    have := pushInj S f hf
    killsDefect x (plainTranspose f i
      (restrictedComparison f P G H (𝟙 _) hf (acyclicImage_inj _ _) (fixedArrow P a))) := by
  have := push_injective S f hf
  have := pushInj S f hf
  have := sections_linear S A
  exact defect_fixedArrow f P G H (Iso.refl _) (acyclicImage_inj _ _)
    (Iso.refl _) hf (acyclicImage_inj _ _) a i x ha

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
