module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_DerivedLowerBound

/-!
# Cohomology of the good upper truncation after left t-exact functors

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Use the triangle of the quotient of the good truncation. Its third
term has no cohomology in either degree adjacent to the map in question.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Power

open CategoryTheory CategoryTheory.Limits DerivedCategory
open Stacks.DerivedFunctor
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C E : Type 2} [Category.{1} C] [Category.{1} E] [Abelian C] [Abelian E]
    {A : Type 1} [CommRing A]
local notation "M" => (ModuleCat A : Type 2)


open CategoryTheory.Pretriangulated

theorem iso_of_zero_tail (T : Triangle (DerivedCategory E))
    (hT : T ∈ distTriang _) (i : ℤ) [T.obj₃.IsGE (i+1)] :
    IsIso ((homologyFunctor E i).map T.mor₁) := by
  have : Mono ((homologyFunctor E i).map T.mor₁) :=
    (HomologySequence.exact₁ T hT (i-1) i).mono_g
      ((isZero_of_isGE T.obj₃ (i+1) (i-1) (by omega)).eq_of_src _ _)
  have : Epi ((homologyFunctor E i).map T.mor₁) :=
    (HomologySequence.exact₂ T hT i).epi_f
      ((isZero_of_isGE T.obj₃ (i+1) i (by omega)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

theorem upper_iso (F : DerivedCategory C ⥤ DerivedCategory E)
    [F.CommShift ℤ] [F.IsTriangulated]
    (i : ℤ) (hF : ∀ X : DerivedCategory C, X.IsGE (i+1) → (F.obj X).IsGE (i+1))
    (K : CochainComplex C ℤ) :
    IsIso ((F ⋙ homologyFunctor E i).map (Q.map (K.ιTruncLE i))) := by
  let s := K.shortComplexTruncLE_shortExact i
  let T := triangleOfSES s
  have h : T.obj₃.IsGE (i+1) := DerivedCategory.TStructure.t.isGE_of_iso
    (asIso (Q.map (K.shortComplexTruncLEX₃ToTruncGE i (i+1) rfl))).symm (i+1)
  have : (F.mapTriangle.obj T).obj₃.IsGE (i+1) := hF T.obj₃ h
  exact iso_of_zero_tail _ (F.map_distinguished T (triangleOfSES_distinguished s)) i

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Power
