module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Limits
public import Masullo.PartI.Chapter3.Periods.Analytic.AOmegaInvertMuComparison_Sheaf
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_DecalageFactor

/-!
# Lower bounds for the exact and derived functors in décalage

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Transport a strictly bounded below representative, and use left t-exactness
of the unbounded derived functor for the two direct images.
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


theorem map_lower_bound (F : C ⥤ E) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (X : DerivedCategory C) (b : ℤ) [X.IsGE b] : (F.mapDerivedCategory.obj X).IsGE b := by
  obtain ⟨K,hK,⟨e⟩⟩ := exists_iso_Q_obj_of_isGE X b
  let L : CochainComplex E ℤ := (F.mapHomologicalComplex (.up ℤ)).obj K
  have : L.IsStrictlyGE b := by unfold L; infer_instance
  let e' : F.mapDerivedCategory.obj X ≅ Q.obj L :=
    F.mapDerivedCategory.mapIso e ≪≫ F.mapDerivedCategoryFactors.app K
  exact DerivedCategory.TStructure.t.isGE_of_iso e'.symm b

theorem derived_lower_bound [IsGrothendieckAbelian.{1} C]
    (F : C ⥤ E) [F.Additive] (X : DerivedCategory C) (b : ℤ) [hx : X.IsGE b] :
    ((totalRightDerived F).obj X).IsGE b := by
  have : EnoughInjectives C := IsGrothendieckAbelian.enoughInjectives.{1}
  exact isGE_totalRightDerived_obj F X b

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Power
