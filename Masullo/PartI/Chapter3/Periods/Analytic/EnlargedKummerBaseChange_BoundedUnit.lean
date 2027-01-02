module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_ConstantTower

/-!
# Units and localization on bounded below complexes

Paper: Complete I.3.5.3.1, p. 102. Relate the two quotient presentations of the
maps used in the comparison of completions.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex FixedCech
open ConstantsArrow ConstantsAssembly FormalLeg.PushComposition ProperPullback
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {M N P D : Type 2} [Category.{1} M] [Category.{1} N]
  [Category.{1} P] [Category.{1} D] [Abelian M] [Abelian N] [Abelian P] [Abelian D]

local notation "cc" => ComplexShape.up ℤ
local notation "z" X:max => inDegreeZero X
local notation "mc" F:max => CategoryTheory.Functor.mapCochainComplexPlus F
local notation "s" X:max => CochainComplex.singleFunctor X 0
local notation "sg" F:max => HomologicalComplex.singleMapHomologicalComplex F cc 0
local notation "Δ₀" A:max => (Functor.const ℕᵒᵖ : A ⥤ ℕᵒᵖ ⥤ A)
local notation "t" A:max => (ℕᵒᵖ ⥤ A)

open DerivedCategory.Plus
local notation "q" X:max => HomotopyCategory.Plus.quotient X
local notation "θ" X:max => DerivedCategory.Plus.quotientCompQhIso X
local notation "η" F:max => CategoryTheory.Functor.rightDerivedFunctorPlusUnit F
local notation "ηh" F:max => CategoryTheory.Functor.rightDerivedFunctorPlusUnith F
local notation "δ" F:max => CategoryTheory.Functor.mapDerivedCategoryPlus F
local notation "r" F:max => CategoryTheory.Functor.rightDerivedFunctorPlus F
local notation "fac" F:max => CategoryTheory.Functor.mapDerivedCategoryPlusFactorsh F
local notation "hp" F:max => CategoryTheory.Functor.mapHomotopyCategoryPlus F

variable (F : M ⥤ N) [F.Additive] (X : CochainComplex.Plus M)

theorem bounded_unit [EnoughInjectives M] :
    (η F).app X = (θ N).inv.app ((mc F).obj X) ≫ (ηh F).app ((q M).obj X) ≫
      (r F).map ((θ M).hom.app X) := by
  have hu : (η F).app X = (θ N).inv.app ((mc F).obj X) ≫
      Qh.map (F.quotientCompMapHomotopyCategoryPlusIso.inv.app X) ≫
      (ηh F).app ((q M).obj X) ≫ (r F).map ((θ M).hom.app X) :=
    F.rightDerivedFunctorPlusUnit_app X
  rw [hu]
  have h : F.quotientCompMapHomotopyCategoryPlusIso.inv.app X = 𝟙 _ := by
    apply ObjectProperty.hom_ext
    change (F.mapHomotopyCategoryFactors cc).inv.app X.obj = 𝟙 _
    exact StacksDraft.DerivedUnitSquare.mapHomotopyCategoryFactors_inv_app_eq F X.obj
  rw [h]
  erw [Qh.map_id, Category.id_comp]

theorem bounded_factor [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    (fac F).hom.app ((q M).obj X) =
      (δ F).map ((θ M).hom.app X) ≫ plusFactor F X ≫ (θ N).inv.app ((mc F).obj X) := by
  apply ObjectProperty.hom_ext
  change F.mapDerivedCategoryFactorsh.hom.app ((HomotopyCategory.quotient M cc).obj X.obj) =
    F.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso M).hom.app X.obj) ≫
      F.mapDerivedCategoryFactors.hom.app X.obj ≫
      (DerivedCategory.quotientCompQhIso N).inv.app ((F.mapHomologicalComplex cc).obj X.obj)
  rw [Functor.mapDerivedCategoryFactorsh_hom_app,
    StacksDraft.DerivedUnitSquare.mapHomotopyCategoryFactors_inv_app_eq]
  erw [DerivedCategory.Qh.map_id, Category.comp_id]

theorem plusFactor_natural [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {X Y : CochainComplex.Plus M} (f : X ⟶ Y) :
    (δ F).map (Q.map f) ≫ plusFactor F Y = plusFactor F X ≫ Q.map ((mc F).map f) := by
  apply ObjectProperty.hom_ext
  exact F.mapDerivedCategoryFactors.hom.naturality f.hom

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
