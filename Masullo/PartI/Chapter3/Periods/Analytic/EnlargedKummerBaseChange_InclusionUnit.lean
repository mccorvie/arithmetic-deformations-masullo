module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_CompletionChange

/-!
# Inclusion of the degree zero unit

Paper: Complete I.3.5.3.1, p. 102. Identify the unit on bounded below complexes with the one on the unbounded derived category.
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

open Stacks.DerivedFunctor
variable [IsGrothendieckAbelian.{1} M] [IsGrothendieckAbelian.{1} N]

attribute [local instance] IsGrothendieckAbelian.enoughInjectives

local notation "tR" F:max => totalRightDerived F
local notation "compι" F:max => rightDerivedFunctorPlusCompιIso F
local notation "σ" D:max => DerivedCategory.singleFunctorIsoCompQ D 0
local notation "Q₀" => DerivedCategory.Q

variable (U : N ⥤ M) [U.Additive]

theorem unit_inclusion (X : CochainComplex.Plus N) :
    ι.map (U.mapCochainComplexPlusDerivedUnit.app X) ≫
      (compι U).hom.app (Q.obj X) = complexUnit U X.obj := by
  have h : ι.map ((r U).map ((θ N).hom.app X)) ≫
      (compι U).hom.app (Q.obj X) =
      (compι U).hom.app (Qh.obj ((q N).obj X)) ≫ (tR U).map (ι.map ((θ N).hom.app X)) :=
    (compι U).hom.naturality ((θ N).hom.app X)
  rw [U.mapCochainComplexPlusDerivedUnit_app, ι.map_comp, ι.map_comp, Category.assoc,
    Category.assoc, h, ← Category.assoc (ι.map ((ηh U).app _)),
    rightDerivedFunctorPlusCompιIso_hom_app]
  unfold complexUnit StacksDraft.DerivedUnitSquare.unitQ
  rw [StacksDraft.DerivedUnitSquare.mapHomotopyCategoryFactors_inv_app_eq]
  erw [DerivedCategory.Qh.map_id, Category.id_comp]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
