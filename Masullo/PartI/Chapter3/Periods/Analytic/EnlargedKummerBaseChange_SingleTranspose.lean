module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_InclusionUnit

/-!
# Transposition of the single coefficient map

Paper: Complete I.3.5.3.1, p. 102. Compare the derived direct image in degree zero with the adjunction used for completion.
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

variable (L : M ⥤ N) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  (U : N ⥤ M) [U.Additive] (adj : L ⊣ U)
  {X : M} {Y : N} (a : X ⟶ U.obj Y)

local notation "adj₀" => exactLeftAdjunctionModel L U adj
local notation "b" => Equiv.symm (Adjunction.homEquiv adj X Y) a

private theorem single_hom :
    (ConstantsAssembly.singleMap U (X := X) (Y := Y) a).hom =
      (s M).map a ≫ (sg U).inv.app Y := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i = 0
  · subst i
    erw [singleMap_zero, HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self,
      HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
    change a = (𝟙 _ ≫ a ≫ 𝟙 _) ≫ 𝟙 _ ≫ U.map (𝟙 _)
    simp only [U.map_id, Category.id_comp, Category.comp_id]
  · exact (HomologicalComplex.isZero_single_obj_X cc 0 X i hi).eq_of_src _ _

theorem degree_zero_transpose :
    (adj₀).homEquiv (ι.obj (Q.obj ((z M).obj X))) (ι.obj (Q.obj ((z N).obj Y)))
      (ι.map (plusFactor L ((z M).obj X) ≫ Q.map (zeroChange L (b)))) =
    DerivedCategory.Q.map ((s M).map a ≫ (sg U).inv.app Y) ≫ complexUnit U ((s N).obj Y) := by
  have h : (derivedAdjPlus adj).homEquiv _ _
      (plusFactor L ((z M).obj X) ≫ Q.map (zeroChange L (b))) =
      Q.map (ConstantsAssembly.singleMap U (X := X) (Y := Y) a) ≫
        U.mapCochainComplexPlusDerivedUnit.app ((z N).obj Y) :=
    singleMap_transpose L U adj (X := X) (Y := Y) a
  erw [derivedAdjPlus_homEquiv_comp_ι L U adj, h, ι.map_comp, Category.assoc,
    unit_inclusion]
  rw [← single_hom U a]
  rfl

theorem singlePush_transpose :
    singlePush U (X := X) (Y := Y) a ≫ (tR U).map ((σ N).hom.app Y) =
    (σ M).hom.app X ≫ (adj₀).homEquiv (ι.obj (Q.obj ((z M).obj X))) (ι.obj (Q.obj ((z N).obj Y)))
      (ι.map (plusFactor L ((z M).obj X) ≫ Q.map (zeroChange L (b)))) := by
  rw [degree_zero_transpose]
  unfold singlePush
  erw [Category.assoc, Category.assoc, Category.assoc, ← (tR U).map_comp,
    Iso.inv_hom_id_app, (tR U).map_id, Category.comp_id]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
