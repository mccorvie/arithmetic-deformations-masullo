module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_GeometricChange
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PushComposition_Completion
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameCechMap_Completion

/-!
# The comparison on the constant term

Paper: Complete I.3.5.3.1, p. 102. A change of the coefficient category respects the
inclusion of the constant tower in the two-term Koszul tower.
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

variable (F : M ⥤ N) [F.Additive] {X : M} {Y : N} (a : F.obj X ⟶ Y)

/-- The degree-zero map out of a change of coefficients. -/
@[expose] def zeroChange :
    (mc F).obj ((z M).obj X) ⟶ (z N).obj Y :=
  ObjectProperty.homMk ((sg F).hom.app X ≫ (s N).map a)

/-- The same coefficient map at every precision. -/
@[expose] def constantChange :
    (levelwise F).obj ((Δ₀ M).obj X) ⟶ (Δ₀ N).obj Y where
  app _ := a
  naturality _ _ _ := by
    change F.map (𝟙 X) ≫ a = a ≫ 𝟙 Y
    rw [F.map_id, Category.id_comp, Category.comp_id]

theorem zeroChange_apply : (zeroChange F a).hom.f 0 = a := by
  rw [zeroChange]
  change ((sg F).hom.app X ≫ (s N).map a).f 0 = _
  rw [HomologicalComplex.comp_f, HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
  erw [HomologicalComplex.single_map_f_self]
  change (F.map (𝟙 X) ≫ 𝟙 _) ≫ 𝟙 _ ≫ a ≫ 𝟙 _ = _
  simp only [F.map_id, Category.id_comp, Category.comp_id]

theorem tower_unit (p : ℕ) :
    (mc (levelwise F)).map (toKoszul p X) ≫ mapPKoszulTower F p a =
      zeroChange (levelwise F) (constantChange F a) ≫ toKoszul p Y := by
  apply ObjectProperty.hom_ext
  change ((levelwise F).mapHomologicalComplex cc).map (toKoszul p X).hom ≫
      (mapPKoszulTower F p a).hom =
    ((sg (levelwise F)).hom.app _ ≫ (s (t N)).map (constantChange F a)) ≫ (toKoszul p Y).hom
  rw [toKoszul_hom, toKoszul_hom, mapPKoszulTower_eq]
  dsimp only [ObjectProperty.homMk_hom]
  erw [← Category.assoc, mappingCone.map_inr]
  simp only [mappingCone.map]
  erw [mappingCone.inr_desc]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
