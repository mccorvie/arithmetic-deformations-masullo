module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_BoundedFactorization

/-!
# Degree zero and the comparison of towers

Paper: Complete I.3.5.3.1, p. 102. A square at degree zero and the unit of the constant diagram adjunction.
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

variable (F : M ⥤ N) [F.Additive]

theorem single_to_unit [EnoughInjectives M] [EnoughInjectives N] {A : N} {B : M}
    (a : A ⟶ F.obj B) :
    Q.map ((z N).map a) ≫ (toDerivedPush F).app B =
      Q.map (ConstantsAssembly.singleMap F (X := A) (Y := B) a) ≫ (η F).app ((z M).obj B) := by
  erw [toDerivedPush_app, ← Category.assoc, ← Q.map_comp]
  have h : ((z N).map a ≫ (ObjectProperty.homMk ((sg F).inv.app B) :
      (z N).obj (F.obj B) ⟶ (mc F).obj ((z M).obj B))) = ConstantsAssembly.singleMap F (X := A) (Y := B) a := by
    apply ObjectProperty.hom_ext
    apply HomologicalComplex.Hom.ext
    funext i
    by_cases hi : i = 0
    · subst i
      change (((s N).map a) ≫ (sg F).inv.app B).f 0 = (ConstantsAssembly.singleMap F (X := A) (Y := B) a).hom.f 0
      rw [HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self,
        HomologicalComplex.singleMapHomologicalComplex_inv_app_self, singleMap_zero]
      change (𝟙 _ ≫ a ≫ 𝟙 _) ≫ 𝟙 _ ≫ F.map (𝟙 _) = _
      simp only [F.map_id, Category.id_comp, Category.comp_id]
    · exact (HomologicalComplex.isZero_single_obj_X cc 0 A i hi).eq_of_src _ _
  rw [h]
  rfl

variable (G : P ⥤ D) (U : M ⥤ P) (V : N ⥤ D)
  [EnoughInjectives M] [EnoughInjectives N] [EnoughInjectives P] [EnoughInjectives D]
  [G.Additive] [U.Additive] [V.Additive] (e : F ⋙ V ⟶ U ⋙ G)
  {A : N} {B : M} {A' : D} {B' : P}
  (a : A ⟶ F.obj B) (b : A' ⟶ G.obj B') (u : U.obj B ⟶ B') (v : V.obj A ⟶ A')

theorem single_zero_square (h : V.map a ≫ e.app B ≫ G.map u = v ≫ b) :
    (mc V).map (ConstantsAssembly.singleMap F (X := A) (Y := B) a) ≫ e.mapCochainComplexPlus.app ((z M).obj B) ≫
        (mc G).map (zeroChange U u) = zeroChange V v ≫ ConstantsAssembly.singleMap G (X := A') (Y := B') b := by
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i = 0
  · subst i
    change V.map ((ConstantsAssembly.singleMap F (X := A) (Y := B) a).hom.f 0) ≫ e.app B ≫ G.map ((zeroChange U u).hom.f 0) =
      (zeroChange V v).hom.f 0 ≫ (ConstantsAssembly.singleMap G (X := A') (Y := B') b).hom.f 0
    erw [singleMap_zero, zeroChange_apply, zeroChange_apply, singleMap_zero]
    exact h
  · exact (V.map_isZero (HomologicalComplex.isZero_single_obj_X cc 0 A i hi)).eq_of_src _ _

variable [HasLimitsOfShape ℕᵒᵖ M] [HasLimitsOfShape ℕᵒᵖ N]

theorem constant_unit_square {X : M} {Y : N} (w : F.obj X ⟶ Y) :
    F.map (constLimAdj.unit.app X) ≫ (towerComparisonModel F).app ((Δ₀ M).obj X) ≫
      lim.map (constantChange F w) = w ≫ constLimAdj.unit.app Y := by
  apply limit.hom_ext
  intro i
  change (F.map (constLimAdj.unit.app X) ≫ limit.post _ F ≫
    lim.map (constantChange F w)) ≫ limit.π _ i = _
  have h (A : Type 2) [Category.{1} A] [HasLimitsOfShape ℕᵒᵖ A] (Z : A) :
      constLimAdj.unit.app Z ≫ limit.π ((Δ₀ A).obj Z) i = 𝟙 Z :=
    limit.lift_π (⟨Z, 𝟙 ((Δ₀ A).obj Z)⟩ : Cone _) i
  erw [Category.assoc, Category.assoc, Category.assoc, lim_map, limMap_π,
    limit.post_π_assoc, ← F.map_comp_assoc, h M, h N, F.map_id, Category.id_comp, Category.comp_id]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
