module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_UnitTriangle
import StacksFrontier.Homology.DerivedIndexing.SingleDegreeUnit

/-!
# The single-degree map on coefficients

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Identify the particular map into the direct image used by the
constants comparison with the one in the coefficient triangle.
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

private theorem degreeZero {X : C} {Y : D} (a : X ⟶ P.obj Y) :
    (inDegreeZero C).map a ≫ (mapSinglePlus P 0).app Y = singleMap P a := by
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.Hom.ext
  funext j
  by_cases hj : j = 0
  · subst j
    change (((HomologicalComplex.single C (.up ℤ) 0).map a) ≫
      (HomologicalComplex.singleMapHomologicalComplex P (.up ℤ) 0).inv.app Y).f 0 =
        (singleMap P a).hom.f 0
    rw [HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self,
      HomologicalComplex.singleMapHomologicalComplex_inv_app_self, singleMap_zero]
    change (𝟙 X ≫ a ≫ 𝟙 _) ≫ 𝟙 _ ≫ P.map (𝟙 Y) = _
    rw [P.map_id, Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id]
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 X j hj).eq_of_src _ _

theorem directToDerived_eq {X : C} {Y : D} (a : X ⟶ P.obj Y) :
    directToDerived P a = Q.map (singleMap P a) ≫
      P.mapCochainComplexPlusDerivedUnit.app ((inDegreeZero D).obj Y) := by
  rw [directToDerived, ← singleDerivedUnit_zero, singleDerivedUnit, ← degreeZero]
  erw [Q.map_comp, Category.assoc]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
