module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagonal_RestrictLimit
import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower_Tower
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorInjective.Leray
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution

/-!
# Acyclicity after forgetting the affine test algebra

The differential on relative forms is linear over the base. Each single
degree admits the extra action of the coordinate ring of the test, and
can be checked with that action before forgetting scalars.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.ChartCech

open CategoryTheory Limits DerivedCategory HomologicalComplex PerfectTower
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram

section

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]

private def single (E : A) : CochainComplex.Plus A :=
  ⟨(CochainComplex.singleFunctor _ 0).obj E, 0, inferInstance⟩

private def singleMap (U : A ⥤ B) [U.Additive] (E : A) :
    Plus.Q.obj (U.mapCochainComplexPlus.obj (single E)) ≅
      (Plus.singleFunctor B 0).obj (U.obj E) :=
  Plus.ι.preimageIso (Q.mapIso ((singleMapHomologicalComplex U (.up ℤ) 0).app E))

private theorem single_acyclic [EnoughInjectives A] (T : A ⥤ B) [T.Additive] (E : A)
    (h : T.rightAcyclic E) (n : ℤ) : T.rightAcyclic ((single E).obj.X n) := by
  by_cases hn : n = 0
  · subst n
    exact T.rightAcyclic.prop_of_iso (singleObjXSelf (.up ℤ) 0 E).symm h
  · have hz : IsZero ((single E).obj.X n) := isZero_single_obj_X (.up ℤ) 0 E n hn
    have := hz.injective
    exact T.rightAcyclic_of_injective _

end

variable {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
  {J : Type u} [SmallCategory J]

/-- If the diagram over the test ring is acyclic for the ordinary limit,
the underlying diagram over the base is acyclic as well. -/
theorem acyclic_restrict (E : J ⥤ ModuleCat.{u} S)
    (h : (lim : (J ⥤ ModuleCat.{u} S) ⥤ ModuleCat.{u} S).rightAcyclic E) :
    (lim : (J ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R).rightAcyclic
      (E ⋙ ModuleCat.restrictScalars σ) := by
  let T := (lim : (J ⥤ ModuleCat.{u} S) ⥤ ModuleCat.{u} S)
  let F := (lim : (J ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R)
  let U := ModuleCat.restrictScalars.{u} σ
  have hu := acyclicUnit T (single E) (single_acyclic T E h)
  have hr := derivedRestrict_isIso σ (single E)
  let e : F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor _ 0).obj (E ⋙ U)) ≅
      (Plus.singleFunctor _ 0).obj (U.obj (T.obj E)) :=
    F.rightDerivedFunctorPlus.mapIso (singleMap (restrictDiagram σ J) E).symm ≪≫
      @asIso _ _ _ _ (derivedRestrict σ (single E)) hr ≪≫
      U.mapDerivedCategoryPlus.mapIso
        ((asIso (T.rightDerivedFunctorPlusUnit.app (single E))).symm ≪≫ singleMap T E) ≪≫
      (plusFactors U).app (single (T.obj E)) ≪≫ singleMap U (T.obj E)
  refine ((F.rightAcyclic_iff_isIso_and_isZero_rightDerivedPlus _).2 inferInstance).mpr ?_
  intro i hi
  exact (Plus.isZero_homology_of_isLE ((Plus.singleFunctor _ 0).obj (U.obj (T.obj E))) 0 i hi).of_iso
    ((Plus.homologyFunctor _ i).mapIso e)

end Masullo.PartII.Chapter3.EtaleMixed.ChartCech
