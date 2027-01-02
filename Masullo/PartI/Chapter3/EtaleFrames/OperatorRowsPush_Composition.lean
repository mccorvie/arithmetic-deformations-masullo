module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsPush_Unit

/-!
# The derived composition comparison on a complex

Paper: Complete I.3.5.3.1, pp. 102–103. The equation for change of site is obtained by comparing the units on both sides of the square.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open DerivedCech Simplicial AlgebraicTopology

attribute [local instance] HasDerivedCategory.standard

namespace CoverRows

open Stacks.DerivedFunctor Masullo.ADI.Scholze InvertMu ProperPullback DirectComparison
open PullbackClosure ConstantsAssembly FormalLeg PrincipalOpens FormalLeg.PushComposition
open StacksDraft.DerivedUnitSquare

local notation "R" F:max => totalRightDerived F
local notation "η" F:max => Functor.totalRightDerivedUnit (homotopyMap F) Qh
  (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F
local notation "φh" F:max => Functor.mapDerivedCategoryFactorsh F
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "H" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "Ch" C:max => CochainComplex C ℤ

variable {X Y Z : Type 2} [Category.{1} X] [Category.{1} Y] [Category.{1} Z]
    [Abelian X] [Abelian Y] [Abelian Z]

variable [IsGrothendieckAbelian.{1} X]

theorem composite_modelUnit [IsGrothendieckAbelian.{1} Y] (F : X ⥤ Y) (G : Y ⥤ Z)
    (T : X ⥤ Z) [F.Additive] [G.Additive] [T.Additive] (e : F ⋙ G ≅ T) (K : Ch X) :
    (modelUnit G).app ((H F).obj K) ≫ (R G).map ((modelUnit F).app K) =
      Q.map ((Functor.mapHomologicalComplexCompIso e (.up ℤ)).hom.app K) ≫
        (modelUnit T).app K ≫ (derivedComposite F G T e).app (Q.obj K) := by
  rw [modelUnit_eq, modelUnit_eq, modelUnit_eq]
  exact unitQ_comp_map_unitQ e (η F) (η G) (η T) (derivedComposite F G T e)
    (composite_unit F G T e) K

theorem post_modelUnit (F : X ⥤ Y) (G : Y ⥤ Z) [F.Additive] [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (K : Ch X) :
    (modelUnit (F ⋙ G)).app K ≫ (derivedPostExactModel F G).hom.app (Q.obj K) =
      (φ G).inv.app ((H F).obj K) ≫ (D G).map ((modelUnit F).app K) := by
  have h : (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom.app K =
      𝟙 _ := by
    refine HomologicalComplex.hom_ext _ _ fun i => ?_
    rfl
  have e := unitQ_comp_map_unitQ (Iso.refl (F ⋙ G)) (η F) (φh G).inv (η (F ⋙ G))
    (derivedPostExactModel F G).hom (postExact_unit F G) K
  rw [h, Q.map_id, Category.id_comp, exactUnit_eq] at e
  rw [modelUnit_eq, modelUnit_eq]
  exact e.symm

variable {W : Type 2} [Category.{1} W] [Abelian W] [IsGrothendieckAbelian.{1} Y]
    (U : X ⥤ Y) (S : Y ⥤ Z) (T : X ⥤ W) (V : W ⥤ Z)
    [U.Additive] [S.Additive] [T.Additive] [V.Additive]
    [PreservesFiniteLimits V] [PreservesFiniteColimits V]
    (e : U ⋙ S ≅ T ⋙ V) [IsIso (derivedComposite U S (T ⋙ V) e)]

theorem reindex_modelUnit (K : Ch X) :
    (modelUnit S).app ((H U).obj K) ≫ (R S).map ((modelUnit U).app K) ≫
        (exactReindex U S T V e).hom.app (Q.obj K) =
      Q.map ((Functor.mapHomologicalComplexCompIso e (.up ℤ)).hom.app K) ≫
        (φ V).inv.app ((H T).obj K) ≫ (D V).map ((modelUnit T).app K) := by
  rw [← Category.assoc, composite_modelUnit U S (T ⋙ V) e, exactReindex, Iso.trans_hom,
    NatTrans.comp_app, Iso.symm_hom, asIso_inv, Category.assoc, Category.assoc, ← NatTrans.comp_app_assoc,
    IsIso.hom_inv_id, NatTrans.id_app, Category.id_comp, post_modelUnit]

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
