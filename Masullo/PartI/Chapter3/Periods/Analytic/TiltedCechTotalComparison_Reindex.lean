module

public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import StacksFrontier.Homology.DerivedIndexing.Basic
import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Reindex_Imports

/-!
# Derived comparison for a change of index

A natural transformation of exact reindexing functors which preserve injectives
can be tested on terms of a common resolution before applying the derived functor.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.TiltedCech

open CategoryTheory CategoryTheory.Limits DerivedCategory HomologicalComplex
open CochainComplex.InjectiveResolution

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section

variable {C D B : Type 2} [Category.{1} C] [Category.{1} D] [Category.{1} B]
  [Abelian C] [Abelian D] [Abelian B] [EnoughInjectives D]
  (H : D ⥤ B) [H.Additive]

private theorem unit_invertible (X : D)
    (I : CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor D 0).obj X)) :
    IsIso (H.mapHomologicalComplexDerivedUnit I.boundedBelow) := by
  rw [← isIso_comp_left_iff (H.rightDerivedFunctorPlusInjectiveResolutionIso X I).hom,
    H.rightDerivedFunctorPlusInjectiveResolutionIso_hom_comp]
  infer_instance

private theorem compare_resolutions {X Y : D} (f : X ⟶ Y)
    (I : CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor D 0).obj X))
    (J : CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor D 0).obj Y))
    (g : I.cocomplex ⟶ J.cocomplex)
    (h : (CochainComplex.singleFunctor D 0).map f ≫ J.ι = I.ι ≫ g)
    (hg : IsIso ((H.mapHomologicalComplex (.up ℤ)).map g)) :
    IsIso (Plus.ι.map (H.rightDerivedFunctorPlus.map ((Plus.singleFunctor D 0).map f))) := by
  let m := Plus.Qh.map (HomotopyCategory.Plus.quotientHomMk I.boundedBelow J.boundedBelow g)
  have e : (Plus.singleFunctor D 0).map f ≫ qhHom Y J = qhHom X I ≫ m := by
    dsimp only [m]
    rw [qhHom_eq_qhHomMk, qhHom_eq_qhHomMk, Plus.singleFunctor_map_comp_qhHomMk,
      Plus.qhHomMk_comp, h]
  have := unit_invertible H X I
  have := unit_invertible H Y J
  have hm : IsIso (Plus.ι.map (H.rightDerivedFunctorPlus.map m)) := by
    rw [← isIso_comp_left_iff (H.mapHomologicalComplexDerivedUnit I.boundedBelow)]
    rw [← H.mapHomologicalComplexDerivedUnit_naturality I.boundedBelow J.boundedBelow g]
    infer_instance
  rw [← isIso_comp_right_iff _ (Plus.ι.map (H.rightDerivedFunctorPlus.map (qhHom Y J))),
    ← Plus.ι.map_comp, ← H.rightDerivedFunctorPlus.map_comp, e,
    H.rightDerivedFunctorPlus.map_comp, Plus.ι.map_comp]
  infer_instance

variable (F G : C ⥤ D) [F.Additive] [G.Additive]
  [F.PreservesHomology] [G.PreservesHomology]
  [F.PreservesInjectiveObjects] [G.PreservesInjectiveObjects]

private def mapResolution (X : C)
    (I : CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor C 0).obj X)) :
    CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor D 0).obj (F.obj X)) where
  cocomplex := (F.mapHomologicalComplex (.up ℤ)).obj I.cocomplex
  boundedBelow := CochainComplex.plus_mapHomologicalComplex_obj F I.boundedBelow
  injective n := F.injective_obj_of_injective (I.injective n)
  ι := (singleMapHomologicalComplex F (.up ℤ) 0).inv.app X ≫
    (F.mapHomologicalComplex (.up ℤ)).map I.ι
  quasiIso := by infer_instance

variable [EnoughInjectives C]

/-- Testing a change of index on the underived functor suffices when
both changes of index are exact and preserve injectives. -/
theorem derived_reindex (τ : F ⟶ G) (hτ : ∀ X, IsIso (H.map (τ.app X))) (X : C) :
    IsIso (Plus.ι.map (H.rightDerivedFunctorPlus.map ((Plus.singleFunctor D 0).map (τ.app X)))) := by
  let I := InjectiveResolution.toCochainComplex X (injectiveResolution X)
  let g := (τ.mapHomologicalComplex (.up ℤ)).app I.cocomplex
  have : ∀ n, IsIso (((H.mapHomologicalComplex (.up ℤ)).map g).f n) :=
    fun n => hτ (I.cocomplex.X n)
  have hg := HomologicalComplex.Hom.isIso_of_components ((H.mapHomologicalComplex (.up ℤ)).map g)
  refine compare_resolutions H (τ.app X) (mapResolution F X I) (mapResolution G X I) g ?_ hg
  have e := (τ.mapHomologicalComplex (.up ℤ)).naturality I.ι
  rw [natTransMapHomologicalComplex_app_single_obj] at e
  dsimp only [mapResolution,g]
  rw [Category.assoc, e, Category.assoc, Iso.inv_hom_id_app_assoc, Category.assoc]

/-- Computing a composite on an injective resolution when its first factor
is exact and preserves injectives. -/
def derived_precompose (K : C ⥤ B) [K.Additive] (e : F ⋙ H ≅ K) (X : C) :
    Plus.ι.obj (H.rightDerivedFunctorPlus.obj ((Plus.singleFunctor D 0).obj (F.obj X))) ≅
      Plus.ι.obj (K.rightDerivedFunctorPlus.obj ((Plus.singleFunctor C 0).obj X)) := by
  let I := InjectiveResolution.toCochainComplex X (injectiveResolution X)
  exact H.rightDerivedFunctorPlusInjectiveResolutionIso _ (mapResolution F X I) ≪≫
    DerivedCategory.Q.mapIso ((Functor.mapHomologicalComplexCompIso e (.up ℤ)).app I.cocomplex) ≪≫
    (K.rightDerivedFunctorPlusInjectiveResolutionIso X I).symm

end

end Masullo.Foundations.PrismaticSite.AOmega.TiltedCech
