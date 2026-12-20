module

public import Masullo.Foundations.ChartSite.NaturalComparison
public import Mathlib.Algebra.Homology.Functor
import Masullo.PartI.Chapter2.CrystallineSite.DerivedLimit_Imports

/-!
# Evaluating a derived limit at an index

For a bounded below complex `K` of diagrams of `A`-modules on an essentially small category `C` and an
object `c` of `C`, the projection `R lim K → K(c)` in the derived category. It is used to compare
derived limits over `(U, V)` with the values at a single chart, in Complete Theorem I.2.1.2.1.
-/

public section
noncomputable section
namespace Masullo.Foundations.ChartSite

open CategoryTheory Limits

universe u w

attribute [local instance] HasDerivedCategory.standard

section Exact

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [EnoughInjectives C]

/-- An exact functor is its own right derived functor. -/
theorem isIso_rightDerivedUnit_of_exact (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    (K : CochainComplex.Plus C) : IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  obtain ⟨r⟩ := (inferInstance : Nonempty
    ((CochainComplex.Plus.localizerMorphism C).RightResolution K))
  have h1 : IsIso (DerivedCategory.Plus.Q.map r.w) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso C) _ r.hw
  have h2 : IsIso (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map r.w)) := by
    have hq : QuasiIso r.w.hom := r.hw
    have h3 : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map r.w.hom) := inferInstance
    exact Localization.inverts _ (CochainComplex.Plus.quasiIso D) _ h3
  have h4 := F.rightDerivedFunctorPlusUnit.naturality r.w
  have h5 : IsIso (F.rightDerivedFunctorPlusUnit.app
    ((CochainComplex.Plus.localizerMorphism C).functor.obj r.X₁)) :=
    inferInstanceAs (IsIso (F.rightDerivedFunctorPlusUnit.app
      ((InjectiveObject.ι C).mapCochainComplexPlus.obj r.X₁)))
  have h6 : IsIso (F.rightDerivedFunctorPlusUnit.app K ≫
      F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map r.w)) := by
    refine (congrArg IsIso h4).mp ?_
    exact IsIso.comp_isIso (f := DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map r.w))
  exact IsIso.of_isIso_comp_right _ (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map r.w))

end Exact

variable (A : Type u) [CommRing A] {C : Type w} [Category.{u} C] [EssentiallySmall.{u} C]

/-- The values at `c` of a complex of diagrams of `A`-modules. -/
@[expose] def complexAt (c : C) : CochainComplex.Plus (C ⥤ ModuleCat.{u} A) ⥤
    CochainComplex.Plus (ModuleCat.{u} A) :=
  ((evaluation C (ModuleCat.{u} A)).obj c).mapCochainComplexPlus

/-- The projection `lim F → F c`, naturally in `F`. -/
@[expose] def limProjection (c : C) :
    (lim : (C ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u} A) ⟶ (evaluation C (ModuleCat.{u} A)).obj c where
  app F := limit.π F c
  naturality _ _ φ := limMap_π φ c

/-- The evaluation `F ↦ F c` is exact, so it is its own right derived functor. -/
@[expose] def derivedEvaluationIso (K : CochainComplex.Plus (C ⥤ ModuleCat.{u} A)) (c : C) :
    DerivedCategory.Plus.Q.obj ((complexAt A c).obj K) ≅
      ((evaluation C (ModuleCat.{u} A)).obj c).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj K) :=
  @asIso _ _ _ _ (((evaluation C (ModuleCat.{u} A)).obj c).rightDerivedFunctorPlusUnit.app K)
    (isIso_rightDerivedUnit_of_exact ((evaluation C (ModuleCat.{u} A)).obj c) K)

/-- The projection `R lim K → K(c)` for a bounded below complex of diagrams of `A`-modules: the map of
right derived functors of `lim F → F c`, followed by the identification of the derived functor of
the exact functor `F ↦ F c`. It is characterized by `derivedLimitAt_unit`. -/
def derivedLimitAt (K : CochainComplex.Plus (C ⥤ ModuleCat.{u} A)) (c : C) :
    (derivedLimit A C).obj (DerivedCategory.Plus.Q.obj K) ⟶
      DerivedCategory.Plus.Q.obj ((complexAt A c).obj K) :=
  (NatTrans.rightDerivedFunctorPlus (limProjection A c)).app _ ≫
    (derivedEvaluationIso A K c).inv

/-- The defining composite of `derivedLimitAt`. -/
theorem derivedLimitAt_def (K : CochainComplex.Plus (C ⥤ ModuleCat.{u} A)) (c : C) :
    derivedLimitAt A K c =
      (NatTrans.rightDerivedFunctorPlus (limProjection A c)).app _ ≫
        (derivedEvaluationIso A K c).inv := by rfl

/-- The defining composite of `derivedEvaluationIso`: the unit of the right derived functor of the
exact evaluation functor. -/
theorem derivedEvaluationIso_hom (K : CochainComplex.Plus (C ⥤ ModuleCat.{u} A)) (c : C) :
    (derivedEvaluationIso A K c).hom =
      ((evaluation C (ModuleCat.{u} A)).obj c).rightDerivedFunctorPlusUnit.app K := by rfl

/-- On the ordinary limit the projection `R lim K → K(c)` is the projection `lim K → K(c)`. -/
theorem derivedLimitAt_unit (K : CochainComplex.Plus (C ⥤ ModuleCat.{u} A)) (c : C) :
    (lim : (C ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u} A).rightDerivedFunctorPlusUnit.app K ≫
        derivedLimitAt A K c =
      DerivedCategory.Plus.Q.map
        ((NatTrans.mapCochainComplexPlus (limProjection A c)).app K) := by
  exact (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq (derivedEvaluationIso A K c)).mpr
    (NatTrans.rightDerivedFunctorPlus_fac_app (limProjection A c) K))

end Masullo.Foundations.ChartSite
