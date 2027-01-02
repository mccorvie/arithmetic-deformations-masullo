module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_Completion_Adj
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedPlusExactSquare

/-!
# Derived comparison for a square with acyclic images

Identify the comparison used by completion with the exact-square
isomorphism by its value on the derived unit.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FixedCech.Rigid

open CategoryTheory CategoryTheory.Limits DerivedCategory.Plus ProperPullback

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {M N P D : Type 2} [Category.{1} M] [Category.{1} N]
  [Category.{1} P] [Category.{1} D] [Abelian M] [Abelian N] [Abelian P] [Abelian D]
  [EnoughInjectives M] [EnoughInjectives P]
  (F : M ⥤ N) (G : P ⥤ D) (U : M ⥤ P) (V : N ⥤ D)
  [F.Additive] [G.Additive] [U.Additive] [V.Additive]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  [PreservesFiniteLimits V] [PreservesFiniteColimits V]

private theorem coherence (e : F ⋙ V ≅ U ⋙ G) (K : HomotopyCategory.Plus M) :
    (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ V))).hom.app K ≫
      (NatTrans.mapHomotopyCategoryPlus e.hom).app K =
        (Functor.mapHomotopyCategoryPlusCompIso e).hom.app K := by
  change 𝟙 _ ≫ _ = _
  rw [Category.id_comp]
  rfl

/-- In an exact square carrying injectives to acyclic objects, the given
bounded derived comparison itself is invertible. -/
theorem boundedSquare_isIso (e : F ⋙ V ⟶ U ⋙ G) [IsIso e]
    (ha : ∀ I : M, Injective I → G.rightAcyclic (U.obj I)) :
    IsIso (boundedSquareModel F G U V e) := by
  let j := asIso e
  have h : boundedSquareModel F G U V j.hom =
      (Functor.rightDerivedFunctorPlusExactSquareIso j ha).hom := by
    apply Functor.rightDerived_ext
      (F.rightDerivedFunctorPlus ⋙ V.mapDerivedCategoryPlus)
      (Functor.whiskerRight F.rightDerivedFunctorPlusUnith V.mapDerivedCategoryPlus)
      (HomotopyCategory.Plus.quasiIso M)
    apply NatTrans.ext
    funext K
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
    rw [Functor.rightDerivedFunctorPlusExactSquareIso_hom_app_Qh j ha K]
    rw [← cancel_mono (G.rightDerivedFunctorPlus.map (U.mapDerivedCategoryPlusFactorsh.hom.app K))]
    simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app]
    rw [boundedSquareModel_fac_app,
      ← Category.assoc ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ V))).hom.app K),
      coherence F G U V j K]
    erw [G.rightDerivedFunctorPlus.map_id, Category.comp_id, Category.comp_id]
  change IsIso (boundedSquareModel F G U V j.hom)
  rw [h]
  infer_instance
