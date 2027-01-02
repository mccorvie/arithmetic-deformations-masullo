module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineFrobeniusDiagram_Extension
import StacksFrontier.Topology.Sheaves.Cohomology.ExtensionByZero.DerivedAdjunction
import StacksFrontier.CategoryTheory.Sites.Cohomology.ChaoticSite.DerivedChangeOfCoefficients
import StacksFrontier.CategoryTheory.Localization.NatTransMapDerivedCategory

/-!
# Derived squares on complexes

Complete, Theorem II.3.8.3.1, pp. 209–210. The value of the derived form `square` of a square of
exact functors on the image of a complex, in the form needed for the connecting maps of the
conormal sequence.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateBockstein

open CategoryTheory CategoryTheory.Limits
open Masullo.Foundations.PrismaticSite.DiagramExtension (square)

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]

/-- The comparison of a composite of derived functors with the derived composite, on a complex. -/
theorem compIso_app_Q (T : A ⥤ B) (R : B ⥤ D)
    [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    (K : CochainComplex A ℤ) :
    (Functor.mapDerivedCategoryCompIso T R).hom.app (DerivedCategory.Q.obj K) =
      R.mapDerivedCategory.map (T.mapDerivedCategoryFactors.hom.app K) ≫
        R.mapDerivedCategoryFactors.hom.app ((T.mapHomologicalComplex (.up ℤ)).obj K) ≫
        (T ⋙ R).mapDerivedCategoryFactors.inv.app K := by
  have hi : (Functor.mapHomologicalComplexCompIso (Iso.refl (T ⋙ R)) (.up ℤ)).hom.app K =
      𝟙 _ := by
    ext n : 1
    rfl
  rw [Functor.mapDerivedCategoryCompIso_hom_app_Q_obj]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ((congrArg (· ≫ _)
    ((congrArg DerivedCategory.Q.map hi).trans (DerivedCategory.Q.map_id _))).trans
      (Category.id_comp _)))

theorem compIso_inv_app_Q (T : A ⥤ B) (R : B ⥤ D)
    [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    (K : CochainComplex A ℤ) :
    (Functor.mapDerivedCategoryCompIso T R).inv.app (DerivedCategory.Q.obj K) =
      (T ⋙ R).mapDerivedCategoryFactors.hom.app K ≫
        R.mapDerivedCategoryFactors.inv.app ((T.mapHomologicalComplex (.up ℤ)).obj K) ≫
        R.mapDerivedCategory.map (T.mapDerivedCategoryFactors.inv.app K) := by
  rw [← cancel_epi ((Functor.mapDerivedCategoryCompIso T R).hom.app (DerivedCategory.Q.obj K)),
    Iso.hom_inv_id_app, compIso_app_Q]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc]
  erw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  rfl

section Square

variable {T : A ⥤ B} {R : B ⥤ D} {L : A ⥤ C} {S : C ⥤ D}
  [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]

/-- The derived form of a square on the image of a complex. -/
theorem square_app_Q (a : T ⋙ R ⟶ L ⋙ S) (K : CochainComplex A ℤ) :
    (square a).app (DerivedCategory.Q.obj K) =
      R.mapDerivedCategory.map (T.mapDerivedCategoryFactors.hom.app K) ≫
        R.mapDerivedCategoryFactors.hom.app ((T.mapHomologicalComplex (.up ℤ)).obj K) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex a (.up ℤ)).app K) ≫
        S.mapDerivedCategoryFactors.inv.app ((L.mapHomologicalComplex (.up ℤ)).obj K) ≫
        S.mapDerivedCategory.map (L.mapDerivedCategoryFactors.inv.app K) := by
  unfold square
  rw [NatTrans.comp_app, NatTrans.comp_app, compIso_app_Q, compIso_inv_app_Q,
    NatTrans.mapDerivedCategory_app_Q_obj]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]

/-- The derived form of a square, compared with the square of complexes. -/
theorem square_factors (a : T ⋙ R ⟶ L ⋙ S) (K : CochainComplex A ℤ) :
    (square a).app (DerivedCategory.Q.obj K) ≫
        S.mapDerivedCategory.map (L.mapDerivedCategoryFactors.hom.app K) ≫
        S.mapDerivedCategoryFactors.hom.app ((L.mapHomologicalComplex (.up ℤ)).obj K) =
      R.mapDerivedCategory.map (T.mapDerivedCategoryFactors.hom.app K) ≫
        R.mapDerivedCategoryFactors.hom.app ((T.mapHomologicalComplex (.up ℤ)).obj K) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex a (.up ℤ)).app K) := by
  rw [square_app_Q]
  simp only [Category.assoc]
  erw [← Functor.map_comp_assoc S.mapDerivedCategory (L.mapDerivedCategoryFactors.inv.app K),
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app,
    Category.comp_id]

/-- The derived form of an invertible square is invertible. -/
theorem square_isIso (a : T ⋙ R ⟶ L ⋙ S) [IsIso a] : IsIso (square a) := by
  have : IsIso (NatTrans.mapDerivedCategory a) := NatTrans.isIso_mapDerivedCategory _
  unfold square
  infer_instance

end Square

end Masullo.ADIV.PrimeComparison.HodgeTateBockstein
