module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_TransferComposite

/-!
# Factorization on ordinary cohomology coefficients

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The degree-zero comparison of coefficient objects is compatible with
separating direct image and change of coefficients.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits ConstantsArrow DerivedCategory.Plus
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable
  {C E D M N : Type 2} [Category.{1} C] [Category.{1} E] [Category.{1} D]
  [Category.{1} M] [Category.{1} N]
  [Abelian C] [Abelian E] [Abelian D] [Abelian M] [Abelian N]
  [EnoughInjectives C] [EnoughInjectives E] [EnoughInjectives D]
  (P : E ⥤ C) [P.Additive] (L : D ⥤ E) [L.Additive] (G : C ⥤ M) [G.Additive]
  (H : D ⥤ N) [H.Additive] (W : N ⥤ M) [W.Additive]
  [PreservesFiniteLimits W] [PreservesFiniteColimits W]


theorem singleMap_comp {X : C} {Y : D} (a : X ⟶ P.obj (L.obj Y)) :
    singleMap (L ⋙ P) a = singleMap P a ≫
      P.mapCochainComplexPlus.map (singleMap L (Y := Y) (𝟙 (L.obj Y))) := by
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.Hom.ext
  funext j
  by_cases hj : j = 0
  · subst j
    change (singleMap (L ⋙ P) a).hom.f 0 = (singleMap P a).hom.f 0 ≫
      P.map ((singleMap L (Y := Y) (𝟙 (L.obj Y))).hom.f 0)
    erw [singleMap_zero, singleMap_zero, singleMap_zero, P.map_id, Category.comp_id]
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 X j hj).eq_of_src _ _

theorem scalarArrow_comp (e : L ⋙ P ⋙ G ⟶ H ⋙ W)
    (hp : AcyclicImage (L ⋙ P) G) (hP : AcyclicImage P G) (hL : AcyclicImage L (P ⋙ G))
    {X : C} {Y : D} (a : X ⟶ P.obj (L.obj Y)) :
    scalarArrow (L ⋙ P) G H W e hp a =
      siteArrow P G (P ⋙ G) (𝟙 _) hP a ≫
        scalarArrow L (P ⋙ G) H W e hL (Y := Y) (𝟙 (L.obj Y)) := by
  have hn := (siteTransfer P G (P ⋙ G) (𝟙 _) hP).naturality
    (singleMap L (Y := Y) (𝟙 (L.obj Y)))
  simp only [Functor.comp_map] at hn
  rw [scalarArrow, scalarTransfer_comp P L G H W e hp hP hL, singleMap_comp,
    Q.map_comp, G.rightDerivedFunctorPlus.map_comp, NatTrans.comp_app, Functor.whiskerLeft_app]
  erw [Category.assoc, ← Category.assoc _ _ ((scalarTransfer L (P ⋙ G) H W e hL).app _), hn]
  unfold siteArrow scalarArrow
  erw [Category.assoc, Category.assoc]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
