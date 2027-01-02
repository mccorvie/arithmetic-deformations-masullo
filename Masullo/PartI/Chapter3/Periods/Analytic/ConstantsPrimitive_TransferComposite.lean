module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Transfer

/-!
# Separating direct image and change of coefficients

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Compute the same derived comparison by first changing site over the
smaller coefficient ring and then comparing the two rings.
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


private theorem siteTransfer_id (hP : AcyclicImage P G) (K : CochainComplex.Plus E) :
    G.mapCochainComplexPlusDerivedUnit.app (P.mapCochainComplexPlus.obj K) ≫
      (siteTransfer P G (P ⋙ G) (𝟙 _) hP).app K =
    (P ⋙ G).mapCochainComplexPlusDerivedUnit.app K := by
  rw [siteTransfer_fac]
  have he : (NatTrans.mapCochainComplexPlus (𝟙 (P ⋙ G))).app K = 𝟙 _ := by
    apply ObjectProperty.hom_ext
    ext n
    rfl
  rw [he, CategoryTheory.Functor.map_id, Category.id_comp]

theorem scalarTransfer_comp (e : L ⋙ P ⋙ G ⟶ H ⋙ W)
    (hp : AcyclicImage (L ⋙ P) G) (hP : AcyclicImage P G) (hL : AcyclicImage L (P ⋙ G)) :
    scalarTransfer (L ⋙ P) G H W e hp =
      Functor.whiskerLeft L.mapCochainComplexPlus (siteTransfer P G (P ⋙ G) (𝟙 _) hP) ≫
        scalarTransfer L (P ⋙ G) H W e hL := by
  apply transfer_ext (L ⋙ P) G _ hp
  intro K
  symm
  rw [NatTrans.comp_app, Functor.whiskerLeft_app, ← Category.assoc]
  erw [siteTransfer_id P G hP (L.mapCochainComplexPlus.obj K), scalarTransfer_fac]
  exact (scalarTransfer_fac (L ⋙ P) G H W e hp K).symm

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
