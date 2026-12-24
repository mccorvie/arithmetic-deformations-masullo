module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Transfer

/-!
# Naturality of the comparison with simultaneous changes of site and scalars
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly

open CategoryTheory CategoryTheory.Limits Opposite ConstantsArrow
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

open DerivedCategory.Plus

variable
  {C : Type 2} {D : Type 2} {C' : Type 2} {D' : Type 2} {M : Type 2} {N : Type 2}
  [Category.{1} C] [Category.{1} D] [Category.{1} C'] [Category.{1} D'] [Category.{1} M] [Category.{1} N]
  [Abelian C] [Abelian D] [Abelian C'] [Abelian D'] [Abelian M] [Abelian N]
  [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives C'] [EnoughInjectives D']
  (P : D ⥤ C) [P.Additive] (P' : D' ⥤ C') [P'.Additive]
  (U : C' ⥤ C) [U.Additive] (V : D' ⥤ D) [V.Additive]
  (G : C ⥤ M) [G.Additive] (G' : C' ⥤ M) [G'.Additive]
  (H : D ⥤ N) [H.Additive] (H' : D' ⥤ N) [H'.Additive]
  (W : N ⥤ M) [W.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W]
  (e : P ⋙ G ⟶ H ⋙ W) (e' : P' ⋙ G' ⟶ H' ⋙ W)
  (b : U ⋙ G ⟶ G') (d : V ⋙ H ⟶ H')
  (s : P' ⋙ U ⟶ V ⋙ P)

private theorem ordinarySquare
    (hw : ∀ Y, b.app (P'.obj Y) ≫ e'.app Y =
      G.map (s.app Y) ≫ e.app (V.obj Y) ≫ W.map (d.app Y))
    (K : CochainComplex.Plus D') :
    b.mapCochainComplexPlus.app (P'.mapCochainComplexPlus.obj K) ≫
      e'.mapCochainComplexPlus.app K =
    G.mapCochainComplexPlus.map (s.mapCochainComplexPlus.app K) ≫
      e.mapCochainComplexPlus.app (V.mapCochainComplexPlus.obj K) ≫
        W.mapCochainComplexPlus.map (d.mapCochainComplexPlus.app K) := by
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.Hom.ext
  funext n
  exact hw (K.obj.X n)

private theorem transferSquare
    (hp : AcyclicImage P G) (hp' : AcyclicImage P' G') (hu : AcyclicImage U G)
    (hv : AcyclicImage V H) (hpu : AcyclicImage (P' ⋙ U) G)
    (hw : ∀ Y, b.app (P'.obj Y) ≫ e'.app Y =
      G.map (s.app Y) ≫ e.app (V.obj Y) ≫ W.map (d.app Y)) :
    (Functor.whiskerLeft P'.mapCochainComplexPlus (siteTransfer U G G' b hu) ≫
      scalarTransfer P' G' H' W e' hp') =
    (Functor.whiskerRight s.mapCochainComplexPlus (Q ⋙ G.rightDerivedFunctorPlus) ≫
      Functor.whiskerLeft V.mapCochainComplexPlus (scalarTransfer P G H W e hp) ≫
        Functor.whiskerRight (siteTransfer V H H' d hv) W.mapDerivedCategoryPlus) := by
  apply transfer_ext (P' ⋙ U) G (H'.rightDerivedFunctorPlus ⋙ W.mapDerivedCategoryPlus) hpu
  intro K
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  erw [siteTransfer_fac_assoc U G G' b hu (P'.mapCochainComplexPlus.obj K),
    scalarTransfer_fac P' G' H' W e' hp' K,
    ← G.mapCochainComplexPlusDerivedUnit.naturality_assoc (s.mapCochainComplexPlus.app K),
    scalarTransfer_fac_assoc P G H W e hp (V.mapCochainComplexPlus.obj K)]
  dsimp only [Functor.comp_map]
  erw [← Category.assoc, ← Q.map_comp, ordinarySquare P P' U V G G' H H' W e e' b d s hw,
    Q.map_comp, Q.map_comp, Category.assoc, Category.assoc]
  erw [← W.mapDerivedCategoryPlus.map_comp, siteTransfer_fac,
    W.mapDerivedCategoryPlus.map_comp (Q.map (d.mapCochainComplexPlus.app K)),
    (factors W).hom.naturality_assoc (d.mapCochainComplexPlus.app K)]
  rfl


variable {X : C} {X' : C'} {Y : D} {Y' : D'}
  (a : X ⟶ P.obj Y) (a' : X' ⟶ P'.obj Y') (u : X ⟶ U.obj X') (v : Y ⟶ V.obj Y')

private theorem singleSquare (w : u ≫ U.map a' ≫ s.app Y' = a ≫ P.map v) :
    singleMap U u ≫ U.mapCochainComplexPlus.map (singleMap P' a') ≫
      s.mapCochainComplexPlus.app ((inDegreeZero _).obj Y') =
    singleMap P a ≫ P.mapCochainComplexPlus.map (singleMap V v) := by
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i = 0
  · subst i
    change (singleMap U u).hom.f 0 ≫ U.map ((singleMap P' a').hom.f 0) ≫ s.app Y' =
      (singleMap P a).hom.f 0 ≫ P.map ((singleMap V v).hom.f 0)
    erw [singleMap_zero, singleMap_zero, singleMap_zero, singleMap_zero]
    exact w
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 X i hi).eq_of_src _ _

/-- A commuting square of coefficient maps gives the corresponding
square of derived sections. Only acyclicity for sections is needed on
the two vertical direct images. -/
theorem sectionsSquare
    (hp : AcyclicImage P G) (hp' : AcyclicImage P' G') (hu : AcyclicImage U G)
    (hv : AcyclicImage V H) (hpu : AcyclicImage (P' ⋙ U) G)
    (hw : ∀ Z, b.app (P'.obj Z) ≫ e'.app Z =
      G.map (s.app Z) ≫ e.app (V.obj Z) ≫ W.map (d.app Z))
    (w : u ≫ U.map a' ≫ s.app Y' = a ≫ P.map v) :
    siteArrow U G G' b hu u ≫ scalarArrow P' G' H' W e' hp' a' =
      scalarArrow P G H W e hp a ≫ W.mapDerivedCategoryPlus.map (siteArrow V H H' d hv v) := by
  have t := NatTrans.congr_app
    (transferSquare P P' U V G G' H H' W e e' b d s hp hp' hu hv hpu hw) ((inDegreeZero _).obj Y')
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at t
  unfold siteArrow scalarArrow
  erw [Category.assoc, W.mapDerivedCategoryPlus.map_comp, Category.assoc]
  erw [← (siteTransfer U G G' b hu).naturality_assoc (singleMap P' a'),
    ← (scalarTransfer P G H W e hp).naturality_assoc (singleMap V v), t]
  dsimp only [Functor.comp_map]
  erw [← G.rightDerivedFunctorPlus.map_comp_assoc, ← Q.map_comp, ←
    G.rightDerivedFunctorPlus.map_comp_assoc, ← Q.map_comp, Category.assoc,
    singleSquare P P' U V s a a' u v w,
    Q.map_comp, G.rightDerivedFunctorPlus.map_comp, Category.assoc]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
