module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsCompose_Exact

/-!
# Derived sections on a triangle of sites

Paper: Complete I.3.5.3.1, pp. 102–103. The diagram comparison needs the equality before décalage. We specialize the
argument of the private sectionsReindex_comp in PrismaticAOmega_PushComposition_Decalage to
the canonical reindexing isomorphisms.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADI.Scholze Masullo.Complete.EInfinity
open FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard

namespace PointwiseEta


open PullbackClosure PullbackFinal ProperPullback Stacks.DerivedFunctor FormalLeg
attribute [local instance 10000] directSheafify
attribute [local instance] pushModuleGrothendieck

variable {C B T : Type 1} [Category.{0} C] [Category.{0} B] [Category.{0} T]
    (J : GrothendieckTopology C) (K : GrothendieckTopology B) (N : GrothendieckTopology T)
    (A : Type 1) [CommRing A] (u : C ⥤ B) (v : B ⥤ T) (w : C ⥤ T)

/-- Restriction of diagrams of modules along a functor. -/
local notation "ρ" X:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) X

private theorem push_isKInjective [u.IsContinuous J K] [RepresentablyFlat u]
    (I : CochainComplex (Sheaf K (ModuleCat.{1} A)) ℤ) (hI : I.IsKInjective) :
    CochainComplex.IsKInjective
      (((u.sheafPushforwardContinuous (ModuleCat.{1} A) J K).mapHomologicalComplex (.up ℤ)).obj
        I) := by
  have := inverseImageLex J K A u
  let a := u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K
  have := a.isLeftAdjoint
  have := a.left_adjoint_additive
  exact CochainComplex.isKInjective_mapHomologicalComplex_of_exact _ _ a I

private theorem sections_isIso [u.IsContinuous J K] [RepresentablyFlat u] :
    IsIso (derivedComposite (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K)
      (sheafToPresheaf J (ModuleCat.{1} A))
      (sheafToPresheaf K (ModuleCat.{1} A) ⋙ (ρ u.op)) (Iso.refl _)) :=
  derivedComposite_isIso _ _ _ _ (push_isKInjective J K A u)

private theorem sectionsReindex_eq_reindex [u.IsContinuous J K] [RepresentablyFlat u]
    [IsIso (derivedComposite (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K)
      (sheafToPresheaf J (ModuleCat.{1} A))
      (sheafToPresheaf K (ModuleCat.{1} A) ⋙ (ρ u.op)) (Iso.refl _))]
    :
    sectionsReindex J K A u = exactReindex (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K)
      (sheafToPresheaf J (ModuleCat.{1} A)) (sheafToPresheaf K (ModuleCat.{1} A))
      (ρ u.op) (Iso.refl _) := sectionsReindex_eq J K A u

variable [u.IsContinuous J K] [v.IsContinuous K N] [w.IsContinuous J N]
    [RepresentablyFlat u] [RepresentablyFlat v] [RepresentablyFlat w] (e : u ⋙ v ≅ w)

theorem siteSections_triangle
    (X : DerivedCategory (Sheaf N (ModuleCat.{1} A))) :
    (sectionsReindex J N A w).hom.app X ≫
        (exactTransfer (ρ v.op) (ρ u.op) (ρ w.op) (reindexMap A u v w e)).app
          ((totalRightDerived (sheafToPresheaf N (ModuleCat.{1} A))).obj X) =
      (totalRightDerived (sheafToPresheaf J (ModuleCat.{1} A))).map
          ((derivedPushTriangle J K N A u v w e).hom.app X) ≫
        (sectionsReindex J K A u).hom.app ((derivedPush K N A v).obj X) ≫
          (ρ u.op).mapDerivedCategory.map ((sectionsReindex K N A v).hom.app X) := by
  have := sections_isIso J K A u
  have := sections_isIso K N A v
  have := sections_isIso J N A w
  rw [sectionsReindex_eq_reindex J K A u, sectionsReindex_eq_reindex K N A v,
    sectionsReindex_eq_reindex J N A w]
  have h (Y : Sheaf N (ModuleCat.{1} A)) :
      𝟙 _ ≫ (reindexMap A u v w e).app Y.obj =
      (sheafToPresheaf J (ModuleCat.{1} A)).map
        ((Functor.sheafPushforwardContinuousComp' e (ModuleCat.{1} A) J K N).inv.app Y) ≫
        𝟙 _ ≫ (ρ u.op).map (𝟙 _) := by
    refine (Category.id_comp _).trans (Eq.trans ?_ (congrArg (fun z => _ ≫ z)
      ((Category.id_comp _).trans (CategoryTheory.Functor.map_id _ _))).symm)
    refine Eq.trans ?_ (Category.comp_id _).symm
    apply NatTrans.ext
    funext c
    simp [reindexMap]
  exact exactReindex_comp (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K)
    (v.sheafPushforwardContinuous (ModuleCat.{1} A) K N)
    (w.sheafPushforwardContinuous (ModuleCat.{1} A) J N)
    (sheafToPresheaf J (ModuleCat.{1} A)) (sheafToPresheaf K (ModuleCat.{1} A))
    (sheafToPresheaf N (ModuleCat.{1} A)) (ρ u.op) (ρ v.op)
    (ρ w.op) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (Functor.sheafPushforwardContinuousComp' e (ModuleCat.{1} A) J K N) (reindexMap A u v w e)
    h (push_isKInjective J N A w) X

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
