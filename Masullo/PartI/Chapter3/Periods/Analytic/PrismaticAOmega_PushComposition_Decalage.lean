module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_FormalSections_Functoriality
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PushComposition_Eta
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PushComposition_Paste

/-!
# Décalage and composition of direct images

Paper: Complete, Theorem I.3.5.3.1, p. 102. The comparison of sheafified décalage with derived
direct images respects composition of site maps. The only input not visible from the interface of
the comparison is the definition of the reindexing of derived sections.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg

open CategoryTheory CategoryTheory.Limits DerivedCategory Stacks.DerivedFunctor
open PullbackClosure PullbackFinal ProperPullback PushComposition Masullo.ADI.Scholze
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 10000] directSheafify

local instance pushModuleGrothendieck {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
    (A : Type 1) [CommRing A] : IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J _

section

variable {C B T : Type 1} [Category.{0} C] [Category.{0} B] [Category.{0} T]
    (J : GrothendieckTopology C) (K : GrothendieckTopology B) (N : GrothendieckTopology T)
    (A : Type 1) [CommRing A] (x : A) (u : C ⥤ B) (v : B ⥤ T) (w : C ⥤ T)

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

private theorem leta_inverts : Inverts A (leta x) := fun S _ => etaDiagram_inverts S x

private theorem presheafEtaReindex_eq_derived : presheafEtaReindex A x u =
    derivedPresheafReindex A u (leta x) (leta_inverts A x) := by
  exact (presheafEtaReindex_eq A x u).trans
    (congrArg (derivedPresheafPaste A u (leta x) (leta_inverts A x)) (derivedEtaReindex_eq A x _))

private theorem sectionsReindex_eq_reindex [u.IsContinuous J K] [RepresentablyFlat u]
    [IsIso (derivedComposite (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K)
      (sheafToPresheaf J (ModuleCat.{1} A))
      (sheafToPresheaf K (ModuleCat.{1} A) ⋙ (ρ u.op)) (Iso.refl _))]
    (h : SectionsReindexEq J K A u) :
    sectionsReindex J K A u = exactReindex (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K)
      (sheafToPresheaf J (ModuleCat.{1} A)) (sheafToPresheaf K (ModuleCat.{1} A))
      (ρ u.op) (Iso.refl _) := h

variable [u.IsContinuous J K] [v.IsContinuous K N] [w.IsContinuous J N]
    [RepresentablyFlat u] [RepresentablyFlat v] [RepresentablyFlat w] (e : u ⋙ v ≅ w)

private theorem sectionsReindex_comp (hu : SectionsReindexEq J K A u)
    (hv : SectionsReindexEq K N A v) (hw : SectionsReindexEq J N A w)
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
  rw [sectionsReindex_eq_reindex J K A u hu, sectionsReindex_eq_reindex K N A v hv,
    sectionsReindex_eq_reindex J N A w hw]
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

omit [u.IsContinuous J K] [v.IsContinuous K N] [w.IsContinuous J N]
    [RepresentablyFlat u] [RepresentablyFlat v] [RepresentablyFlat w] in
private theorem presheafEtaReindex_comp (X : DerivedCategory (Tᵒᵖ ⥤ ModuleCat.{1} A)) :
    (presheafEtaReindex A x w).hom.app X ≫
        (exactTransfer (ρ v.op) (ρ u.op) (ρ w.op) (reindexMap A u v w e)).app
          ((presheafEta T A x).obj X) =
      (presheafEta C A x).map
          ((exactTransfer (ρ v.op) (ρ u.op) (ρ w.op) (reindexMap A u v w e)).app X) ≫
        (presheafEtaReindex A x u).hom.app ((ρ v.op).mapDerivedCategory.obj X) ≫
          (ρ u.op).mapDerivedCategory.map ((presheafEtaReindex A x v).hom.app X) := by
  rw [presheafEtaReindex_eq_derived, presheafEtaReindex_eq_derived,
    presheafEtaReindex_eq_derived]
  have h := NatTrans.congr_app (derivedPresheafReindex_comp A u v w e (leta x)
    (leta_inverts A x)) X
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp,
    Category.comp_id] at h
  exact h

/-- Paper: Complete, Theorem I.3.5.3.1, p. 102. Décalage commutes with derived direct images
compatibly with composition of site maps. The three hypotheses only unfold the definition of the
reindexing of derived sections. -/
theorem etaPushComposition (hu : SectionsReindexEq J K A u) (hv : SectionsReindexEq K N A v)
    (hw : SectionsReindexEq J N A w) : EtaPushComposition J K N A x u v w e := by
  intro X
  have h := pushAt_comp (derivedSheafificationAdj J A) (derivedSheafificationAdj K A)
    (derivedSheafificationAdj N A) (sectionsReindex J K A u) (sectionsReindex K N A v)
    (sectionsReindex J N A w) (derivedPushTriangle J K N A u v w e).hom
    (exactTransfer (ρ v.op) (ρ u.op) (ρ w.op) (reindexMap A u v w e))
    (presheafEtaReindex A x u) (presheafEtaReindex A x v) (presheafEtaReindex A x w)
    (sectionsReindex_comp J K N A u v w e hu hv hw) (presheafEtaReindex_comp A x u v w e) X
  rw [sheafifiedEtaPush_app, sheafifiedEtaPush_app, sheafifiedEtaPush_app]
  exact h

end

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg
