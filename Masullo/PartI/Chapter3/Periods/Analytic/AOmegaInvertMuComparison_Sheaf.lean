module

public import StacksFrontier.Algebra.Homology.DerivedCategory.PostcomposedTotalRightDerivedOfIso
public import Masullo.PartI.Chapter3.Periods.Analytic.AOmegaInvertMuComparison_Diagram
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalSpecializationAOmega
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
import Masullo.PartI.Chapter3.Periods.Analytic.AOmegaInvertMuComparison_Sheaf_Imports

/-!
# Localization of décalage on sheaves

Paper: Complete, Theorem I.3.5.3.2, p. 103. The calculation is on the
diagram of derived sections. Localization commutes with sheafification
because restriction of scalars takes sheaves to sheaves.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.InvertMu

open CategoryTheory CategoryTheory.Limits Stacks.DerivedFunctor
open Stacks.Cohomology.SiteCohomologyPresheaf
attribute [local instance] HasDerivedCategory.standard

section

variable {M N : Type 2} [Category.{1} M] [Category.{1} N] [Abelian M] [Abelian N]

/-- An isomorphism of exact functors induces an isomorphism on derived categories. -/
def derivedIso (F G : M ⥤ N) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (e : F ≅ G) :
    F.mapDerivedCategory ≅ G.mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso M (.up ℤ))
    (DerivedCategory.Q ⋙ F.mapDerivedCategory) (DerivedCategory.Q ⋙ G.mapDerivedCategory) _ _
    (F.mapDerivedCategoryFactors ≪≫
      Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e (.up ℤ)) DerivedCategory.Q ≪≫
      G.mapDerivedCategoryFactors.symm)

/-- Characterizing evaluation of `derivedIso` on `DerivedCategory.Q.obj K`. -/
theorem derivedIso_hom_app_Q (F G : M ⥤ N) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (e : F ≅ G)
    (K : CochainComplex M ℤ) :
    (derivedIso F G e).hom.app (DerivedCategory.Q.obj K) =
      F.mapDerivedCategoryFactors.hom.app K ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex e.hom (.up ℤ)).app K) ≫
        G.mapDerivedCategoryFactors.inv.app K := by
  dsimp only [derivedIso]
  rw [Localization.liftNatIso_hom, Localization.liftNatTrans_app]
  erw [Localization.Lifting.compLeft_iso, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Category.comp_id]
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app]
  rfl

private def retraction [IsGrothendieckAbelian.{1} M]
    (F : M ⥤ N) (G : N ⥤ M) [F.Additive] [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (e : F ⋙ G ≅ 𝟭 M) :
    totalRightDerived F ⋙ G.mapDerivedCategory ≅ 𝟭 _ := by
  let W := HomotopyCategory.quasiIso M (.up ℤ)
  let H := 𝟭 M
  have := Functor.isRightDerivedFunctor_of_inverts W H.mapDerivedCategory
    H.mapDerivedCategoryFactorsh
  exact totalRightDerivedMapDerivedCategoryIsoOfIso F G H e ≪≫
    Functor.rightDerivedUnique (totalRightDerived H) H.mapDerivedCategory
      ((homotopyMap H).totalRightDerivedUnit DerivedCategory.Qh W)
      H.mapDerivedCategoryFactorsh.inv W ≪≫ Functor.mapDerivedCategoryIdIso M

end

section

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
  {R : Type 1} [CommRing R] (c : R)
  (S : Type 1) [CommRing S] [Algebra R S] [IsLocalization.Away c S]

local instance grothendieckModules :
    IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} R)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J _

/-- The sheaf décalage formula of BMS Definition 9.1, with reindexing on
both sides of the small diagram functor as in the analytic construction. -/
@[expose] def sheafDecalage : DerivedCategory (Sheaf J (ModuleCat.{1} R)) ⥤
    DerivedCategory (Sheaf J (ModuleCat.{1} R)) := by
  let i := (Functor.whiskeringLeft (AsSmall.{1} Cᵒᵖ) Cᵒᵖ (ModuleCat.{1} R)).obj AsSmall.down
  let r := (Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1} R)).obj AsSmall.up
  exact totalRightDerived (sheafToPresheaf J _) ⋙ i.mapDerivedCategory ⋙
    derivedEtaDiagram (AsSmall.{1} Cᵒᵖ) c ⋙ r.mapDerivedCategory ⋙
    (presheafToSheaf J _).mapDerivedCategory

include c in
/-- Scalar extension to a localization is left exact. -/
theorem localizationLex :
    PreservesFiniteLimits (ModuleCat.extendScalars.{1,1,1} (algebraMap R S)) :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat S (Submonoid.powers c)))

/-- Exact scalar extension on sheaves along the localization. -/
@[expose] def localizeSheaf : DerivedCategory (Sheaf J (ModuleCat.{1} R)) ⥤
    DerivedCategory (Sheaf J (ModuleCat.{1} S)) := by
  let E := ModuleCat.extendScalars.{1,1,1} (algebraMap R S)
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).isLeftAdjoint
  have := localizationLex c S
  have : PreservesFiniteLimits ((Functor.whiskeringRight Cᵒᵖ _ _).obj E) :=
    ⟨fun _ => by unfold E; infer_instance⟩
  exact (Sheaf.composeAndSheafify J E).mapDerivedCategory

private def localizePresheaf (B : Type 1) [Category.{0} B] :
    DerivedCategory (B ⥤ ModuleCat.{1} R) ⥤ DerivedCategory (B ⥤ ModuleCat.{1} S) := by
  have := localizationLex c S
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).isLeftAdjoint
  let V := (Functor.whiskeringRight B _ _).obj
    (ModuleCat.extendScalars.{1,1,1} (algebraMap R S))
  have : PreservesFiniteLimits V := ⟨fun _ => by unfold V; infer_instance⟩
  exact V.mapDerivedCategory

private def switchSheafification :
    (presheafToSheaf J (ModuleCat.{1} R)).mapDerivedCategory ⋙ localizeSheaf J c S ≅
      localizePresheaf c S Cᵒᵖ ⋙ (presheafToSheaf J (ModuleCat.{1} S)).mapDerivedCategory := by
  let E := ModuleCat.extendScalars.{1,1,1} (algebraMap R S)
  let V := (Functor.whiskeringRight Cᵒᵖ _ _).obj E
  have := localizationLex c S
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).isLeftAdjoint
  have : PreservesFiniteLimits V := ⟨fun _ => by unfold V E; infer_instance⟩
  exact Functor.mapDerivedCategoryCompIso (presheafToSheaf J _) (Sheaf.composeAndSheafify J E) ≪≫
    derivedIso _ _ (presheafToSheafCompComposeAndSheafifyIso J E) ≪≫
    (Functor.mapDerivedCategoryCompIso V (presheafToSheaf J _)).symm

private def switchRestriction (B : Type 1) [Category.{0} B] :
    ((Functor.whiskeringLeft B (AsSmall.{1} B) (ModuleCat.{1} R)).obj
      AsSmall.up).mapDerivedCategory ⋙ localizePresheaf c S B ≅
    localizeDiagram (AsSmall.{1} B) c S ⋙
      ((Functor.whiskeringLeft B (AsSmall.{1} B) (ModuleCat.{1} S)).obj
        AsSmall.up).mapDerivedCategory := by
  let E := ModuleCat.extendScalars.{1,1,1} (algebraMap R S)
  let V := (Functor.whiskeringRight B _ _).obj E
  let W := (Functor.whiskeringRight (AsSmall.{1} B) _ _).obj E
  let i := (Functor.whiskeringLeft B (AsSmall.{1} B) (ModuleCat.{1} R)).obj AsSmall.up
  let j := (Functor.whiskeringLeft B (AsSmall.{1} B) (ModuleCat.{1} S)).obj AsSmall.up
  have := localizationLex c S
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).isLeftAdjoint
  have : PreservesFiniteLimits V := ⟨fun _ => by unfold V E; infer_instance⟩
  have : PreservesFiniteLimits W := ⟨fun _ => by unfold W E; infer_instance⟩
  exact Functor.mapDerivedCategoryCompIso i V ≪≫ (Functor.mapDerivedCategoryCompIso W j).symm

private def reindexIso (B : Type 1) [Category.{0} B] (A : Type 1) [CommRing A] :
    ((Functor.whiskeringLeft (AsSmall.{1} B) B (ModuleCat.{1} A)).obj
      AsSmall.down).mapDerivedCategory ⋙
      ((Functor.whiskeringLeft B (AsSmall.{1} B) (ModuleCat.{1} A)).obj
        AsSmall.up).mapDerivedCategory ≅ 𝟭 _ :=
  Functor.mapDerivedCategoryCompIso _ _ ≪≫ Functor.mapDerivedCategoryIdIso _

private def removeEta :
    let r := (Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1} R)).obj AsSmall.up
    let G := r.mapDerivedCategory ⋙ (presheafToSheaf J _).mapDerivedCategory ⋙ localizeSheaf J c S
    derivedEtaDiagram (AsSmall.{1} Cᵒᵖ) c ⋙ G ≅ G := by
  intro r G
  let t := (Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1} S)).obj AsSmall.up
  let H := t.mapDerivedCategory ⋙ (presheafToSheaf J _).mapDerivedCategory
  let e : G ≅ localizeDiagram (AsSmall.{1} Cᵒᵖ) c S ⋙ H :=
    Functor.isoWhiskerLeft r.mapDerivedCategory (switchSheafification J c S) ≪≫
      Functor.isoWhiskerRight (switchRestriction c S Cᵒᵖ) (presheafToSheaf J _).mapDerivedCategory
  exact Functor.isoWhiskerLeft (derivedEtaDiagram _ c) e ≪≫
    Functor.isoWhiskerRight (diagramIso _ c S) H ≪≫ e.symm

/-- Paper: Complete, Theorem I.3.5.3.2, p. 103. The sheaf comparison is
natural on the entire unbounded derived category. -/
def sheafIso :
    sheafDecalage J c ⋙ localizeSheaf J c S ≅ localizeSheaf J c S := by
  let i := (Functor.whiskeringLeft (AsSmall.{1} Cᵒᵖ) Cᵒᵖ (ModuleCat.{1} R)).obj AsSmall.down
  let F := totalRightDerived (sheafToPresheaf J (ModuleCat.{1} R))
  let G := (presheafToSheaf J (ModuleCat.{1} R)).mapDerivedCategory
  let H := localizeSheaf J c S
  let e : F ⋙ G ≅ 𝟭 _ := retraction _ _ (asIso (sheafificationAdjunction J _).counit)
  exact Functor.isoWhiskerLeft (F ⋙ i.mapDerivedCategory) (removeEta J c S) ≪≫
    Functor.isoWhiskerLeft F (Functor.isoWhiskerRight (reindexIso Cᵒᵖ R) (G ⋙ H)) ≪≫
    Functor.isoWhiskerRight e H

/-- Formula for removal on sheaves, recording the final derived retraction. -/
theorem sheafIso_formula :
    let E := ModuleCat.extendScalars.{1,1,1} (algebraMap R S)
    let V := (Functor.whiskeringRight Cᵒᵖ _ _).obj E
    let W := (Functor.whiskeringRight (AsSmall.{1} Cᵒᵖ) _ _).obj E
    have := localizationLex c S
    have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).isLeftAdjoint
    have : PreservesFiniteLimits V := ⟨fun _ => by unfold V E; infer_instance⟩
    have : PreservesFiniteLimits W := ⟨fun _ => by unfold W E; infer_instance⟩
    let i := (Functor.whiskeringLeft (AsSmall.{1} Cᵒᵖ) Cᵒᵖ (ModuleCat.{1} R)).obj AsSmall.down
    let r := (Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1} R)).obj AsSmall.up
    let t := (Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1} S)).obj AsSmall.up
    let F := totalRightDerived (sheafToPresheaf J (ModuleCat.{1} R))
    let G := (presheafToSheaf J (ModuleCat.{1} R)).mapDerivedCategory
    let H := localizeSheaf J c S
    let swSh : G ⋙ H ≅ V.mapDerivedCategory ⋙ (presheafToSheaf J (ModuleCat.{1} S)).mapDerivedCategory :=
      Functor.mapDerivedCategoryCompIso (presheafToSheaf J _) (Sheaf.composeAndSheafify J E) ≪≫
        derivedIso _ _ (presheafToSheafCompComposeAndSheafifyIso J E) ≪≫
        (Functor.mapDerivedCategoryCompIso V (presheafToSheaf J _)).symm
    let swRes : r.mapDerivedCategory ⋙ V.mapDerivedCategory ≅
        localizeDiagram (AsSmall.{1} Cᵒᵖ) c S ⋙ t.mapDerivedCategory :=
      Functor.mapDerivedCategoryCompIso r V ≪≫ (Functor.mapDerivedCategoryCompIso W t).symm
    let sw : r.mapDerivedCategory ⋙ G ⋙ H ≅
        localizeDiagram (AsSmall.{1} Cᵒᵖ) c S ⋙ t.mapDerivedCategory ⋙
          (presheafToSheaf J (ModuleCat.{1} S)).mapDerivedCategory :=
      Functor.isoWhiskerLeft r.mapDerivedCategory swSh ≪≫
        Functor.isoWhiskerRight swRes (presheafToSheaf J _).mapDerivedCategory
    let rem : derivedEtaDiagram (AsSmall.{1} Cᵒᵖ) c ⋙ r.mapDerivedCategory ⋙ G ⋙ H ≅
        r.mapDerivedCategory ⋙ G ⋙ H :=
      Functor.isoWhiskerLeft (derivedEtaDiagram _ c) sw ≪≫
        Functor.isoWhiskerRight (diagramIso _ c S)
          (t.mapDerivedCategory ⋙ (presheafToSheaf J (ModuleCat.{1} S)).mapDerivedCategory) ≪≫
        sw.symm
    let ridx : i.mapDerivedCategory ⋙ r.mapDerivedCategory ≅ 𝟭 _ :=
      Functor.mapDerivedCategoryCompIso _ _ ≪≫ Functor.mapDerivedCategoryIdIso _
    let retract {M N : Type 2} [Category.{1} M] [Category.{1} N] [Abelian M] [Abelian N]
        [IsGrothendieckAbelian.{1} M]
        (F : M ⥤ N) (G : N ⥤ M) [F.Additive] [G.Additive]
        [PreservesFiniteLimits G] [PreservesFiniteColimits G] (e : F ⋙ G ≅ 𝟭 M) :
        totalRightDerived F ⋙ G.mapDerivedCategory ≅ 𝟭 _ := by
      let W := HomotopyCategory.quasiIso M (.up ℤ)
      let H := 𝟭 M
      have := Functor.isRightDerivedFunctor_of_inverts W H.mapDerivedCategory
        H.mapDerivedCategoryFactorsh
      exact totalRightDerivedMapDerivedCategoryIsoOfIso F G H e ≪≫
        Functor.rightDerivedUnique (totalRightDerived H) H.mapDerivedCategory
          ((homotopyMap H).totalRightDerivedUnit DerivedCategory.Qh W)
          H.mapDerivedCategoryFactorsh.inv W ≪≫ Functor.mapDerivedCategoryIdIso M
    let e := retract (sheafToPresheaf J (ModuleCat.{1} R)) (presheafToSheaf J _)
      (asIso (sheafificationAdjunction J _).counit)
    sheafIso J c S =
      Functor.isoWhiskerLeft (F ⋙ i.mapDerivedCategory) rem ≪≫
        Functor.isoWhiskerLeft F (Functor.isoWhiskerRight ridx (G ⋙ H)) ≪≫
        Functor.isoWhiskerRight e H := by
  rfl

end

section

variable {M N : Type 2} [Category.{1} M] [Category.{1} N] [Abelian M] [Abelian N]

/-- When an isomorphism between exact functors is the identity on every object, the induced
isomorphism on derived categories is the identity. -/
theorem derivedIso_eq_refl (F : M ⥤ N) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (e : F ≅ F) (he : ∀ X, e.hom.app X = 𝟙 (F.obj X)) :
    derivedIso F F e = Iso.refl F.mapDerivedCategory := by
  ext1
  apply Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso M (.up ℤ))
  intro K
  dsimp only [derivedIso, Iso.refl_hom, NatTrans.id_app]
  rw [Localization.liftNatIso_hom, Localization.liftNatTrans_app]
  have heK : (NatIso.mapHomologicalComplex e (.up ℤ)).hom.app K = 𝟙 _ := by
    ext n
    exact he (K.X n)
  simp only [Iso.trans_hom, Functor.isoWhiskerRight_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.whiskerRight_app]
  rw [heK, CategoryTheory.Functor.map_id]
  dsimp only [Functor.comp_obj]
  rw [Category.id_comp, Iso.hom_inv_id_app]
  dsimp only [Functor.comp_obj]
  rw [Category.id_comp, Iso.hom_inv_id_app]
  rfl

end

end Masullo.Foundations.PrismaticSite.AOmega.InvertMu
