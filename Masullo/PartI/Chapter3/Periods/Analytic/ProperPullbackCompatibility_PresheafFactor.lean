module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_Decalage_Diagram
import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_PresheafFactor_Imports

/-!
# Localized décalage on presheaves

Paper: Complete I.3.5.3.2, p. 104. Reindexing the localized diagram
comparison requires both changes of indexing universe.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ProperPullback

open CategoryTheory CategoryTheory.Limits Opposite
open Stacks.DerivedFunctor Stacks.Cohomology.SiteCohomologyPresheaf
open Masullo.ADI.Scholze

attribute [local instance] HasDerivedCategory.standard

section DischargeDiagramSheaf

variable {R : Type 1} [CommRing R] (c : R)
  (S : Type 1) [CommRing S] [Algebra R S] [IsLocalization.Away c S]

local instance wittPresheafExtend :
    (ModuleCat.extendScalars.{1,1,1} (algebraMap R S)).Additive :=
  (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).left_adjoint_additive

/-- `InvertMu.diagramIso` equals `diagramIsoModel` unconditionally. -/
private theorem diagramIsoEq_unconditional (D : Type 1) [SmallCategory D] :
    DiagramIsoEq D c S := by
  unfold DiagramIsoEq
  apply Iso.ext
  apply Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso (D ⥤ ModuleCat.{1} R) (.up ℤ))
  intro K
  have h1 := InvertMu.diagramIso_hom_app_Q D c S K
  have h2 : (diagramIsoModel D c S).hom.app (DerivedCategory.Q.obj K) =
      let E := ModuleCat.extendScalars.{1,1,1} (algebraMap R S)
      have := InvertMu.localizationLex c S
      have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).isLeftAdjoint
      let V := (Functor.whiskeringRight D _ _).obj E
      have : PreservesFiniteLimits V := ⟨fun _ => by unfold V E; infer_instance⟩
      let eD : DerivedCategory.Q ⋙ derivedEtaDiagram D c ≅ etaDiagram D c ⋙ DerivedCategory.Q :=
        Localization.fac _ (etaDiagram_inverts D c) DerivedCategory.Q
      V.mapDerivedCategory.map (eD.hom.app K) ≫
        V.mapDerivedCategoryFactors.hom.app ((etaDiagram D c).obj K) ≫
        DerivedCategory.Q.map ((strictDiagramIsoModel D c S).hom.app K) ≫
        V.mapDerivedCategoryFactors.inv.app ((resolveModel D).obj K) ≫
        V.mapDerivedCategory.map ((resolveIsoModel D).hom.app K) := by
    dsimp only [diagramIsoModel]
    rw [Localization.liftNatIso_hom, Localization.liftNatTrans_app]
    erw [Localization.Lifting.compLeft_iso, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
      Category.id_comp, Category.comp_id]
    simp only [Iso.trans_hom, NatTrans.comp_app,
      Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
      Functor.whiskerLeft_app]
    rfl
  exact h1.trans h2.symm


private theorem sheafIsoEq_unconditional {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) :
    SheafIsoEq J c S :=
  InvertMu.sheafIso_formula J c S

end DischargeDiagramSheaf

section Reindex

variable {R : Type 1} [CommRing R] (c : R)
  (S : Type 1) [CommRing S] [Algebra R S] [IsLocalization.Away c S]

local instance sheafB2ExtendAdditive :
    (ModuleCat.extendScalars.{1,1,1} (algebraMap R S)).Additive :=
  (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).left_adjoint_additive

local instance sheafB2Groth {D : Type 1} [Category.{0} D] (T : GrothendieckTopology D)
    (A : Type 1) [CommRing A] : IsGrothendieckAbelian.{1} (Sheaf T (ModuleCat.{1} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} T _

/-- Commutation of presheaf reindexing along `u.op` with `localizePresheafModel`. -/
@[expose] def switchPresheafPull {C B : Type 1} [Category.{0} C] [Category.{0} B]
    (u : C ⥤ B) :
    ((Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ (ModuleCat.{1} R)).obj u.op).mapDerivedCategory ⋙
        localizePresheafModel c S Cᵒᵖ ≅
      localizePresheafModel c S Bᵒᵖ ⋙
        ((Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ (ModuleCat.{1} S)).obj u.op).mapDerivedCategory := by
  let E := ModuleCat.extendScalars.{1,1,1} (algebraMap R S)
  let VC := (Functor.whiskeringRight Cᵒᵖ _ _).obj E
  let VB := (Functor.whiskeringRight Bᵒᵖ _ _).obj E
  let RR := (Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ (ModuleCat.{1} R)).obj u.op
  let RS := (Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ (ModuleCat.{1} S)).obj u.op
  have := InvertMu.localizationLex c S
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).isLeftAdjoint
  have : PreservesFiniteLimits VC := ⟨fun _ => by unfold VC E; infer_instance⟩
  have : PreservesFiniteLimits VB := ⟨fun _ => by unfold VB E; infer_instance⟩
  exact Functor.mapDerivedCategoryCompIso RR VC ≪≫ (Functor.mapDerivedCategoryCompIso VB RS).symm

/-- Removal of presheaf décalage after localizing presheaves at `c`. -/
@[expose] def presheafRemoveEta (C : Type 1) [Category.{0} C] :
    presheafEta C R c ⋙ localizePresheafModel c S Cᵒᵖ ≅ localizePresheafModel c S Cᵒᵖ :=
  let i := (Functor.whiskeringLeft (AsSmall.{1} Cᵒᵖ) Cᵒᵖ (ModuleCat.{1} R)).obj AsSmall.down
  let t := (Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1} S)).obj AsSmall.up
  Functor.isoWhiskerLeft (i.mapDerivedCategory ⋙ derivedEtaDiagram (AsSmall.{1} Cᵒᵖ) c)
      (switchRestrictionModel c S Cᵒᵖ) ≪≫
    Functor.isoWhiskerLeft i.mapDerivedCategory
      (Functor.isoWhiskerRight (InvertMu.diagramIso (AsSmall.{1} Cᵒᵖ) c S) t.mapDerivedCategory) ≪≫
    Functor.isoWhiskerLeft i.mapDerivedCategory (switchRestrictionModel c S Cᵒᵖ).symm ≪≫
    Functor.isoWhiskerRight (reindexIsoModel Cᵒᵖ R) (localizePresheafModel c S Cᵒᵖ)

/-- Factorization of actual `InvertMu.sheafIso` through `presheafRemoveEta` and the
derived sheafification counit. -/
theorem sheafIso_eq_presheafRemoveEta {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
    (M : DerivedCategory (Sheaf J (ModuleCat.{1} R))) :
    let TJ := totalRightDerived (sheafToPresheaf J (ModuleCat.{1} R))
    let shJ := derivedSheafificationAdj J R
    (InvertMu.sheafIso J c S).hom.app M =
      (switchSheafificationModel J c S).hom.app ((presheafEta C R c).obj (TJ.obj M)) ≫
        (presheafToSheaf J (ModuleCat.{1} S)).mapDerivedCategory.map
          ((presheafRemoveEta c S C).hom.app (TJ.obj M)) ≫
        (switchSheafificationModel J c S).inv.app (TJ.obj M) ≫
        (InvertMu.localizeSheaf J c S).map (shJ.counit.app M) := by
  rw [derivedSheafificationAdj_eq]
  intro TJ shJ
  have hsh : InvertMu.sheafIso J c S = sheafIsoModel J c S := sheafIsoEq_unconditional c S J
  rw [hsh]
  have hret := retractionModel_eq_counit (presheafToSheaf J (ModuleCat.{1} R))
    (sheafToPresheaf J (ModuleCat.{1} R)) (sheafificationAdjunction J (ModuleCat.{1} R))
  have hretM : (retractionModel (sheafToPresheaf J (ModuleCat.{1} R))
      (presheafToSheaf J (ModuleCat.{1} R))
      (asIso (sheafificationAdjunction J (ModuleCat.{1} R)).counit)).hom.app M =
      shJ.counit.app M := congrArg (fun τ => τ.app M) hret
  let i := (Functor.whiskeringLeft (AsSmall.{1} Cᵒᵖ) Cᵒᵖ (ModuleCat.{1} R)).obj AsSmall.down
  let r := (Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1} R)).obj AsSmall.up
  let t := (Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1} S)).obj AsSmall.up
  let FJS := (presheafToSheaf J (ModuleCat.{1} S)).mapDerivedCategory
  have hnat_sw : (switchSheafificationModel J c S).inv.app
        (r.mapDerivedCategory.obj (i.mapDerivedCategory.obj (TJ.obj M))) ≫
      (InvertMu.localizeSheaf J c S).map
        ((presheafToSheaf J (ModuleCat.{1} R)).mapDerivedCategory.map
          ((reindexIsoModel Cᵒᵖ R).hom.app (TJ.obj M))) =
      FJS.map ((localizePresheafModel c S Cᵒᵖ).map ((reindexIsoModel Cᵒᵖ R).hom.app (TJ.obj M))) ≫
        (switchSheafificationModel J c S).inv.app (TJ.obj M) :=
    ((switchSheafificationModel J c S).inv.naturality ((reindexIsoModel Cᵒᵖ R).hom.app (TJ.obj M))).symm
  have hL : (sheafIsoModel J c S).hom.app M =
      (switchSheafificationModel J c S).hom.app ((presheafEta C R c).obj (TJ.obj M)) ≫
        FJS.map ((switchRestrictionModel c S Cᵒᵖ).hom.app
          ((derivedEtaDiagram (AsSmall.{1} Cᵒᵖ) c).obj (i.mapDerivedCategory.obj (TJ.obj M)))) ≫
        FJS.map (t.mapDerivedCategory.map
          ((InvertMu.diagramIso (AsSmall.{1} Cᵒᵖ) c S).hom.app (i.mapDerivedCategory.obj (TJ.obj M)))) ≫
        FJS.map ((switchRestrictionModel c S Cᵒᵖ).inv.app (i.mapDerivedCategory.obj (TJ.obj M))) ≫
        (switchSheafificationModel J c S).inv.app
          (r.mapDerivedCategory.obj (i.mapDerivedCategory.obj (TJ.obj M))) ≫
        (InvertMu.localizeSheaf J c S).map
          ((presheafToSheaf J (ModuleCat.{1} R)).mapDerivedCategory.map
            ((reindexIsoModel Cᵒᵖ R).hom.app (TJ.obj M))) ≫
        (InvertMu.localizeSheaf J c S).map (shJ.counit.app M) := by
    rw [← hretM]
    erw [show (sheafIsoModel J c S).hom.app M = (((switchSheafificationModel J c S).hom.app
        ((presheafEta C R c).obj (TJ.obj M)) ≫
        FJS.map ((switchRestrictionModel c S Cᵒᵖ).hom.app
          ((derivedEtaDiagram (AsSmall.{1} Cᵒᵖ) c).obj (i.mapDerivedCategory.obj (TJ.obj M))))) ≫
      FJS.map (t.mapDerivedCategory.map
        ((InvertMu.diagramIso (AsSmall.{1} Cᵒᵖ) c S).hom.app (i.mapDerivedCategory.obj (TJ.obj M)))) ≫
      (FJS.map ((switchRestrictionModel c S Cᵒᵖ).inv.app (i.mapDerivedCategory.obj (TJ.obj M))) ≫
        (switchSheafificationModel J c S).inv.app
          (r.mapDerivedCategory.obj (i.mapDerivedCategory.obj (TJ.obj M))))) ≫
      (InvertMu.localizeSheaf J c S).map
        ((presheafToSheaf J (ModuleCat.{1} R)).mapDerivedCategory.map
          ((reindexIsoModel Cᵒᵖ R).hom.app (TJ.obj M))) ≫
      (InvertMu.localizeSheaf J c S).map ((retractionModel (sheafToPresheaf J (ModuleCat.{1} R))
        (presheafToSheaf J (ModuleCat.{1} R))
        (asIso (sheafificationAdjunction J (ModuleCat.{1} R)).counit)).hom.app M) from rfl]
    simp only [Category.assoc]
    rfl
  rw [hL, ← Category.assoc ((switchSheafificationModel J c S).inv.app _), hnat_sw]
  have hrem : (presheafRemoveEta c S C).hom.app (TJ.obj M) =
      (switchRestrictionModel c S Cᵒᵖ).hom.app
        ((derivedEtaDiagram (AsSmall.{1} Cᵒᵖ) c).obj (i.mapDerivedCategory.obj (TJ.obj M))) ≫
      t.mapDerivedCategory.map
        ((InvertMu.diagramIso (AsSmall.{1} Cᵒᵖ) c S).hom.app (i.mapDerivedCategory.obj (TJ.obj M))) ≫
      (switchRestrictionModel c S Cᵒᵖ).inv.app (i.mapDerivedCategory.obj (TJ.obj M)) ≫
      (localizePresheafModel c S Cᵒᵖ).map ((reindexIsoModel Cᵒᵖ R).hom.app (TJ.obj M)) := rfl
  rw [hrem]
  simp only [Category.assoc]
  erw [FJS.map_comp_assoc ((switchRestrictionModel c S Cᵒᵖ).hom.app _ ) (_ ≫ _ ≫ _),
    FJS.map_comp_assoc (t.mapDerivedCategory.map _) (_ ≫ _),
    FJS.map_comp_assoc ((switchRestrictionModel c S Cᵒᵖ).inv.app _)]
  rfl

/-- Reindexing written in terms of the comparison on small diagrams. -/
private def presheafEtaReindexPure {C B : Type 1} [Category.{0} C] [Category.{0} B]
    (A : Type 1) [CommRing A] (x : A) (u : C ⥤ B) :
    ((Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ (ModuleCat.{1} A)).obj u.op).mapDerivedCategory ⋙
        presheafEta C A x ≅
      presheafEta B A x ⋙
        ((Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ (ModuleCat.{1} A)).obj u.op).mapDerivedCategory := by
  let D := AsSmall.{1} Cᵒᵖ
  let E := AsSmall.{1} Bᵒᵖ
  let v : D ⥤ E := AsSmall.down ⋙ u.op ⋙ AsSmall.up
  let RR := (Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ (ModuleCat.{1} A)).obj u.op
  let SR := (Functor.whiskeringLeft D E (ModuleCat.{1} A)).obj v
  let i := (Functor.whiskeringLeft D Cᵒᵖ (ModuleCat.{1} A)).obj AsSmall.down
  let j := (Functor.whiskeringLeft E Bᵒᵖ (ModuleCat.{1} A)).obj AsSmall.down
  let r := (Functor.whiskeringLeft Cᵒᵖ D (ModuleCat.{1} A)).obj AsSmall.up
  let s := (Functor.whiskeringLeft Bᵒᵖ E (ModuleCat.{1} A)).obj AsSmall.up
  let a : RR.mapDerivedCategory ⋙ i.mapDerivedCategory ≅
      j.mapDerivedCategory ⋙ SR.mapDerivedCategory :=
    (Functor.mapDerivedCategoryCompIso RR i).trans (Functor.mapDerivedCategoryCompIso j SR).symm
  let b : SR.mapDerivedCategory ⋙ r.mapDerivedCategory ≅
      s.mapDerivedCategory ⋙ RR.mapDerivedCategory :=
    (Functor.mapDerivedCategoryCompIso SR r).trans (Functor.mapDerivedCategoryCompIso s RR).symm
  exact pasteComparisonModel a (pasteComparisonModel (derivedEtaReindexModel A x v).symm b)


private theorem presheafEtaReindex_eq_pure {C B : Type 1} [Category.{0} C] [Category.{0} B]
    (A : Type 1) [CommRing A] (x : A) (u : C ⥤ B) :
    presheafEtaReindex A x u = presheafEtaReindexPure A x u := by
  rw [presheafEtaReindex_eq]
  dsimp only
  rw [derivedEtaReindex_eq]
  rfl

private theorem compIso_hom_app_Q_factors {M₁ M₂ M₃ : Type 2} [Category.{1} M₁] [Category.{1} M₂]
    [Category.{1} M₃] [Abelian M₁] [Abelian M₂] [Abelian M₃]
    (F : M₁ ⥤ M₂) (G : M₂ ⥤ M₃) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (K : CochainComplex M₁ ℤ) :
    (Functor.mapDerivedCategoryCompIso F G).hom.app (DerivedCategory.Q.obj K) ≫
        (F ⋙ G).mapDerivedCategoryFactors.hom.app K =
      G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app K) ≫
        G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj K) := by
  rw [Functor.mapDerivedCategoryCompIso_hom_app_Q_obj]
  have hid : (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom.app K =
      𝟙 _ := rfl
  rw [hid]
  erw [DerivedCategory.Q.map_id, Category.id_comp]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  erw [Category.comp_id]

private theorem compIso_inv_app_Q_factors {M₁ M₂ M₃ : Type 2} [Category.{1} M₁] [Category.{1} M₂]
    [Category.{1} M₃] [Abelian M₁] [Abelian M₂] [Abelian M₃]
    (F : M₁ ⥤ M₂) (G : M₂ ⥤ M₃) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (K : CochainComplex M₁ ℤ) :
    (Functor.mapDerivedCategoryCompIso F G).inv.app (DerivedCategory.Q.obj K) ≫
        G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app K) ≫
        G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj K) =
      (F ⋙ G).mapDerivedCategoryFactors.hom.app K := by
  rw [← compIso_hom_app_Q_factors F G K, Iso.inv_hom_id_app_assoc]

private theorem reassociate {C : Type*} [Category* C] {A B D E X Y : C}
    (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ E) (d : E ⟶ X) (e : X ⟶ Y) :
    a ≫ b ≫ c ≫ d ≫ e = (a ≫ b ≫ c ≫ d) ≫ e := by
  simp only [Category.assoc]

private theorem extendThree {C : Type*} [Category* C] {A B D E V W T : C}
    {a : A ⟶ B} {b : B ⟶ D} {c : D ⟶ E} {d : A ⟶ V} {e : V ⟶ W} {f : W ⟶ E}
    (h : a ≫ b ≫ c = d ≫ e ≫ f) (z : E ⟶ T) :
    a ≫ b ≫ c ≫ z = d ≫ e ≫ f ≫ z := by
  simpa only [Category.assoc] using congrArg (· ≫ z) h

private theorem mapTriplePair {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {A B X Y V : C} {T : D} {a : A ⟶ B} {b : B ⟶ X} {c : X ⟶ Y} {d : A ⟶ V} {e : V ⟶ Y}
    (h : a ≫ b ≫ c = d ≫ e) (z : F.obj Y ⟶ T) :
    F.map a ≫ F.map b ≫ F.map c ≫ z = F.map d ≫ F.map e ≫ z := by
  rw [← F.map_comp_assoc, ← F.map_comp_assoc, Category.assoc, h, F.map_comp, Category.assoc]

private theorem mapTriple {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {A B X Y : C} {T : D} {a : A ⟶ B} {b : B ⟶ X} {c : X ⟶ Y} {d : A ⟶ Y}
    (h : a ≫ b ≫ c = d) (z : F.obj Y ⟶ T) :
    F.map a ≫ F.map b ≫ F.map c ≫ z = F.map d ≫ z := by
  rw [← F.map_comp_assoc, ← F.map_comp_assoc, Category.assoc, h]

private theorem mapPair {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {A B X Y : C} {T : D} {a : A ⟶ B} {b : B ⟶ X} {c : A ⟶ Y} {d : Y ⟶ X}
    (h : a ≫ b = c ≫ d) (z : F.obj X ⟶ T) :
    F.map a ≫ F.map b ≫ z = F.map c ≫ F.map d ≫ z := by
  rw [← F.map_comp_assoc, h, F.map_comp, Category.assoc]

private theorem route {C : Type*} [Category* C] {A B D E Z : C}
    {r : A ⟶ B} {s : B ⟶ D} {t : D ⟶ E} {a : E ⟶ Z}
    {b : D ⟶ Z} {c : B ⟶ Z} {d : A ⟶ Z}
    (ht : t ≫ a = b) (hs : s ≫ b = c) (hr : r ≫ c = d) : (r ≫ s ≫ t) ≫ a = d := by
  rw [Category.assoc, Category.assoc, ht, hs, hr]

private theorem turn {C : Type*} [Category* C] {A B D E X Y : C}
    {a : A ⟶ B} {b : B ⟶ D} {c : E ⟶ Y} {d : Y ⟶ X} (s : D ≅ X) (t : A ≅ E)
    (h : a ≫ b ≫ s.hom = t.hom ≫ c ≫ d) :
    c ≫ d ≫ s.inv = t.inv ≫ a ≫ b := by
  rw [← cancel_mono s.hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Category.assoc, Category.assoc, h, Iso.inv_hom_id_assoc]

private theorem slide {C : Type*} [Category* C] {A B D E : C}
    (a : A ≅ B) (b : D ≅ E) {f : B ⟶ D} {g : A ⟶ E}
    (h : a.hom ≫ f = g ≫ b.inv) : a.inv ≫ g = f ≫ b.hom := by
  rw [← cancel_epi a.hom, Iso.hom_inv_id_assoc, ← Category.assoc, h, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

private theorem acrossMiddle {A B : Type*} [Category* A] [Category* B]
    {F G : A ⥤ B} (s : F ⟶ G) {X Y : A} (a : X ⟶ Y) {Z : B}
    {b : G.obj Y ⟶ Z} {c : F.obj Y ⟶ Z} (h : s.app Y ≫ b = c) :
    s.app X ≫ G.map a ≫ b = F.map a ≫ c := by
  rw [← Category.assoc, ← s.naturality, Category.assoc, h]

private theorem acrossFirst {A B : Type*} [Category* A] [Category* B]
    (F : A ⥤ B) {X Y Z : A} {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Z}
    (h : a ≫ b = c) {W : B} (d : F.obj Z ⟶ W) :
    F.map a ≫ F.map b ≫ d = F.map c ≫ d := by
  rw [← Category.assoc, ← F.map_comp, h]

private theorem bridge {A : Type*} [Category* A] {X Y Z W : A}
    (e : X ≅ Y) (f : Z ≅ Y) {a : Z ⟶ W} {b : X ⟶ W} {c : Y ⟶ W}
    (h : f.inv ≫ a = c) (k : e.hom ≫ c = b) : (e.hom ≫ f.inv) ≫ a = b := by
  rw [Category.assoc, h, k]

/-- The comparison for small diagrams descends to the original presheaf categories. -/
private theorem presheafRemoveEta_reindex_aux {C B : Type 1} [Category.{0} C] [Category.{0} B]
    (u : C ⥤ B) (P : DerivedCategory (Bᵒᵖ ⥤ ModuleCat.{1} R)) :
    let RR := ((Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ (ModuleCat.{1} R)).obj u.op).mapDerivedCategory
    let RS := ((Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ (ModuleCat.{1} S)).obj u.op).mapDerivedCategory
    (localizePresheafModel c S Cᵒᵖ).map ((presheafEtaReindexPure R c u).hom.app P) ≫
        (switchPresheafPull c S u).hom.app ((presheafEta B R c).obj P) ≫
        RS.map ((presheafRemoveEta c S B).hom.app P) =
      (presheafRemoveEta c S C).hom.app (RR.obj P) ≫
        (switchPresheafPull c S u).hom.app P := by
  intro RR RS
  let D := AsSmall.{1} Cᵒᵖ
  let E := AsSmall.{1} Bᵒᵖ
  let v : D ⥤ E := AsSmall.down ⋙ u.op ⋙ AsSmall.up
  let Ext := ModuleCat.extendScalars.{1,1,1} (algebraMap R S)
  have := InvertMu.localizationLex c S
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).isLeftAdjoint
  let VC := (Functor.whiskeringRight Cᵒᵖ _ _).obj Ext
  let VB := (Functor.whiskeringRight Bᵒᵖ _ _).obj Ext
  let VD := (Functor.whiskeringRight D _ _).obj Ext
  let VE := (Functor.whiskeringRight E _ _).obj Ext
  have : PreservesFiniteLimits VC := ⟨fun _ => by unfold VC Ext; infer_instance⟩
  have : PreservesFiniteLimits VB := ⟨fun _ => by unfold VB Ext; infer_instance⟩
  have : PreservesFiniteLimits VD := ⟨fun _ => by unfold VD Ext; infer_instance⟩
  have : PreservesFiniteLimits VE := ⟨fun _ => by unfold VE Ext; infer_instance⟩
  let RR₀ := (Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ (ModuleCat.{1} R)).obj u.op
  let RS₀ := (Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ (ModuleCat.{1} S)).obj u.op
  let SR₀ := (Functor.whiskeringLeft D E (ModuleCat.{1} R)).obj v
  let SS₀ := (Functor.whiskeringLeft D E (ModuleCat.{1} S)).obj v
  let iC₀ := (Functor.whiskeringLeft D Cᵒᵖ (ModuleCat.{1} R)).obj AsSmall.down
  let iB₀ := (Functor.whiskeringLeft E Bᵒᵖ (ModuleCat.{1} R)).obj AsSmall.down
  let rC₀ := (Functor.whiskeringLeft Cᵒᵖ D (ModuleCat.{1} R)).obj AsSmall.up
  let rB₀ := (Functor.whiskeringLeft Bᵒᵖ E (ModuleCat.{1} R)).obj AsSmall.up
  let tC₀ := (Functor.whiskeringLeft Cᵒᵖ D (ModuleCat.{1} S)).obj AsSmall.up
  let tB₀ := (Functor.whiskeringLeft Bᵒᵖ E (ModuleCat.{1} S)).obj AsSmall.up
  let aR : RR ⋙ iC₀.mapDerivedCategory ≅ iB₀.mapDerivedCategory ⋙ SR₀.mapDerivedCategory :=
    (Functor.mapDerivedCategoryCompIso RR₀ iC₀).trans (Functor.mapDerivedCategoryCompIso iB₀ SR₀).symm
  let bR : SR₀.mapDerivedCategory ⋙ rC₀.mapDerivedCategory ≅ rB₀.mapDerivedCategory ⋙ RR :=
    (Functor.mapDerivedCategoryCompIso SR₀ rC₀).trans (Functor.mapDerivedCategoryCompIso rB₀ RR₀).symm
  let bS : SS₀.mapDerivedCategory ⋙ tC₀.mapDerivedCategory ≅ tB₀.mapDerivedCategory ⋙ RS :=
    (Functor.mapDerivedCategoryCompIso SS₀ tC₀).trans (Functor.mapDerivedCategoryCompIso tB₀ RS₀).symm
  -- Coherence 1: `bR`, `switchPresheafPull`, `switchRestrictionModel`, `switchDiagramModel`, `bS`
  have hb_cube : ∀ Z : DerivedCategory (E ⥤ ModuleCat.{1} R),
      VC.mapDerivedCategory.map (bR.hom.app Z) ≫
        (switchPresheafPull c S u).hom.app (rB₀.mapDerivedCategory.obj Z) ≫
        RS.map ((switchRestrictionModel c S Bᵒᵖ).hom.app Z) =
      (switchRestrictionModel c S Cᵒᵖ).hom.app (SR₀.mapDerivedCategory.obj Z) ≫
        tC₀.mapDerivedCategory.map ((switchDiagramModel c S v).hom.app Z) ≫
        bS.hom.app (VE.mapDerivedCategory.obj Z) := by
    let α₁ : SR₀.mapDerivedCategory ⋙ rC₀.mapDerivedCategory ⋙ VC.mapDerivedCategory ⟶
        VE.mapDerivedCategory ⋙ tB₀.mapDerivedCategory ⋙ RS :=
      Functor.whiskerRight bR.hom VC.mapDerivedCategory ≫
        Functor.whiskerLeft rB₀.mapDerivedCategory (switchPresheafPull c S u).hom ≫
        Functor.whiskerRight (switchRestrictionModel c S Bᵒᵖ).hom RS
    let β₁ : SR₀.mapDerivedCategory ⋙ rC₀.mapDerivedCategory ⋙ VC.mapDerivedCategory ⟶
        VE.mapDerivedCategory ⋙ tB₀.mapDerivedCategory ⋙ RS :=
      Functor.whiskerLeft SR₀.mapDerivedCategory (switchRestrictionModel c S Cᵒᵖ).hom ≫
        Functor.whiskerRight (switchDiagramModel c S v).hom tC₀.mapDerivedCategory ≫
        Functor.whiskerLeft VE.mapDerivedCategory bS.hom
    suffices h : α₁ = β₁ by
      intro Z
      exact NatTrans.congr_app h Z
    apply Localization.natTrans_ext DerivedCategory.Q
      (HomologicalComplex.quasiIso (E ⥤ ModuleCat.{1} R) (.up ℤ))
    intro K
    have hsB : (switchRestrictionModel c S Bᵒᵖ).hom.app (DerivedCategory.Q.obj K) ≫
        tB₀.mapDerivedCategory.map (VE.mapDerivedCategoryFactors.hom.app K) ≫
        tB₀.mapDerivedCategoryFactors.hom.app ((VE.mapHomologicalComplex (.up ℤ)).obj K) =
        VB.mapDerivedCategory.map (rB₀.mapDerivedCategoryFactors.hom.app K) ≫
        VB.mapDerivedCategoryFactors.hom.app ((rB₀.mapHomologicalComplex (.up ℤ)).obj K) :=
      bridge ((Functor.mapDerivedCategoryCompIso rB₀ VB).app _)
        ((Functor.mapDerivedCategoryCompIso VE tB₀).app _)
        (compIso_inv_app_Q_factors VE tB₀ K) (compIso_hom_app_Q_factors rB₀ VB K)
    have hbR : bR.hom.app (DerivedCategory.Q.obj K) ≫
        RR₀.mapDerivedCategory.map (rB₀.mapDerivedCategoryFactors.hom.app K) ≫
        RR₀.mapDerivedCategoryFactors.hom.app ((rB₀.mapHomologicalComplex (.up ℤ)).obj K) =
        rC₀.mapDerivedCategory.map (SR₀.mapDerivedCategoryFactors.hom.app K) ≫
        rC₀.mapDerivedCategoryFactors.hom.app ((SR₀.mapHomologicalComplex (.up ℤ)).obj K) :=
      bridge ((Functor.mapDerivedCategoryCompIso SR₀ rC₀).app _)
        ((Functor.mapDerivedCategoryCompIso rB₀ RR₀).app _)
        (compIso_inv_app_Q_factors rB₀ RR₀ K) (compIso_hom_app_Q_factors SR₀ rC₀ K)
    have hP : (switchPresheafPull c S u).hom.app (DerivedCategory.Q.obj ((rB₀.mapHomologicalComplex (.up ℤ)).obj K)) ≫
        RS₀.mapDerivedCategory.map (VB.mapDerivedCategoryFactors.hom.app ((rB₀.mapHomologicalComplex (.up ℤ)).obj K)) ≫
        RS₀.mapDerivedCategoryFactors.hom.app ((VB.mapHomologicalComplex (.up ℤ)).obj ((rB₀.mapHomologicalComplex (.up ℤ)).obj K)) =
        VC.mapDerivedCategory.map (RR₀.mapDerivedCategoryFactors.hom.app ((rB₀.mapHomologicalComplex (.up ℤ)).obj K)) ≫
        VC.mapDerivedCategoryFactors.hom.app ((RR₀.mapHomologicalComplex (.up ℤ)).obj ((rB₀.mapHomologicalComplex (.up ℤ)).obj K)) :=
      bridge ((Functor.mapDerivedCategoryCompIso RR₀ VC).app _)
        ((Functor.mapDerivedCategoryCompIso VB RS₀).app _)
        (compIso_inv_app_Q_factors VB RS₀ ((rB₀.mapHomologicalComplex (.up ℤ)).obj K)) (compIso_hom_app_Q_factors RR₀ VC ((rB₀.mapHomologicalComplex (.up ℤ)).obj K))
    have hbS : bS.hom.app (DerivedCategory.Q.obj ((VE.mapHomologicalComplex (.up ℤ)).obj K)) ≫
        RS₀.mapDerivedCategory.map (tB₀.mapDerivedCategoryFactors.hom.app ((VE.mapHomologicalComplex (.up ℤ)).obj K)) ≫
        RS₀.mapDerivedCategoryFactors.hom.app ((tB₀.mapHomologicalComplex (.up ℤ)).obj ((VE.mapHomologicalComplex (.up ℤ)).obj K)) =
        tC₀.mapDerivedCategory.map (SS₀.mapDerivedCategoryFactors.hom.app ((VE.mapHomologicalComplex (.up ℤ)).obj K)) ≫
        tC₀.mapDerivedCategoryFactors.hom.app ((SS₀.mapHomologicalComplex (.up ℤ)).obj ((VE.mapHomologicalComplex (.up ℤ)).obj K)) :=
      bridge ((Functor.mapDerivedCategoryCompIso SS₀ tC₀).app _)
        ((Functor.mapDerivedCategoryCompIso tB₀ RS₀).app _)
        (compIso_inv_app_Q_factors tB₀ RS₀ ((VE.mapHomologicalComplex (.up ℤ)).obj K)) (compIso_hom_app_Q_factors SS₀ tC₀ ((VE.mapHomologicalComplex (.up ℤ)).obj K))
    have hD : (switchDiagramModel c S v).hom.app (DerivedCategory.Q.obj K) ≫
        SS₀.mapDerivedCategory.map (VE.mapDerivedCategoryFactors.hom.app K) ≫
        SS₀.mapDerivedCategoryFactors.hom.app ((VE.mapHomologicalComplex (.up ℤ)).obj K) =
        VD.mapDerivedCategory.map (SR₀.mapDerivedCategoryFactors.hom.app K) ≫
        VD.mapDerivedCategoryFactors.hom.app ((SR₀.mapHomologicalComplex (.up ℤ)).obj K) :=
      bridge ((Functor.mapDerivedCategoryCompIso SR₀ VD).app _)
        ((Functor.mapDerivedCategoryCompIso VE SS₀).app _)
        (compIso_inv_app_Q_factors VE SS₀ K) (compIso_hom_app_Q_factors SR₀ VD K)
    have hsC : (switchRestrictionModel c S Cᵒᵖ).hom.app (DerivedCategory.Q.obj ((SR₀.mapHomologicalComplex (.up ℤ)).obj K)) ≫
        tC₀.mapDerivedCategory.map (VD.mapDerivedCategoryFactors.hom.app ((SR₀.mapHomologicalComplex (.up ℤ)).obj K)) ≫
        tC₀.mapDerivedCategoryFactors.hom.app ((VD.mapHomologicalComplex (.up ℤ)).obj ((SR₀.mapHomologicalComplex (.up ℤ)).obj K)) =
        VC.mapDerivedCategory.map (rC₀.mapDerivedCategoryFactors.hom.app ((SR₀.mapHomologicalComplex (.up ℤ)).obj K)) ≫
        VC.mapDerivedCategoryFactors.hom.app ((rC₀.mapHomologicalComplex (.up ℤ)).obj ((SR₀.mapHomologicalComplex (.up ℤ)).obj K)) :=
      bridge ((Functor.mapDerivedCategoryCompIso rC₀ VC).app _)
        ((Functor.mapDerivedCategoryCompIso VD tC₀).app _)
        (compIso_inv_app_Q_factors VD tC₀ ((SR₀.mapHomologicalComplex (.up ℤ)).obj K)) (compIso_hom_app_Q_factors rC₀ VC ((SR₀.mapHomologicalComplex (.up ℤ)).obj K))
    have h₁ := acrossMiddle (switchPresheafPull c S u).hom
      (rB₀.mapDerivedCategoryFactors.hom.app K) hP
    have h₂ := acrossMiddle bS.hom (VE.mapDerivedCategoryFactors.hom.app K) hbS
    have h₃ := acrossMiddle (switchRestrictionModel c S Cᵒᵖ).hom
      (SR₀.mapDerivedCategoryFactors.hom.app K) hsC
    dsimp only [Functor.comp_map] at h₁ h₂ h₃
    erw [← RS.map_comp_assoc, ← VC.mapDerivedCategory.map_comp_assoc] at h₁
    erw [← RS.map_comp_assoc, ← tC₀.mapDerivedCategory.map_comp_assoc] at h₂
    erw [← tC₀.mapDerivedCategory.map_comp_assoc, ← VC.mapDerivedCategory.map_comp_assoc] at h₃
    let z := (RS₀.mapDerivedCategory.map (tB₀.mapDerivedCategory.map (VE.mapDerivedCategoryFactors.hom.app K) ≫
        tB₀.mapDerivedCategoryFactors.hom.app ((VE.mapHomologicalComplex (.up ℤ)).obj K)) ≫
        RS₀.mapDerivedCategoryFactors.hom.app ((tB₀.mapHomologicalComplex (.up ℤ)).obj ((VE.mapHomologicalComplex (.up ℤ)).obj K)))
    have : IsIso z := by unfold z; infer_instance
    rw [← cancel_mono z]
    have hl : α₁.app (DerivedCategory.Q.obj K) ≫ z =
        (VC.mapDerivedCategory.map (rC₀.mapDerivedCategory.map (SR₀.mapDerivedCategoryFactors.hom.app K) ≫
        rC₀.mapDerivedCategoryFactors.hom.app ((SR₀.mapHomologicalComplex (.up ℤ)).obj K)) ≫
        VC.mapDerivedCategoryFactors.hom.app ((rC₀.mapHomologicalComplex (.up ℤ)).obj ((SR₀.mapHomologicalComplex (.up ℤ)).obj K))) := by
      exact route (acrossFirst RS hsB (RS₀.mapDerivedCategoryFactors.hom.app _))
        h₁ (acrossFirst VC.mapDerivedCategory hbR (VC.mapDerivedCategoryFactors.hom.app _))
    have hr : β₁.app (DerivedCategory.Q.obj K) ≫ z =
        (VC.mapDerivedCategory.map (rC₀.mapDerivedCategory.map (SR₀.mapDerivedCategoryFactors.hom.app K) ≫
        rC₀.mapDerivedCategoryFactors.hom.app ((SR₀.mapHomologicalComplex (.up ℤ)).obj K)) ≫
        VC.mapDerivedCategoryFactors.hom.app ((rC₀.mapHomologicalComplex (.up ℤ)).obj ((SR₀.mapHomologicalComplex (.up ℤ)).obj K))) := by
      exact route h₂ (acrossFirst tC₀.mapDerivedCategory hD
        (tC₀.mapDerivedCategoryFactors.hom.app _)) h₃
    exact hl.trans hr.symm
  -- Coherence 2: `rC(aR) ≫ bR(iB) ≫ RR(reindex_B) = reindex_C(RR)`
  have hreindex_ab : ∀ Q : DerivedCategory (Bᵒᵖ ⥤ ModuleCat.{1} R),
      rC₀.mapDerivedCategory.map (aR.hom.app Q) ≫
        bR.hom.app (iB₀.mapDerivedCategory.obj Q) ≫
        RR.map ((reindexIsoModel Bᵒᵖ R).hom.app Q) =
      (reindexIsoModel Cᵒᵖ R).hom.app (RR.obj Q) := by
    let α₂ : RR ⋙ iC₀.mapDerivedCategory ⋙ rC₀.mapDerivedCategory ⟶ RR :=
      Functor.whiskerRight aR.hom rC₀.mapDerivedCategory ≫
        Functor.whiskerLeft iB₀.mapDerivedCategory bR.hom ≫
        Functor.whiskerRight (reindexIsoModel Bᵒᵖ R).hom RR
    let β₂ : RR ⋙ iC₀.mapDerivedCategory ⋙ rC₀.mapDerivedCategory ⟶ RR :=
      Functor.whiskerLeft RR (reindexIsoModel Cᵒᵖ R).hom
    suffices h : α₂ = β₂ by
      intro Q
      exact NatTrans.congr_app h Q
    apply Localization.natTrans_ext DerivedCategory.Q
      (HomologicalComplex.quasiIso (Bᵒᵖ ⥤ ModuleCat.{1} R) (.up ℤ))
    intro K
    refine (Iso.cancel_iso_hom_right _ _ (RR₀.mapDerivedCategoryFactors.app K)).mp ?_
    have hid_Q (M₁ : Type 2) [Category.{1} M₁] [Abelian M₁] (X : CochainComplex M₁ ℤ) :
        (Functor.mapDerivedCategoryIdIso M₁).hom.app (DerivedCategory.Q.obj X) =
          (𝟭 M₁).mapDerivedCategoryFactors.hom.app X := by
      have h := Functor.mapDerivedCategoryIdIso_hom_app X
      have hid : (Functor.mapHomologicalComplexIdIso M₁ (.up ℤ)).hom.app X = 𝟙 X := rfl
      erw [h, hid, DerivedCategory.Q.map_id, Category.comp_id]
    have haR : aR.hom.app (DerivedCategory.Q.obj K) ≫
        SR₀.mapDerivedCategory.map (iB₀.mapDerivedCategoryFactors.hom.app K) ≫
        SR₀.mapDerivedCategoryFactors.hom.app ((iB₀.mapHomologicalComplex (.up ℤ)).obj K) =
        iC₀.mapDerivedCategory.map (RR₀.mapDerivedCategoryFactors.hom.app K) ≫
        iC₀.mapDerivedCategoryFactors.hom.app ((RR₀.mapHomologicalComplex (.up ℤ)).obj K) :=
      bridge ((Functor.mapDerivedCategoryCompIso RR₀ iC₀).app _)
        ((Functor.mapDerivedCategoryCompIso iB₀ SR₀).app _)
        (compIso_inv_app_Q_factors iB₀ SR₀ K) (compIso_hom_app_Q_factors RR₀ iC₀ K)
    have hbR : bR.hom.app (DerivedCategory.Q.obj ((iB₀.mapHomologicalComplex (.up ℤ)).obj K)) ≫
        RR₀.mapDerivedCategory.map (rB₀.mapDerivedCategoryFactors.hom.app ((iB₀.mapHomologicalComplex (.up ℤ)).obj K)) ≫
        RR₀.mapDerivedCategoryFactors.hom.app ((rB₀.mapHomologicalComplex (.up ℤ)).obj ((iB₀.mapHomologicalComplex (.up ℤ)).obj K)) =
        rC₀.mapDerivedCategory.map (SR₀.mapDerivedCategoryFactors.hom.app ((iB₀.mapHomologicalComplex (.up ℤ)).obj K)) ≫
        rC₀.mapDerivedCategoryFactors.hom.app ((SR₀.mapHomologicalComplex (.up ℤ)).obj ((iB₀.mapHomologicalComplex (.up ℤ)).obj K)) :=
      bridge ((Functor.mapDerivedCategoryCompIso SR₀ rC₀).app _)
        ((Functor.mapDerivedCategoryCompIso rB₀ RR₀).app _)
        (compIso_inv_app_Q_factors rB₀ RR₀ ((iB₀.mapHomologicalComplex (.up ℤ)).obj K)) (compIso_hom_app_Q_factors SR₀ rC₀ ((iB₀.mapHomologicalComplex (.up ℤ)).obj K))
    have hB : (reindexIsoModel Bᵒᵖ R).hom.app (DerivedCategory.Q.obj K) =
        rB₀.mapDerivedCategory.map (iB₀.mapDerivedCategoryFactors.hom.app K) ≫
        rB₀.mapDerivedCategoryFactors.hom.app ((iB₀.mapHomologicalComplex (.up ℤ)).obj K) := by
      change (Functor.mapDerivedCategoryCompIso iB₀ rB₀).hom.app _ ≫
        (Functor.mapDerivedCategoryIdIso _).hom.app _ = _
      rw [hid_Q]
      exact compIso_hom_app_Q_factors iB₀ rB₀ K
    have hC : (reindexIsoModel Cᵒᵖ R).hom.app (DerivedCategory.Q.obj ((RR₀.mapHomologicalComplex (.up ℤ)).obj K)) =
        rC₀.mapDerivedCategory.map (iC₀.mapDerivedCategoryFactors.hom.app ((RR₀.mapHomologicalComplex (.up ℤ)).obj K)) ≫
        rC₀.mapDerivedCategoryFactors.hom.app ((iC₀.mapHomologicalComplex (.up ℤ)).obj ((RR₀.mapHomologicalComplex (.up ℤ)).obj K)) := by
      change (Functor.mapDerivedCategoryCompIso iC₀ rC₀).hom.app _ ≫
        (Functor.mapDerivedCategoryIdIso _).hom.app _ = _
      rw [hid_Q]
      exact compIso_hom_app_Q_factors iC₀ rC₀ _
    have h₁ := acrossMiddle bR.hom (iB₀.mapDerivedCategoryFactors.hom.app K) hbR
    have h₂ := (reindexIsoModel Cᵒᵖ R).hom.naturality (RR₀.mapDerivedCategoryFactors.hom.app K)
    dsimp only [Functor.comp_map, Functor.id_map] at h₁ h₂
    erw [← RR.map_comp_assoc, ← rC₀.mapDerivedCategory.map_comp_assoc] at h₁
    erw [hC, ← rC₀.mapDerivedCategory.map_comp_assoc] at h₂
    have hb := congrArg (fun t => RR.map t ≫ RR₀.mapDerivedCategoryFactors.hom.app K) hB
    exact (route hb h₁ (acrossFirst rC₀.mapDerivedCategory haR
      (rC₀.mapDerivedCategoryFactors.hom.app _))).trans h₂
  -- Middle square from `diagramIsoModel_reindex` + `diagramIsoEq_unconditional`
  have hdiag_mid : ∀ X : DerivedCategory (E ⥤ ModuleCat.{1} R),
      VD.mapDerivedCategory.map ((derivedEtaReindexModel R c v).inv.app X) ≫
        (switchDiagramModel c S v).hom.app ((derivedEtaDiagram E c).obj X) ≫
        SS₀.mapDerivedCategory.map ((InvertMu.diagramIso E c S).hom.app X) =
      (InvertMu.diagramIso D c S).hom.app (SR₀.mapDerivedCategory.obj X) ≫
        (switchDiagramModel c S v).hom.app X := by
    intro X
    have hD : InvertMu.diagramIso D c S = diagramIsoModel D c S := diagramIsoEq_unconditional c S D
    have hE : InvertMu.diagramIso E c S = diagramIsoModel E c S := diagramIsoEq_unconditional c S E
    rw [hD, hE]
    have hre := NatTrans.congr_app (diagramIsoModel_reindex c S v) X
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at hre
    exact slide (VD.mapDerivedCategory.mapIso ((derivedEtaReindexModel R c v).app X))
      ((switchDiagramModel c S v).app X) (g := (switchDiagramModel c S v).hom.app
        ((derivedEtaDiagram E c).obj X) ≫ SS₀.mapDerivedCategory.map
          ((diagramIsoModel E c S).hom.app X)) (hre.trans (Category.assoc _ _ _).symm)
  -- Paste the two changes of indexing universe around the diagram square.
  have hηP : (presheafEtaReindexPure R c u).hom.app P =
      rC₀.mapDerivedCategory.map ((derivedEtaDiagram D c).map (aR.hom.app P)) ≫
        rC₀.mapDerivedCategory.map ((derivedEtaReindexModel R c v).inv.app (iB₀.mapDerivedCategory.obj P)) ≫
        bR.hom.app ((derivedEtaDiagram E c).obj (iB₀.mapDerivedCategory.obj P)) := by
    simp only [presheafEtaReindexPure, pasteComparisonModel, Iso.trans_hom, Iso.symm_hom,
      NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
      Functor.associator_inv_app, Category.id_comp, Category.comp_id]
    rfl
  have hremB : (presheafRemoveEta c S B).hom.app P =
      (switchRestrictionModel c S Bᵒᵖ).hom.app ((derivedEtaDiagram E c).obj (iB₀.mapDerivedCategory.obj P)) ≫
        tB₀.mapDerivedCategory.map ((InvertMu.diagramIso E c S).hom.app (iB₀.mapDerivedCategory.obj P)) ≫
        (switchRestrictionModel c S Bᵒᵖ).inv.app (iB₀.mapDerivedCategory.obj P) ≫
        VB.mapDerivedCategory.map ((reindexIsoModel Bᵒᵖ R).hom.app P) := by
    rfl
  have hremC : (presheafRemoveEta c S C).hom.app (RR.obj P) =
      (switchRestrictionModel c S Cᵒᵖ).hom.app ((derivedEtaDiagram D c).obj (iC₀.mapDerivedCategory.obj (RR.obj P))) ≫
        tC₀.mapDerivedCategory.map ((InvertMu.diagramIso D c S).hom.app (iC₀.mapDerivedCategory.obj (RR.obj P))) ≫
        (switchRestrictionModel c S Cᵒᵖ).inv.app (iC₀.mapDerivedCategory.obj (RR.obj P)) ≫
        VC.mapDerivedCategory.map ((reindexIsoModel Cᵒᵖ R).hom.app (RR.obj P)) := by
    rfl
  rw [hηP, hremB, hremC]
  erw [VC.mapDerivedCategory.map_comp_assoc, VC.mapDerivedCategory.map_comp_assoc,
    RS.map_comp _ (_ ≫ _ ≫ _), RS.map_comp _ (_ ≫ _),
    RS.map_comp ((switchRestrictionModel c S Bᵒᵖ).inv.app _)]
  -- Apply `hb_cube` forward at `Z = ηE(iB P)`
  have hb1 := hb_cube ((derivedEtaDiagram E c).obj (iB₀.mapDerivedCategory.obj P))
  -- Apply `hb_cube` in reverse at `Z = iB P`
  have hb2 : tC₀.mapDerivedCategory.map ((switchDiagramModel c S v).hom.app (iB₀.mapDerivedCategory.obj P)) ≫
      bS.hom.app (VE.mapDerivedCategory.obj (iB₀.mapDerivedCategory.obj P)) ≫
      RS.map ((switchRestrictionModel c S Bᵒᵖ).inv.app (iB₀.mapDerivedCategory.obj P)) =
      (switchRestrictionModel c S Cᵒᵖ).inv.app (SR₀.mapDerivedCategory.obj (iB₀.mapDerivedCategory.obj P)) ≫
      VC.mapDerivedCategory.map (bR.hom.app (iB₀.mapDerivedCategory.obj P)) ≫
      (switchPresheafPull c S u).hom.app (rB₀.mapDerivedCategory.obj (iB₀.mapDerivedCategory.obj P)) := by
    exact turn (RS.mapIso ((switchRestrictionModel c S Bᵒᵖ).app _))
      ((switchRestrictionModel c S Cᵒᵖ).app _) (hb_cube _)
  -- Naturality steps
  have hnat_bS := bS.hom.naturality ((InvertMu.diagramIso E c S).hom.app (iB₀.mapDerivedCategory.obj P))
  have hnat_swC1 := (switchRestrictionModel c S Cᵒᵖ).hom.naturality
    ((derivedEtaReindexModel R c v).inv.app (iB₀.mapDerivedCategory.obj P))
  have hnat_swC2 := (switchRestrictionModel c S Cᵒᵖ).hom.naturality
    ((derivedEtaDiagram D c).map (aR.hom.app P))
  have hnat_diagD := (InvertMu.diagramIso D c S).hom.naturality (aR.hom.app P)
  have hnat_swCinv := (switchRestrictionModel c S Cᵒᵖ).inv.naturality (aR.hom.app P)
  have hnat_swP := (switchPresheafPull c S u).hom.naturality ((reindexIsoModel Bᵒᵖ R).hom.app P)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat_bS hnat_swC1 hnat_swC2 hnat_diagD hnat_swCinv hnat_swP
  have hmid := mapTriplePair (T := (RS.obj ((localizePresheafModel c S Bᵒᵖ).obj P)))
    tC₀.mapDerivedCategory (hdiag_mid (iB₀.mapDerivedCategory.obj P))
  have hd := mapPair (T := (RS.obj ((localizePresheafModel c S Bᵒᵖ).obj P)))
    tC₀.mapDerivedCategory hnat_diagD
  have hab := mapTriple (T := (RS.obj ((localizePresheafModel c S Bᵒᵖ).obj P)))
    VC.mapDerivedCategory (hreindex_ab P)
  erw [extendThree hb1, ← reassoc_of% hnat_bS, reassoc_of% hnat_swC1, hmid,
    reassoc_of% hnat_swC2, hd, extendThree hb2, reassoc_of% hnat_swCinv, ← hnat_swP, hab]
  exact reassociate _ _ _ _ _

/-- Paper: Complete I.3.5.3.2, p. 104. Localized removal of décalage on presheaves
commutes with reindexing along a functor. -/
theorem presheafRemoveEta_reindex {C B : Type 1} [Category.{0} C] [Category.{0} B]
    (u : C ⥤ B) (P : DerivedCategory (Bᵒᵖ ⥤ ModuleCat.{1} R)) :
    let RR := ((Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ (ModuleCat.{1} R)).obj u.op).mapDerivedCategory
    let RS := ((Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ (ModuleCat.{1} S)).obj u.op).mapDerivedCategory
    (localizePresheafModel c S Cᵒᵖ).map ((presheafEtaReindex R c u).hom.app P) ≫
        (switchPresheafPull c S u).hom.app ((presheafEta B R c).obj P) ≫
        RS.map ((presheafRemoveEta c S B).hom.app P) =
      (presheafRemoveEta c S C).hom.app (RR.obj P) ≫
        (switchPresheafPull c S u).hom.app P := by
  rw [presheafEtaReindex_eq_pure]
  exact presheafRemoveEta_reindex_aux c S u P

end Reindex

end Masullo.Foundations.PrismaticSite.AOmega.ProperPullback
