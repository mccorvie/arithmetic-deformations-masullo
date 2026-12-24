module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentHabiroToTaylor_Derived
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodChangeLimit
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Functorial
public import Masullo.PartI.Chapter3.Relative.RelativeSheafBridge
import Masullo.PartI.Chapter3.Periods.Analytic.CoherentHabiroToTaylor_Affine_Imports

/-!
# Coherent affine Habiro-to-Taylor comparison on diagrams of smooth rings

Paper: Complete, Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104.
For any diagram `D : I ⥤ SmoothZ` of smooth integral algebras, we compare the
raw uncompleted Habiro diagram `rawHabiroDiagram D` with:
1. the strict double-completed Habiro diagram `completedHabiroDiagram D` after
   `periodChangeDiagram c I`, via `completionsUnit`;
2. the common Taylor period diagram via the strict chain-level Taylor comparison
   `alternatingComparison` and `normalizedInclusion`, transposed across the
   diagramwise derived extension-restriction adjunction `extendDiagramAdj I taylor`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Limits DerivedCategory CochainComplex.DerivedExtensionScalars
open DerivedCompletion CoherentChange
open Masullo.ADII Masullo.ADII.Scholze Masullo.ADII.Affine
open Hab Hab.TaylorNatural Hab.TaylorBaseChange

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmoothZ" => Affine.smoothRings.FullSubcategory
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "emb" => ComplexShape.embeddingUpNat
local notation "res" => ModuleCat.restrictScalars taylor
local notation "resC" => Functor.mapHomologicalComplex (res) (ComplexShape.up ℕ)
local notation "Alt" => AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat Habiro)

section Diagrams

variable {I : Type} [SmallCategory I]

/-- The raw uncompleted Habiro complex functor on smooth ℤ-algebras, extended by zero
to integer degrees. -/
@[expose] def rawHabiroComplexFunctor :
    SmoothZ ⥤ CochainComplex (ModuleCat.{0} Habiro) ℤ :=
  Hab.totalComplexFunctor habiroData ⋙ (emb).extendFunctor (ModuleCat.{0} Habiro)

/-- The collected raw uncompleted Habiro diagram in the derived category of diagrams. -/
@[expose] def rawHabiroDiagram (D : I ⥤ SmoothZ) :
    DerivedCategory (I ⥤ ModuleCat.{0} Habiro) :=
  Q.obj (collectQ.obj (D ⋙ rawHabiroComplexFunctor))

/-- The collected strict Taylor complex diagram in the derived category of diagrams. -/
@[expose] def rawTaylorDiagram (D : I ⥤ SmoothZ) :
    DerivedCategory (I ⥤ ModuleCat.{0} Sh) :=
  Q.obj (collectQ.obj (D ⋙ Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh)))

/-- The collected strict double-completed Habiro diagram in the derived category of diagrams. -/
@[expose] def completedHabiroDiagram (D : I ⥤ SmoothZ) :
    DerivedCategory (I ⥤ ModuleCat.{0} Habiro) :=
  Q.obj (collectQ.obj (D ⋙ habiroCohomologyComplex ⋙ taylorCompletionComplex))

/-- The strict double-completion map from the raw Habiro diagram to the completed Habiro
diagram. -/
@[expose] def rawToCompletedHabiroMap (D : I ⥤ SmoothZ) :
    rawHabiroDiagram D ⟶ completedHabiroDiagram D :=
  Q.map (collectQ.map (Functor.whiskerLeft (D ⋙ rawHabiroComplexFunctor)
    Scholze.RelativeSheafBridge.completionsUnit))

private def altComparisonMap (D : I ⥤ SmoothZ) :
    rawHabiroDiagram D ⟶
      Q.obj (collectQ.obj (D ⋙ restrictedNerve ⋙ Alt ⋙ (emb).extendFunctor (ModuleCat.{0} Habiro))) :=
  Q.map (collectQ.map (Functor.whiskerLeft D
    (Functor.whiskerRight alternatingComparison ((emb).extendFunctor (ModuleCat.{0} Habiro)))))

private def normInclusionMap (D : I ⥤ SmoothZ) :
    Q.obj (collectQ.obj (D ⋙ Affine.cochains ⋙ resC ⋙
        (emb).extendFunctor (ModuleCat.{0} Habiro))) ⟶
      Q.obj (collectQ.obj (D ⋙ restrictedNerve ⋙ Alt ⋙ (emb).extendFunctor (ModuleCat.{0} Habiro))) :=
  Q.map (collectQ.map (Functor.whiskerLeft D
    (Functor.whiskerRight (Functor.whiskerLeft Affine.commonFunctor normalizedInclusion)
      ((emb).extendFunctor (ModuleCat.{0} Habiro)))))

private theorem isIso_normInclusionMap (D : I ⥤ SmoothZ) : IsIso (normInclusionMap D) := by
  refine (collectQ_isIso_iff _).2 fun i => ?_
  exact (HomologicalComplex.quasiIso_extendMap_iff _ (emb)).2
    (quasiIso_normalizedInclusion (Affine.common (D.obj i)))

private def collectWhiskerIso' {V V' : Type*} [Category* V] [Abelian V]
    [Category* V'] [Abelian V'] (G : V ⥤ V') [G.Additive]
    (F : I ⥤ CochainComplex V ℤ) :
    (((Functor.whiskeringRight I V V').obj G).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (collectQ.obj F) ≅ collectQ.obj (F ⋙ G.mapHomologicalComplex (ComplexShape.up ℤ)) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (fun _ _ _ => by
    simp only [Iso.refl_hom]
    erw [Category.id_comp, Category.comp_id]
    rfl)

private def extendCommIso' {V V' : Type*} [Category* V] [Abelian V]
    [Category* V'] [Abelian V'] (G : V ⥤ V') [G.Additive] :
    (emb).extendFunctor V ⋙ G.mapHomologicalComplex (ComplexShape.up ℤ) ≅
      G.mapHomologicalComplex (ComplexShape.up ℕ) ⋙ (emb).extendFunctor V' :=
  NatIso.ofComponents (fun K => (HomologicalComplex.mapHomologicalComplexExtendIso
    G K (emb)).symm)
    (fun u => HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality G _ u (emb))

private def restrictCollectIso (D : I ⥤ SmoothZ) :
    Q.obj (collectQ.obj (D ⋙ Affine.cochains ⋙ resC ⋙
        (emb).extendFunctor (ModuleCat.{0} Habiro))) ≅
      (valuewise (I := I) (res)).obj (rawTaylorDiagram D) :=
  Q.mapIso
      (collectQ.mapIso (Functor.isoWhiskerLeft (D ⋙ Affine.cochains) (extendCommIso' (res)).symm) ≪≫
        (collectWhiskerIso' (res) (D ⋙ Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh))).symm) ≪≫
    (valuewiseFactors (I := I) (res)).symm.app
      (collectQ.obj (D ⋙ Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh)))

/-- The diagramwise map from the raw Habiro diagram to the restricted Taylor diagram,
built from the strict chain-level maps `alternatingComparison` and `normalizedInclusion`. -/
def rawToTaylorRestricted (D : I ⥤ SmoothZ) :
    rawHabiroDiagram D ⟶ (valuewise (I := I) (res)).obj (rawTaylorDiagram D) :=
  haveI := isIso_normInclusionMap D
  altComparisonMap D ≫ (asIso (normInclusionMap D)).inv ≫ (restrictCollectIso D).hom

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The adjoint transpose of the diagramwise
Habiro-to-Taylor map, landing in the collected strict Taylor diagram over `Ŝ`. -/
def rawToTaylorTranspose (D : I ⥤ SmoothZ) :
    (extendDiagram I taylor).obj (rawHabiroDiagram D) ⟶ rawTaylorDiagram D :=
  ((extendDiagramAdj I taylor).homEquiv (rawHabiroDiagram D) (rawTaylorDiagram D)).symm
    (rawToTaylorRestricted D)

private theorem restrictCollectIso_eval (D : I ⥤ SmoothZ) (i : I) :
    (collectQEval (D ⋙ Affine.cochains ⋙ resC ⋙
          (emb).extendFunctor (ModuleCat.{0} Habiro)) i).inv ≫
        ((evaluation I (ModuleCat.{0} Habiro)).obj i).mapDerivedCategory.map
          (restrictCollectIso D).hom ≫
        (evalAt (valuewiseEval (I := I) (res)) i).hom.app (rawTaylorDiagram D) ≫
        (res).mapDerivedCategory.map
          (collectQEval (D ⋙ Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh)) i).hom =
      Hab.TaylorBaseChange.restrictionIso.inv.app (D.obj i) := by
  let F := D ⋙ Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh)
  let K := collectQ.obj F
  let L₁ := D ⋙ Affine.cochains ⋙ resC ⋙ (emb).extendFunctor (ModuleCat.{0} Habiro)
  let L₂ := F ⋙ (res).mapHomologicalComplex (ComplexShape.up ℤ)
  let α : L₁ ⟶ L₂ := Functor.whiskerLeft (D ⋙ Affine.cochains) (extendCommIso' (res)).inv
  let β : collectQ.obj L₂ ⟶
      (((Functor.whiskeringRight I _ _).obj (res)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K :=
    (collectWhiskerIso' (res) F).inv
  let EH := ((evaluation I (ModuleCat.{0} Habiro)).obj i).mapDerivedCategory
  have h1 : (collectQEval L₁ i).inv ≫ EH.map (Q.map (collectQ.map α)) =
      Q.map (α.app i) ≫ (collectQEval L₂ i).inv := by
    have hn := ((evaluation I (ModuleCat.{0} Habiro)).obj i).mapDerivedCategoryFactors.inv.naturality
      (collectQ.map α)
    exact hn.symm
  have h2 : (collectQEval L₂ i).inv ≫ EH.map (Q.map β) =
      ((evaluation I (ModuleCat.{0} Habiro)).obj i).mapDerivedCategoryFactors.inv.app
        ((((Functor.whiskeringRight I _ _).obj (res)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) := by
    have hn := ((evaluation I (ModuleCat.{0} Habiro)).obj i).mapDerivedCategoryFactors.inv.naturality β
    have hβ : (((evaluation I (ModuleCat.{0} Habiro)).obj i).mapHomologicalComplex
        (ComplexShape.up ℤ)).map β = 𝟙 (L₂.obj i) := by
      ext n : 1
      rfl
    unfold collectQEval
    change ((evaluation I (ModuleCat.{0} Habiro)).obj i).mapDerivedCategoryFactors.inv.app
        (collectQ.obj L₂) ≫ (Q ⋙ EH).map β = _
    rw [← hn]
    change Q.map ((((evaluation I (ModuleCat.{0} Habiro)).obj i).mapHomologicalComplex
        (ComplexShape.up ℤ)).map β) ≫ _ = _
    erw [hβ, Q.map_id, Category.id_comp]
  have h3 :
      ((evaluation I (ModuleCat.{0} Habiro)).obj i).mapDerivedCategoryFactors.inv.app
          ((((Functor.whiskeringRight I _ _).obj (res)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K) ≫
        EH.map ((valuewiseFactors (I := I) (res)).inv.app K) ≫
        (evalAt (valuewiseEval (I := I) (res)) i).hom.app (Q.obj K) ≫
        (res).mapDerivedCategory.map (collectQEval F i).hom =
      (res).mapDerivedCategoryFactors.inv.app (F.obj i) := by
    let P := (((Functor.whiskeringRight I _ _).obj (res)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K
    have hφR : (evalAt (valuewiseEval (I := I) (res)) i).hom.app (Q.obj K) =
        (derivedEvalApp (ModuleCat.{0} Habiro) i).inv.app ((valuewise (I := I) (res)).obj (Q.obj K)) ≫
          ((valuewiseEval (I := I) (res)).hom.app (Q.obj K)).app i ≫
          (res).mapDerivedCategory.map ((derivedEvalApp (ModuleCat.{0} Sh) i).hom.app (Q.obj K)) := by
      simp only [evalAt, NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.symm_hom,
        Iso.app_hom, Functor.mapIso_hom]
    have hnatd := (derivedEvalApp (ModuleCat.{0} Habiro) i).inv.naturality
      ((valuewiseFactors (I := I) (res)).inv.app K)
    dsimp only [Functor.comp_map] at hnatd
    have hdH := derivedEvalApp_hom_app_Q (I := I) (ModuleCat.{0} Habiro) i P
    have hdS := derivedEvalApp_hom_app_Q (I := I) (ModuleCat.{0} Sh) i K
    have hdH_inv :
        ((evaluation I (ModuleCat.{0} Habiro)).obj i).mapDerivedCategoryFactors.inv.app P ≫
          (derivedEvalApp (ModuleCat.{0} Habiro) i).inv.app (Q.obj P) =
        ((derivedEvalQ I (ModuleCat.{0} Habiro)).inv.app P).app i := by
      apply (cancel_mono ((derivedEvalApp (ModuleCat.{0} Habiro) i).hom.app (Q.obj P))).mp
      rw [Category.assoc, Iso.inv_hom_id_app]
      erw [Category.comp_id, hdH, ← Category.assoc, Iso.inv_hom_id_app_app, Category.id_comp]
    have hdS_hom :
        (derivedEvalApp (ModuleCat.{0} Sh) i).hom.app (Q.obj K) ≫ (collectQEval F i).hom =
          ((derivedEvalQ I (ModuleCat.{0} Sh)).hom.app K).app i := by
      rw [hdS]
      unfold collectQEval
      erw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    have hmid :
        (derivedEvalQ I (ModuleCat.{0} Habiro)).inv.app P ≫
          (derivedEval I (ModuleCat.{0} Habiro)).map ((valuewiseFactors (I := I) (res)).inv.app K) ≫
          (valuewiseEval (I := I) (res)).hom.app (Q.obj K) ≫
          ((Functor.whiskeringRight I _ _).obj (res).mapDerivedCategory).map
            ((derivedEvalQ I (ModuleCat.{0} Sh)).hom.app K) =
        ((Functor.whiskeringRight I _ _).map (res).mapDerivedCategoryFactors.inv).app
          ((HomologicalComplex.complexOfFunctorsToFunctorToComplex
            (T := I) (V := ModuleCat.{0} Sh) (c := ComplexShape.up ℤ)).obj K) := by
      rw [valuewiseEval_hom_app_Q (I := I) (res) K]
      simp only [Category.assoc]
      rw [← Category.assoc ((derivedEval I (ModuleCat.{0} Habiro)).map _),
        ← (derivedEval I (ModuleCat.{0} Habiro)).map_comp, Iso.inv_hom_id_app]
      erw [(derivedEval I (ModuleCat.{0} Habiro)).map_id, Category.id_comp]
      rw [← Category.assoc ((derivedEvalQ I (ModuleCat.{0} Habiro)).inv.app P),
        Iso.inv_hom_id_app, Category.id_comp]
      erw [Category.assoc,
        ← ((Functor.whiskeringRight I _ _).obj (res).mapDerivedCategory).map_comp,
        Iso.inv_hom_id_app,
        ((Functor.whiskeringRight I _ _).obj (res).mapDerivedCategory).map_id,
        Category.comp_id]
    have hmid_i := congrArg (fun τ => τ.app i) hmid
    simp only [NatTrans.comp_app, Functor.whiskeringRight_obj_map] at hmid_i
    rw [hφR]
    simp only [Category.assoc]
    erw [← Category.assoc (EH.map ((valuewiseFactors (I := I) (res)).inv.app K)), hnatd,
      Category.assoc,
      ← Category.assoc
        (((evaluation I (ModuleCat.{0} Habiro)).obj i).mapDerivedCategoryFactors.inv.app P),
      hdH_inv, ← (res).mapDerivedCategory.map_comp, hdS_hom]
    exact hmid_i
  change (collectQEval L₁ i).inv ≫
    EH.map (Q.map (collectQ.map α ≫ β) ≫ (valuewiseFactors (I := I) (res)).inv.app K) ≫
      (evalAt (valuewiseEval (I := I) (res)) i).hom.app (Q.obj K) ≫
      (res).mapDerivedCategory.map (collectQEval F i).hom = _
  rw [Q.map_comp, EH.map_comp, EH.map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc (collectQEval L₁ i).inv, h1, Category.assoc,
    ← Category.assoc (collectQEval L₂ i).inv, h2]
  exact (congrArg (Q.map (α.app i) ≫ ·) h3).trans (restrictionIso_inv_app (D.obj i)).symm

private theorem rawToTaylorRestricted_eval (D : I ⥤ SmoothZ) (i : I) :
    (collectQEval (D ⋙ rawHabiroComplexFunctor) i).inv ≫
        ((evaluation I (ModuleCat.{0} Habiro)).obj i).mapDerivedCategory.map
          (rawToTaylorRestricted D) ≫
        (evalAt (valuewiseEval (I := I) (res)) i).hom.app (rawTaylorDiagram D) ≫
        (res).mapDerivedCategory.map
          (collectQEval (D ⋙ Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh)) i).hom =
      Hab.TaylorNatural.comparison.app (D.obj i) ≫
        Hab.TaylorBaseChange.restrictionIso.inv.app (D.obj i) := by
  have := isIso_normInclusionMap D
  let EH := ((evaluation I (ModuleCat.{0} Habiro)).obj i).mapDerivedCategory
  let L_raw := D ⋙ rawHabiroComplexFunctor
  let L_alt := D ⋙ restrictedNerve ⋙ Alt ⋙ (emb).extendFunctor (ModuleCat.{0} Habiro)
  let L_norm := D ⋙ Affine.cochains ⋙ resC ⋙ (emb).extendFunctor (ModuleCat.{0} Habiro)
  have halt :
      (collectQEval L_raw i).inv ≫ EH.map (altComparisonMap D) =
        Q.map (HomologicalComplex.extendMap (alternatingComparison.app (D.obj i)) (emb)) ≫
          (collectQEval L_alt i).inv := by
    have hn := ((evaluation I (ModuleCat.{0} Habiro)).obj i).mapDerivedCategoryFactors.inv.naturality
      (collectQ.map (Functor.whiskerLeft D
        (Functor.whiskerRight alternatingComparison ((emb).extendFunctor (ModuleCat.{0} Habiro)))))
    exact hn.symm
  have hnorm :
      (collectQEval L_norm i).inv ≫ EH.map (normInclusionMap D) =
        Hab.TaylorNatural.normalizationIso.inv.app (D.obj i) ≫ (collectQEval L_alt i).inv := by
    have hn := ((evaluation I (ModuleCat.{0} Habiro)).obj i).mapDerivedCategoryFactors.inv.naturality
      (collectQ.map (Functor.whiskerLeft D
        (Functor.whiskerRight (Functor.whiskerLeft Affine.commonFunctor normalizedInclusion)
          ((emb).extendFunctor (ModuleCat.{0} Habiro)))))
    exact hn.symm
  have hnorm_inv :
      (collectQEval L_alt i).inv ≫ EH.map (asIso (normInclusionMap D)).inv =
        Hab.TaylorNatural.normalizationIso.hom.app (D.obj i) ≫ (collectQEval L_norm i).inv := by
    have hstep : Hab.TaylorNatural.normalizationIso.hom.app (D.obj i) ≫
        (collectQEval L_norm i).inv ≫ EH.map (normInclusionMap D) =
        (collectQEval L_alt i).inv := by
      erw [hnorm, ← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
    erw [← hstep, Category.assoc, Category.assoc, ← EH.map_comp,
      (asIso (normInclusionMap D)).hom_inv_id, EH.map_id, Category.comp_id]
  unfold rawToTaylorRestricted
  erw [EH.map_comp, EH.map_comp]
  simp only [Category.assoc]
  erw [← Category.assoc (collectQEval L_raw i).inv, halt, Category.assoc,
    ← Category.assoc (collectQEval L_alt i).inv, hnorm_inv, Category.assoc,
    restrictCollectIso_eval D i, ← Category.assoc]
  rfl

/-- Evaluating `rawToTaylorTranspose D` at an index `i : I` recovers the affine transpose
precomposed with the Habiro cyclotomic completion unit. -/
theorem rawToTaylorTranspose_eval (D : I ⥤ SmoothZ) (i : I) :
    (totalDerivedExtensionScalars.{0,0,0} taylor).functor.map
          (collectQEval (D ⋙ rawHabiroComplexFunctor) i).inv ≫
        (evalAt (extendDiagramEval I taylor) i).inv.app (rawHabiroDiagram D) ≫
        ((evaluation I (ModuleCat.{0} Sh)).obj i).mapDerivedCategory.map
          (rawToTaylorTranspose D) ≫
        (collectQEval (D ⋙ Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh)) i).hom =
      (totalDerivedExtensionScalars.{0,0,0} taylor).functor.map
          (habiroCohomologyUnit.app (D.obj i)) ≫
        Hab.TaylorBaseChange.transpose.app (D.obj i) := by
  let L := (totalDerivedExtensionScalars.{0,0,0} taylor).functor
  let adj := (totalDerivedExtensionScalars.{0,0,0} taylor).adjunction
  let cH := collectQEval (D ⋙ rawHabiroComplexFunctor) i
  let cS := collectQEval (D ⋙ Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh)) i
  have he := extendDiagramAdj_homEquiv_symm_eval I taylor (rawToTaylorRestricted D) i
  erw [← Category.assoc ((evalAt (extendDiagramEval I taylor) i).inv.app (rawHabiroDiagram D)),
    he, ← adj.homEquiv_naturality_right_symm, ← adj.homEquiv_naturality_left_symm]
  erw [Category.assoc, rawToTaylorRestricted_eval D i]
  have hfac := congrArg (fun τ => τ.app (D.obj i)) Hab.TaylorBaseChange.toTaylor_fac
  dsimp only [NatTrans.comp_app] at hfac
  erw [← hfac, Category.assoc, adj.homEquiv_naturality_left_symm]
  rfl

/-- Defining formula of `rawToTaylorTranspose`. -/
theorem rawToTaylorTranspose_def (D : I ⥤ SmoothZ) :
    rawToTaylorTranspose D =
      ((extendDiagramAdj I taylor).homEquiv (rawHabiroDiagram D) (rawTaylorDiagram D)).symm
        (rawToTaylorRestricted D) := by
  rfl

/-- Characterizing factorization of `rawToTaylorRestricted` against the strict chain-level
normalization inclusion and alternating comparison maps. -/
theorem rawToTaylorRestricted_fac (D : I ⥤ SmoothZ)
    (w : (((Functor.whiskeringRight I (ModuleCat.{0} Sh) (ModuleCat.{0} Habiro)).obj (res)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
        (collectQ.obj (D ⋙ Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh))) ⟶
      collectQ.obj (D ⋙ Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh) ⋙
        (res).mapHomologicalComplex (ComplexShape.up ℤ)))
    (hw : ∀ n i, (w.f n).app i = 𝟙 _)
    (e : D ⋙ Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh) ⋙
        (res).mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      D ⋙ Affine.cochains ⋙ resC ⋙ (emb).extendFunctor (ModuleCat.{0} Habiro))
    (he : ∀ i, e.app i =
      (HomologicalComplex.mapHomologicalComplexExtendIso (res)
        (Affine.cochains.obj (D.obj i)) (emb)).inv) :
    rawToTaylorRestricted D ≫
      (valuewiseFactors (I := I) (res)).hom.app
        (collectQ.obj (D ⋙ Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh))) ≫
      Q.map w ≫ Q.map (collectQ.map e) ≫
      Q.map (collectQ.map (Functor.whiskerLeft D
        (Functor.whiskerRight (Functor.whiskerLeft Affine.commonFunctor normalizedInclusion)
          ((emb).extendFunctor (ModuleCat.{0} Habiro))))) =
    Q.map (collectQ.map (Functor.whiskerLeft D
      (Functor.whiskerRight alternatingComparison ((emb).extendFunctor (ModuleCat.{0} Habiro))))) := by
  have := isIso_normInclusionMap D
  have hw_eq : w =
      (collectWhiskerIso' (res) (D ⋙ Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh))).hom := by
    ext n : 1
    apply NatTrans.ext
    funext i
    exact hw n i
  have he_eq : e = Functor.whiskerLeft (D ⋙ Affine.cochains) (extendCommIso' (res)).hom := by
    apply NatTrans.ext
    funext i
    exact he i
  rw [hw_eq, he_eq, ← Q.map_comp_assoc]
  have hfac : rawToTaylorRestricted D ≫ (restrictCollectIso D).inv ≫ normInclusionMap D =
      altComparisonMap D := by
    unfold rawToTaylorRestricted
    simp only [Category.assoc, Iso.hom_inv_id_assoc, asIso_inv, IsIso.inv_hom_id, Category.comp_id]
  exact (congrArg (rawToTaylorRestricted D ≫ ·) (Category.assoc _ _ _)).symm.trans hfac

end Diagrams

section PeriodComparison

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local instance coherentAffineNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance coherentAffineComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "PB" => periodBase p.val c.C c.ε c.roots
local notation "PJ" => ![(p.val : W), xi p.val c.C c.ε c.roots]
local notation "H" => algebraMap S Habiro h

private theorem period_reflection_iso {B : Type} [CommRing B] {n : ℕ} (b : Fin n → B)
    {X Y : DerivedCategory (ModuleCat.{0} B)} (v : X ⟶ Y)
    (hv : ∀ Z, IsDerivedComplete (Ideal.span (Set.range b)) Z →
      Function.Bijective (fun a : Y ⟶ Z => v ≫ a)) :
    IsIso ((derivedCompletionFunctor B b).map v) := by
  let F := derivedCompletionFunctor B b
  let η := derivedCompletionUnit B b
  obtain ⟨hc, he⟩ := derivedCompletion_isReflection B b
  have test (Z) (hz : IsDerivedComplete (Ideal.span (Set.range b)) Z) :
      Function.Bijective (fun a : F.obj Y ⟶ Z => F.map v ≫ a) := by
    apply (Function.Bijective.of_comp_iff' (he X Z hz) _).mp
    have h : (fun a : F.obj Y ⟶ Z => η.app X ≫ F.map v ≫ a) = fun a => v ≫ η.app Y ≫ a :=
      funext fun a => by rw [← Category.assoc, ← η.naturality, Category.assoc]; rfl
    change Function.Bijective (fun a : F.obj Y ⟶ Z => η.app X ≫ F.map v ≫ a)
    rw [h]
    exact (hv Z hz).comp (he Y Z hz)
  obtain ⟨w, hw : F.map v ≫ _ = 𝟙 _⟩ := (test _ (hc X)).surjective (𝟙 _)
  refine ⟨w, hw, (test _ (hc Y)).injective ?_⟩
  change F.map v ≫ w ≫ F.map v = F.map v ≫ 𝟙 _
  rw [← Category.assoc, hw, Category.id_comp, Category.comp_id]

private theorem period_parameter_mem :
    (PB).comp taylor H ∈ Ideal.span (Set.range PJ) := by
  rw [RingHom.comp_apply, taylor_algebraMap]
  change (PB) (algebraMap S _ (Polynomial.X - 1)) ∈ _
  rw [map_sub, map_one, map_sub, map_one, (periodBase_spec p.val c.C c.ε c.roots).1]
  change mu p.val c.C c.ε ∈ _
  rw [← xi_spec p.val c.C c.ε c.roots]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨1, rfl⟩)

/-- Derived `(p, ξ)`-completion after derived extension along `ℋ → A_inf` inverts
the derived Taylor completion unit. -/
theorem isIso_period_taylorCompletionUnit (K : DerivedCategory (ModuleCat.{0} Habiro)) :
    IsIso ((derivedCompletionFunctor W PJ).map
      ((totalDerivedExtensionScalars.{0,0,0} ((PB).comp taylor)).functor.map
        (taylorCompletionUnit.app K))) := by
  apply period_reflection_iso
  intro Z hz
  let F := totalDerivedExtensionScalars.{0,0,0} ((PB).comp taylor)
  have hr : IsDerivedCompleteAt
      ((ModuleCat.restrictScalars ((PB).comp taylor)).mapDerivedCategory.obj Z) H :=
    (isIso_oneSubSmulShift_derived_restrictScalars_iff Habiro W ((PB).comp taylor) Z _).mpr
      (hz _ (period_parameter_mem c))
  let e := F.adjunction.homEquiv
  let u : K ⟶ taylorCompletionFunctor.obj K := taylorCompletionUnit.app K
  apply (Function.Bijective.of_comp_iff' (e K Z).bijective _).mp
  have he : (e K Z ∘ fun v => F.functor.map u ≫ v) = ((fun v => u ≫ v) ∘ e _ Z) :=
    funext fun v => F.adjunction.homEquiv_naturality_left u v
  rw [he]
  exact (taylorCompletionUnit_bijective K hr).comp (e _ Z).bijective

/-- Any morphism of Habiro complexes inverted by derived Taylor completion is inverted
by derived extension along `ℋ → A_inf` followed by derived `(p, ξ)`-completion. -/
theorem isIso_period_of_taylorCompletion_isIso
    {X Y : DerivedCategory (ModuleCat.{0} Habiro)} (v : X ⟶ Y)
    (hv : IsIso (taylorCompletionFunctor.map v)) :
    IsIso ((derivedCompletionFunctor W PJ).map
      ((totalDerivedExtensionScalars.{0,0,0} ((PB).comp taylor)).functor.map v)) := by
  let G := (totalDerivedExtensionScalars.{0,0,0} ((PB).comp taylor)).functor ⋙
    derivedCompletionFunctor W PJ
  have hnat := congrArg G.map (taylorCompletionUnit.naturality v)
  simp only [Functor.map_comp, Functor.id_map] at hnat
  have hX : IsIso (G.map (taylorCompletionUnit.app X)) := isIso_period_taylorCompletionUnit c X
  have hY : IsIso (G.map (taylorCompletionUnit.app Y)) := isIso_period_taylorCompletionUnit c Y
  have hT : IsIso (G.map (taylorCompletionFunctor.map v)) := G.map_isIso _
  have hcomp : IsIso (G.map v ≫ G.map (taylorCompletionUnit.app Y)) := by
    rw [hnat]
    exact IsIso.comp_isIso' hX hT
  exact IsIso.of_isIso_comp_right (G.map v) (G.map (taylorCompletionUnit.app Y))

variable {I : Type} [SmallCategory I]

private theorem isIso_of_comp_eq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ X₂) (g : X₂ ⟶ Y₂) (h : X₁ ⟶ Y₁) (k : Y₁ ⟶ Y₂)
    (heq : f ≫ g = h ≫ k) (hg : IsIso g) (hh : IsIso h) (hk : IsIso (F.map k)) :
    IsIso (F.map f) := by
  have hcomp : IsIso (F.map f ≫ F.map g) := by
    rw [← F.map_comp, heq, F.map_comp]
    exact IsIso.comp_isIso' (F.map_isIso h) hk
  have : IsIso (F.map g) := F.map_isIso g
  exact IsIso.of_isIso_comp_right (F.map f) (F.map g)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Applying `periodChangeDiagram c I` to the
strict double-completion map `rawToCompletedHabiroMap D` produces an isomorphism in the
derived category of diagrams. -/
theorem isIso_periodChangeDiagram_rawToCompletedHabiro (D : I ⥤ SmoothZ) :
    IsIso ((periodChangeDiagram c I).map (rawToCompletedHabiroMap D)) := by
  apply isIso_map_of_evaluation (periodChangeDiagramEval c I)
  intro i
  have hn := ((evaluation I (ModuleCat.{0} Habiro)).obj i).mapDerivedCategoryFactors.hom.naturality
    (collectQ.map (Functor.whiskerLeft (D ⋙ rawHabiroComplexFunctor)
      Scholze.RelativeSheafBridge.completionsUnit))
  change ((evaluation I (ModuleCat.{0} Habiro)).obj i).mapDerivedCategory.map
      (rawToCompletedHabiroMap D) ≫
      (collectQEval (D ⋙ habiroCohomologyComplex ⋙ taylorCompletionComplex) i).hom =
    (collectQEval (D ⋙ rawHabiroComplexFunctor) i).hom ≫
      Q.map (Scholze.RelativeSheafBridge.completionsUnit.app
        (rawHabiroComplexFunctor.obj (D.obj i))) at hn
  have hm : IsIso (Q.map (Scholze.RelativeSheafBridge.completionsUnit.app
      (rawHabiroComplexFunctor.obj (D.obj i))) |> (derivedReduction H).map) :=
    Scholze.RelativeSheafBridge.completionsUnit_mod_h (rawHabiroComplexFunctor.obj (D.obj i))
  have ht : IsIso (taylorCompletionFunctor.map
      (Q.map (Scholze.RelativeSheafBridge.completionsUnit.app
        (rawHabiroComplexFunctor.obj (D.obj i))))) :=
    isIso_taylorCompletionFunctor_map hm
  have hp : IsIso ((periodChange c).map
      (Q.map (Scholze.RelativeSheafBridge.completionsUnit.app
        (rawHabiroComplexFunctor.obj (D.obj i))))) := by
    have := isIso_period_of_taylorCompletion_isIso c _ ht
    exact (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map_isIso _
  exact isIso_of_comp_eq (periodChange c) _ _ _ _ hn
    (collectQEval (D ⋙ habiroCohomologyComplex ⋙ taylorCompletionComplex) i).isIso_hom
    (collectQEval (D ⋙ rawHabiroComplexFunctor) i).isIso_hom hp

private theorem isIso_of_comp4 {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D)
    {X₁ X₂ X₃ X₄ X₅ : C} (f₁ : X₁ ⟶ X₂) (f₂ : X₂ ⟶ X₃) (f₃ : X₃ ⟶ X₄) (f₄ : X₄ ⟶ X₅)
    (g : X₁ ⟶ X₅) (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ = g)
    (h1 : IsIso f₁) (h2 : IsIso f₂) (h4 : IsIso f₄) (hg : IsIso (G.map g)) :
    IsIso (G.map f₃) := by
  have hcomp : IsIso (G.map f₁ ≫ G.map f₂ ≫ G.map f₃ ≫ G.map f₄) := by
    rw [← G.map_comp, ← G.map_comp, ← G.map_comp, h]
    exact hg
  have : IsIso (G.map f₁) := G.map_isIso f₁
  have : IsIso (G.map f₂) := G.map_isIso f₂
  have : IsIso (G.map f₄) := G.map_isIso f₄
  have h1' : IsIso (G.map f₂ ≫ G.map f₃ ≫ G.map f₄) := IsIso.of_isIso_comp_left (G.map f₁) _
  have h2' : IsIso (G.map f₃ ≫ G.map f₄) := IsIso.of_isIso_comp_left (G.map f₂) _
  exact IsIso.of_isIso_comp_right (G.map f₃) (G.map f₄)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. After derived extension along `PB` and
derived `(p, ξ)`-completion, the transposed Habiro-to-Taylor morphism `rawToTaylorTranspose D`
becomes an isomorphism in the derived category of diagrams. -/
theorem isIso_rawToTaylorTranspose_period (D : I ⥤ SmoothZ) :
    IsIso ((completeDiagram I W PJ ⋙ valuewise (ModuleCat.uliftFunctor.{1,0} W)).map
      ((extendDiagram I PB).map (rawToTaylorTranspose D))) := by
  let F := extendDiagram I PB ⋙ completeDiagram I W PJ ⋙
    valuewise (ModuleCat.uliftFunctor.{1,0} W)
  let G := (totalDerivedExtensionScalars.{0,0,0} PB).functor ⋙
    derivedCompletionFunctor W PJ ⋙ (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory
  have eFG :
      F ⋙ derivedEval I (ModuleCat.{1} W) ≅
        derivedEval I (ModuleCat.{0} Sh) ⋙ (Functor.whiskeringRight I _ _).obj G :=
    Functor.isoWhiskerLeft (extendDiagram I PB ⋙ completeDiagram I W PJ)
        (valuewiseEval (ModuleCat.uliftFunctor.{1,0} W)) ≪≫
      Functor.isoWhiskerLeft (extendDiagram I PB)
        (Functor.isoWhiskerRight (completeDiagramEval I W PJ)
          ((Functor.whiskeringRight I _ _).obj
            (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory)) ≪≫
      Functor.isoWhiskerRight (extendDiagramEval I PB)
        ((Functor.whiskeringRight I _ _).obj (derivedCompletionFunctor W PJ) ⋙
          (Functor.whiskeringRight I _ _).obj
            (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory)
  change IsIso (F.map (rawToTaylorTranspose D))
  apply isIso_map_of_evaluation eFG
  intro i
  have hev := rawToTaylorTranspose_eval D i
  let A := D.obj i
  let L_tay := (totalDerivedExtensionScalars.{0,0,0} taylor).functor
  let L_PB := (totalDerivedExtensionScalars.{0,0,0} PB).functor
  let compIso := totalDerivedExtensionScalarsComp.{0,0} taylor PB
  have h1 : IsIso ((derivedCompletionFunctor W PJ).map
      (L_PB.map (L_tay.map (habiroCohomologyUnit.app A)))) := by
    have hnat := (compIso).hom.naturality (habiroCohomologyUnit.app A)
    have hnat' := congrArg (derivedCompletionFunctor W PJ).map hnat
    simp only [Functor.comp_map, Functor.map_comp] at hnat'
    have := isIso_habiroCohomologyUnit_taylor
    have hu_tay : IsIso (taylorCompletionFunctor.map (habiroCohomologyUnit.app A)) :=
      NatIso.isIso_app_of_isIso
        (Functor.whiskerRight habiroCohomologyUnit taylorCompletionFunctor) A
    have hu_per : IsIso ((derivedCompletionFunctor W PJ).map
        ((totalDerivedExtensionScalars.{0,0,0} ((PB).comp taylor)).functor.map
          (habiroCohomologyUnit.app A))) :=
      isIso_period_of_taylorCompletion_isIso c (habiroCohomologyUnit.app A) hu_tay
    have hcomp : IsIso ((derivedCompletionFunctor W PJ).map
        (L_PB.map (L_tay.map (habiroCohomologyUnit.app A))) ≫
        (derivedCompletionFunctor W PJ).map ((compIso).hom.app (habiroCohomology.obj A))) := by
      rw [hnat']
      exact IsIso.comp_isIso' inferInstance hu_per
    exact IsIso.of_isIso_comp_right _
      ((derivedCompletionFunctor W PJ).map ((compIso).hom.app (habiroCohomology.obj A)))
  have h2 : IsIso ((derivedCompletionFunctor W PJ).map
      (L_PB.map (Hab.TaylorBaseChange.transpose.app A))) := by
    have hp : IsIso (((periodComparison p.val c.C c.ε c.roots).hom).app A) :=
      ((periodComparison p.val c.C c.ε c.roots).app A).isIso_hom
    have hph := congrArg (fun τ => τ.app A) (periodComparison_hom p.val c.C c.ε c.roots)
    rw [hph] at hp
    change IsIso ((derivedCompletionFunctor W PJ).map
      ((compIso).inv.app (habiroCohomology.obj A) ≫
        L_PB.map (Hab.TaylorBaseChange.transpose.app A))) at hp
    rw [(derivedCompletionFunctor W PJ).map_comp] at hp
    exact IsIso.of_isIso_comp_left
      ((derivedCompletionFunctor W PJ).map ((compIso).inv.app (habiroCohomology.obj A))) _
  have h12 : IsIso (G.map (L_tay.map (habiroCohomologyUnit.app A) ≫
      Hab.TaylorBaseChange.transpose.app A)) := by
    rw [G.map_comp]
    have hg1 : IsIso (G.map (L_tay.map (habiroCohomologyUnit.app A))) :=
      (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map_isIso _
    have hg2 : IsIso (G.map (Hab.TaylorBaseChange.transpose.app A)) :=
      (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map_isIso _
    exact IsIso.comp_isIso' hg1 hg2
  exact isIso_of_comp4 G _ _ _ _ _ hev
    (L_tay.map_isIso (collectQEval (D ⋙ rawHabiroComplexFunctor) i).inv)
    ((evalAt (extendDiagramEval I taylor) i).app (rawHabiroDiagram D)).isIso_inv
    (collectQEval (D ⋙ Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh)) i).isIso_hom
    h12

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–103. For any diagram of smooth
ℤ-algebras, the completed period change of its raw Habiro diagram is canonically isomorphic
to its coherent common Taylor diagram. -/
def diagramRawToTaylorIso (D : I ⥤ SmoothZ) :
    (periodChangeDiagram c I).obj (rawHabiroDiagram D) ≅
      (valuewise (ModuleCat.uliftFunctor.{1,0} W)).obj
        ((completeDiagram I W PJ).obj ((extendDiagram I PB).obj (rawTaylorDiagram D))) :=
  eqToIso (congrArg (fun F => F.obj (rawHabiroDiagram D)) (periodChangeDiagram_eq c I)) ≪≫
    (completeDiagram I W PJ ⋙ valuewise (ModuleCat.uliftFunctor.{1,0} W)).mapIso
      ((extendDiagramComp I taylor PB).symm.app (rawHabiroDiagram D)) ≪≫
    @asIso _ _ _ _
      ((completeDiagram I W PJ ⋙ valuewise (ModuleCat.uliftFunctor.{1,0} W)).map
        ((extendDiagram I PB).map (rawToTaylorTranspose D)))
      (isIso_rawToTaylorTranspose_period c D)

/-- Defining formula for the forward morphism of `diagramRawToTaylorIso`. -/
theorem diagramRawToTaylorIso_hom_def (D : I ⥤ SmoothZ) :
    (diagramRawToTaylorIso c D).hom =
      eqToHom (congrArg (fun F => F.obj (rawHabiroDiagram D)) (periodChangeDiagram_eq c I)) ≫
        (completeDiagram I W PJ ⋙ valuewise (ModuleCat.uliftFunctor.{1,0} W)).map
          ((extendDiagramComp I taylor PB).inv.app (rawHabiroDiagram D)) ≫
        (completeDiagram I W PJ ⋙ valuewise (ModuleCat.uliftFunctor.{1,0} W)).map
          ((extendDiagram I PB).map (rawToTaylorTranspose D)) := by
  rfl

end PeriodComparison

end Masullo.Foundations.PrismaticSite
