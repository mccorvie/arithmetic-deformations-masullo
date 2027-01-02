module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodLabelsIdempotent
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPrismaticAOmega_Ready
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Gaussian
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodChangeLimit_Unit
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentTaylorToPeriodLabels
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentTaylorIdempotentDescent

import Masullo.PartI.Chapter3.Periods.Analytic.CoherentNormalizationEval
import Masullo.PartI.Chapter3.Periods.Analytic.CoherentNormalizationLimit_Generic
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Period_Eval
import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.PeriodEnvelopeLocal
import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.SmallResComparison_Adjoin

/-!
# Evaluated canonical coherent period comparison and affine singleton agreement

Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104; Bhatt–Scholze Remark 16.16, p. 113.

This module proves three results connecting the choice-free coherent period site comparison
`PeriodLabels.System.canonicalPeriodSiteIso` with pointwise evaluations, affine singleton covers,
and the unconditional diagramwise Taylor–period comparison:

1. **Pointwise evaluation (`canonicalPeriodSiteIso_eval`, `periodSiteIso_eval`):**
   Evaluating `P.canonicalPeriodSiteIso c` (or `P.periodSiteIso c`) at every chart index `i : I`
   agrees on the nose with `P.realizationAt c i`, recovering `labelledN ≫ smallRes⁻¹`,
   `labelledPeriodIso`, and `(taylorQ c).app (P.rings.obj i)` at every chart `i`.
2. **Affine singleton & `spectrumCover` specialization (`canonicalPeriodSiteIso_singleton`,
   `canonicalPeriodSiteIso_spectrumCover`, `canonicalPeriodSiteIso_gaussian`):**
   On a constant `PeriodBasis` system or on the one-chart cover `spectrumCover E` of any smooth
   `ℤ`-algebra `E` (including `AOmega.Gaussian.algebra` via idempotent retract descent),
   evaluating `canonicalPeriodSiteIso` at `spectrumTop E` — equivalently via
   `coverDerivedLimitUniqueIso c E`, matching `affineIsoOfCoherent` — recovers the affine
   `labelledPeriodIso` / `(taylorQ c).app E` comparison on the nose.
3. **Unconditional Taylor–q-site evaluation (`canonicalTaylorSiteIso_eval`,
   `coherentTaylorToQSiteIsoOfRetract_eval`, `taylorToQDiagramIso_eval`,
   `taylorToQDiagramIsoAt_spectrumCover`, `taylorToQDiagramIsoAt_gaussian`):**
   Evaluates the unconditional comparisons `canonicalTaylorSiteIso` / `taylorToQDiagramIso` of
   `CoherentTaylorIdempotentDescent` through `realizationAt`, and ties the one-chart value
   `taylorToQDiagramIsoAt c Sp(E) (spectrumCover E) (spectrumTop E)` to the affine BS
   Theorem 17.2 extraction `affineIsoOfCoherent` (hence to `CombinedPrismaticAOmegaComparisonData`).
-/

noncomputable section

open CategoryTheory Limits Opposite DerivedCategory HomologicalComplex AlgebraicTopology TauCeti
open Masullo.ADII Masullo.ADII.Scholze ToricNerve Hab.TaylorNatural
open Masullo.Complete.BettiLattices FiniteAffines
open Masullo.Foundations.ChartSite Masullo.Foundations.ChartSite.NormalizedLimit
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.PointResolution
open Masullo.Foundations.PrismaticSite.CoherentLimit
open Masullo.Foundations.PrismaticSite.CoherentChange
open Masullo.Foundations.PrismaticSite.PeriodLabels
open scoped Simplicial NormedField Valued

attribute [local instance] HasDerivedCategory.standard

namespace Masullo.Foundations.PrismaticSite.PeriodLabels

section AssocHelpers

private theorem assoc_left4 {C : Type*} [Category* C]
    {A B D E F : C} (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E) (k : E ⟶ F) :
    (f ≫ g ≫ h) ≫ k = f ≫ g ≫ h ≫ k := by
  rw [Category.assoc, Category.assoc]

private theorem assoc_left5 {C : Type*} [Category* C]
    {A B D E F G : C} (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E) (k : E ⟶ F) (l : F ⟶ G) :
    (f ≫ g ≫ h ≫ k) ≫ l = f ≫ g ≫ h ≫ k ≫ l := by
  rw [Category.assoc, Category.assoc, Category.assoc]

private theorem assoc_left6 {C : Type*} [Category* C]
    {A B D E F G H : C}
    (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E) (k : E ⟶ F) (l : F ⟶ G) (m : G ⟶ H) :
    (f ≫ g ≫ h ≫ k ≫ l) ≫ m = f ≫ g ≫ h ≫ k ≫ l ≫ m := by
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]

private theorem assoc_left7 {C : Type*} [Category* C]
    {A B D E F G H K : C}
    (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E) (k : E ⟶ F) (l : F ⟶ G) (m : G ⟶ H) (n : H ⟶ K) :
    (f ≫ g ≫ h ≫ k ≫ l ≫ m) ≫ n = f ≫ g ≫ h ≫ k ≫ l ≫ m ≫ n := by
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc]

private theorem assoc_nested6 {C : Type*} [Category* C]
    {A B D E F G H : C}
    (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E) (k : E ⟶ F) (l : F ⟶ G) (m : G ⟶ H) :
    ((f ≫ g ≫ h) ≫ k ≫ l) ≫ m = f ≫ g ≫ h ≫ k ≫ l ≫ m := by
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]

private theorem square_paste {C : Type*} [Category* C]
    {A B D E F G : C}
    {f : A ⟶ B} {g : B ⟶ D} {h : D ⟶ E}
    {u : A ⟶ F} {v : F ⟶ D} {w : F ⟶ G} {z : G ⟶ E}
    (h1 : f ≫ g = u ≫ v) (h2 : v ≫ h = w ≫ z) :
    f ≫ g ≫ h = u ≫ w ≫ z := by
  rw [← Category.assoc, h1, Category.assoc, h2]

end AssocHelpers

namespace System

/-! ### Section 1: Pointwise evaluation of `periodSiteIso` and `canonicalPeriodSiteIso` -/

section EvalCore

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic chosenSmallEnvelopes

local notation "b" => QBase.period c
local notation "W" => QBase.ring (QBase.period c)
local notation "M" => (ModuleCat (ULift W : Type 1) : Type 2)
local notation "Mw" => (ModuleCat W : Type 2)
local notation "N" => QTest.forget b ⋙ testModules (QBase.P b)
local notation "Δ₁" => (AsSmall SimplexCategory : Type 1)
local notation "emb" => ComplexShape.embeddingUpNat
local notation "upN" => ComplexShape.up ℕ
local notation "upZ" => ComplexShape.up ℤ
local notation "U₁" => (ModuleCat.uliftFunctor W : (ModuleCat W : Type 1) ⥤ (ModuleCat W : Type 2))

local instance siteEvalNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance siteEvalComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic
local instance siteEvalLimAdditive : (lim : (Δ₁ ⥤ M) ⥤ M).Additive :=
  preservesFiniteLimits_le_additiveFunctor _ _ _ inferInstance
local instance siteEvalRaiseAdditive : (raise W).Additive := by unfold raise; infer_instance

variable {I : Type} [PartialOrder I]

local notation "Lw" => CategoryTheory.Functor.obj (Functor.whiskeringRight I M Mw) (qLower b)

local instance siteEvalLimAllAdditive : (lim : (Δ₁ ⥤ I ⥤ M) ⥤ (I ⥤ M)).Additive :=
  preservesFiniteLimits_le_additiveFunctor _ _ _ inferInstance
local instance siteEvalLowerAllLimits : PreservesFiniteLimits (Lw) :=
  ⟨fun _ _ _ => inferInstance⟩
local instance siteEvalLowerAllColimits : PreservesFiniteColimits (Lw) :=
  ⟨fun _ _ _ => inferInstance⟩

private theorem siteEvalEnoughAll : EnoughInjectives (Δ₁ ⥤ I ⥤ M) := by
  let e := (AsSmall.equiv : I ≌ AsSmall.{1} I).congrLeft (E := M)
  exact EnoughInjectives.of_equivalence ((e.congrRight (E := Δ₁)).trans
    (Functor.currying : _ ≌ (Δ₁ × AsSmall.{1} I ⥤ M))).functor

local instance siteEvalEnoughAllInst : EnoughInjectives (Δ₁ ⥤ I ⥤ M) := siteEvalEnoughAll c

variable (P : System I)

/-- Evaluation and scalar lowering commute on derived categories. -/
private def evalLowerIso (i : I) :
    (Lw).mapDerivedCategory ⋙ ((evaluation I Mw).obj i).mapDerivedCategory ≅
      ((evaluation I M).obj i).mapDerivedCategory ⋙ (qLower b).mapDerivedCategory :=
  Functor.mapDerivedCategoryCompIso (Lw) ((evaluation I Mw).obj i) ≪≫
    (Functor.mapDerivedCategoryCompIso ((evaluation I M).obj i) (qLower b)).symm

private theorem evalLowerIso_hom_app_Q (i : I) (X : CochainComplex (I ⥤ M) ℤ) :
    (evalLowerIso c i).hom.app (Q.obj X) =
      ((evaluation I Mw).obj i).mapDerivedCategory.map ((Lw).mapDerivedCategoryFactors.hom.app X) ≫
        ((evaluation I Mw).obj i).mapDerivedCategoryFactors.hom.app
          (((Lw).mapHomologicalComplex upZ).obj X) ≫
        (qLower b).mapDerivedCategoryFactors.inv.app
          ((((evaluation I M).obj i).mapHomologicalComplex upZ).obj X) ≫
        (qLower b).mapDerivedCategory.map
          (((evaluation I M).obj i).mapDerivedCategoryFactors.inv.app X) := by
  have h1 := Functor.mapDerivedCategoryCompIso_hom_app_Q_obj (Lw) ((evaluation I Mw).obj i) X
  have h2 := Functor.mapDerivedCategoryCompIso_hom_app_Q_obj ((evaluation I M).obj i) (qLower b) X
  have hcomp1 : Q.map ((Functor.mapHomologicalComplexCompIso
      (Iso.refl ((Lw) ⋙ (evaluation I Mw).obj i)) upZ).hom.app X) = 𝟙 _ := by
    have h0 : (Functor.mapHomologicalComplexCompIso
        (Iso.refl ((Lw) ⋙ (evaluation I Mw).obj i)) upZ).hom.app X = 𝟙 _ := by
      ext n : 1; rfl
    rw [h0]
    exact Q.map_id _
  have hcomp2 : Q.map ((Functor.mapHomologicalComplexCompIso
      (Iso.refl (((evaluation I M).obj i) ⋙ qLower b)) upZ).hom.app X) = 𝟙 _ := by
    have h0 : (Functor.mapHomologicalComplexCompIso
        (Iso.refl (((evaluation I M).obj i) ⋙ qLower b)) upZ).hom.app X = 𝟙 _ := by
      ext n : 1; rfl
    rw [h0]
    exact Q.map_id _
  rw [hcomp1] at h1
  erw [Category.id_comp] at h1
  rw [hcomp2] at h2
  erw [Category.id_comp] at h2
  have hinv : (Functor.mapDerivedCategoryCompIso ((evaluation I M).obj i) (qLower b)).inv.app (Q.obj X) =
      (((evaluation I M).obj i ⋙ qLower b).mapDerivedCategoryFactors.hom.app X) ≫
        (qLower b).mapDerivedCategoryFactors.inv.app
          ((((evaluation I M).obj i).mapHomologicalComplex upZ).obj X) ≫
        (qLower b).mapDerivedCategory.map
          (((evaluation I M).obj i).mapDerivedCategoryFactors.inv.app X) := by
    have h := congrArg (fun f =>
      ((Functor.mapDerivedCategoryCompIso ((evaluation I M).obj i) (qLower b)).inv.app (Q.obj X)) ≫ f) h2
    have hl : (Functor.mapDerivedCategoryCompIso ((evaluation I M).obj i) (qLower b)).inv.app (Q.obj X) ≫
        (Functor.mapDerivedCategoryCompIso ((evaluation I M).obj i) (qLower b)).hom.app (Q.obj X) = 𝟙 _ :=
      Iso.inv_hom_id_app _ _
    rw [hl] at h
    have h' := congrArg (fun f =>
      f ≫ (((evaluation I M).obj i ⋙ qLower b).mapDerivedCategoryFactors.hom.app X) ≫
        (qLower b).mapDerivedCategoryFactors.inv.app
          ((((evaluation I M).obj i).mapHomologicalComplex upZ).obj X) ≫
        (qLower b).mapDerivedCategory.map
          (((evaluation I M).obj i).mapDerivedCategoryFactors.inv.app X)) h
    simp only [Category.id_comp, Category.assoc, Iso.inv_hom_id_app_assoc,
      Iso.hom_inv_id_app_assoc, ← Functor.map_comp, Iso.hom_inv_id_app] at h'
    rw [(qLower b).mapDerivedCategory.map_id] at h'
    erw [Category.comp_id] at h'
    exact h'.symm
  change (Functor.mapDerivedCategoryCompIso (Lw) ((evaluation I Mw).obj i)).hom.app (Q.obj X) ≫
      (Functor.mapDerivedCategoryCompIso ((evaluation I M).obj i) (qLower b)).inv.app (Q.obj X) = _
  rw [h1, hinv]
  simp only [Category.assoc]
  erw [Iso.inv_hom_id_app_assoc]

local instance siteEvalIndexCompZero (i : I) :
    ((Functor.whiskeringLeft _ _ M).obj (projection ((qPoints b).obj (op (P.B i).A))) ⋙
      (Functor.whiskeringLeft _ _ M).obj (P.index c i)).PreservesZeroMorphisms :=
  ⟨fun _ _ => by ext; rfl⟩

local instance siteEvalSpreadZero : (P.spread c).PreservesZeroMorphisms :=
  ⟨fun _ _ => by ext; rfl⟩

private theorem singleMapInv_f_zero {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] [HasZeroObject C] [HasZeroObject D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] (X : C) :
    ((HomologicalComplex.singleMapHomologicalComplex F upZ 0).inv.app X).f 0 = 𝟙 _ := by
  rw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
  dsimp only [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq]
  simp only [eqToIso.hom, eqToIso.inv, eqToHom_refl, Category.id_comp]
  exact F.map_id X

/-- The transported augmentation in `genericCompare_derived_eval` equals the one in
`submap_transfer_unit`. -/
private theorem aug_eval_eq (i : I) :
    (ObjectProperty.isoMk _
        (X := (((Functor.whiskeringRight Δ₁ (I ⥤ M) M).obj
            ((evaluation I M).obj i)).mapCochainComplexPlus.obj (inDegreeZero (P.raisedNerves c))))
        (Y := inDegreeZero (P.raisedNerves c ⋙ (evaluation I M).obj i))
        ((HomologicalComplex.singleMapHomologicalComplex ((Functor.whiskeringRight Δ₁ (I ⥤ M) M).obj
          ((evaluation I M).obj i)) upZ 0).app (P.raisedNerves c))).inv ≫
      ((Functor.whiskeringRight Δ₁ (I ⥤ M) M).obj
        ((evaluation I M).obj i)).mapCochainComplexPlus.map (P.augmentAll c ≫ P.resolveAll c) =
    (ObjectProperty.isoMk _
        (X := (((Functor.whiskeringLeft _ _ M).obj (projection ((qPoints b).obj (op (P.B i).A))) ⋙
          (Functor.whiskeringLeft _ _ M).obj (P.index c i)).mapCochainComplexPlus.obj
            (inDegreeZero (AsSmall.down ⋙ N))))
        (Y := inDegreeZero (P.index c i ⋙ (forgetPoint ((qPoints b).obj (op (P.B i).A))).leftOp ⋙ N))
        ((HomologicalComplex.singleMapHomologicalComplex
          ((Functor.whiskeringLeft _ _ M).obj (projection ((qPoints b).obj (op (P.B i).A))) ⋙
            (Functor.whiskeringLeft _ _ M).obj (P.index c i)) upZ 0).app (AsSmall.down ⋙ N))).inv ≫
      ((Functor.whiskeringLeft _ _ M).obj (projection ((qPoints b).obj (op (P.B i).A))) ⋙
        (Functor.whiskeringLeft _ _ M).obj (P.index c i)).mapCochainComplexPlus.map (unit N) ≫
      ((Functor.whiskeringRight Δ₁ (I ⥤ M) M).obj
        ((evaluation I M).obj i)).mapCochainComplexPlus.map (P.resolveAll c) := by
  let W_eval := (Functor.whiskeringRight Δ₁ (I ⥤ M) M).obj ((evaluation I M).obj i)
  let F := (qPoints b).obj (op (P.B i).A)
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.from_single_hom_ext
  have haug := P.augmentAll_hom c
  change ((HomologicalComplex.singleMapHomologicalComplex W_eval upZ 0).inv.app (P.raisedNerves c)).f 0 ≫
      ((W_eval.mapHomologicalComplex upZ).map ((P.augmentAll c).hom ≫ (P.resolveAll c).hom)).f 0 =
    ((HomologicalComplex.singleMapHomologicalComplex
      ((Functor.whiskeringLeft _ _ M).obj (projection F) ⋙
        (Functor.whiskeringLeft _ _ M).obj (P.index c i)) upZ 0).inv.app (AsSmall.down ⋙ N)).f 0 ≫
      ((((Functor.whiskeringLeft _ _ M).obj (projection F) ⋙
        (Functor.whiskeringLeft _ _ M).obj (P.index c i)).mapHomologicalComplex upZ).map (unit N).hom).f 0 ≫
      ((W_eval.mapHomologicalComplex upZ).map (P.resolveAll c).hom).f 0
  have h1 : ((HomologicalComplex.singleMapHomologicalComplex W_eval upZ 0).inv.app
      (P.raisedNerves c)).f 0 = 𝟙 _ :=
    singleMapInv_f_zero W_eval (P.raisedNerves c)
  have h2 : ((HomologicalComplex.singleMapHomologicalComplex (P.spread c) upZ 0).inv.app
      (AsSmall.down ⋙ N)).f 0 = 𝟙 _ :=
    singleMapInv_f_zero (P.spread c) (AsSmall.down ⋙ N)
  have h3 : ((HomologicalComplex.singleMapHomologicalComplex
      ((Functor.whiskeringLeft _ _ M).obj (projection F) ⋙
        (Functor.whiskeringLeft _ _ M).obj (P.index c i)) upZ 0).inv.app
      (AsSmall.down ⋙ N)).f 0 = 𝟙 _ :=
    singleMapInv_f_zero
      ((Functor.whiskeringLeft _ _ M).obj (projection F) ⋙
        (Functor.whiskeringLeft _ _ M).obj (P.index c i))
      (AsSmall.down ⋙ N)
  have haug0 : (P.augmentAll c).hom.f 0 =
      (P.spread c).map ((unit N).hom.f 0) := by
    have h0 := congrArg (fun g => g.f 0) haug
    exact h0.trans ((congrArg (· ≫ _) h2).trans (Category.id_comp _))
  have hL :
      ((HomologicalComplex.singleMapHomologicalComplex W_eval upZ 0).inv.app
          (P.raisedNerves c)).f 0 ≫
        ((W_eval.mapHomologicalComplex upZ).map
          ((P.augmentAll c).hom ≫ (P.resolveAll c).hom)).f 0 =
      W_eval.map ((P.spread c).map ((unit N).hom.f 0)) ≫
        W_eval.map ((P.resolveAll c).hom.f 0) :=
    (congrArg (· ≫ _) h1).trans ((Category.id_comp _).trans
      ((congrArg W_eval.map (congrArg (· ≫ _) haug0)).trans (W_eval.map_comp _ _)))
  have hR :
      ((HomologicalComplex.singleMapHomologicalComplex
        ((Functor.whiskeringLeft _ _ M).obj (projection F) ⋙
          (Functor.whiskeringLeft _ _ M).obj (P.index c i)) upZ 0).inv.app
        (AsSmall.down ⋙ N)).f 0 ≫
      ((((Functor.whiskeringLeft _ _ M).obj (projection F) ⋙
        (Functor.whiskeringLeft _ _ M).obj (P.index c i)).mapHomologicalComplex upZ).map
        (unit N).hom).f 0 ≫
      ((W_eval.mapHomologicalComplex upZ).map (P.resolveAll c).hom).f 0 =
      W_eval.map ((P.spread c).map ((unit N).hom.f 0)) ≫
        W_eval.map ((P.resolveAll c).hom.f 0) :=
    (congrArg (· ≫ _) h3).trans (Category.id_comp _)
  exact hL.trans hR.symm

/-- Evaluation of `P.alternatingSite c` at an index `i : I`. -/
private theorem eval_alternatingSite (i : I) :
    ((evaluation I Mw).obj i).mapDerivedCategory.map (P.alternatingSite c).hom ≫
        (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
        (qLowerComplexIso b).hom.app (P.rings.obj i) ≫
        smallRes b (P.B i).A (P.presentation c i) =
      (evalLowerIso c i).hom.app ((positive (I ⥤ M)).obj (P.alternatingAll c)) ≫
        (qLower b).mapDerivedCategory.map
          ((genericChangePos ((evaluation I M).obj i) (P.alternatingAll c)).hom ≫
            (positive M).map (changeAltRead ((evaluation I M).obj i) (P.raisedNerves c)).hom ≫
            (genericCompare (P.raisedNerves c ⋙ (evaluation I M).obj i)).hom) := by
  have : HasCoproducts.{0} M := hasCoproducts_shrink.{0, 1}
  have : AB4OfSize.{0} M := AB4OfSize_shrink.{0, 1} M
  let E_Mw := (evaluation I Mw).obj i
  let E_M := (evaluation I M).obj i
  let W_eval := (Functor.whiskeringRight Δ₁ (I ⥤ M) M).obj E_M
  let F := (qPoints b).obj (op (P.B i).A)
  let K := P.injectiveAll c
  let Ki := W_eval.mapCochainComplexPlus.obj K
  let w : (P.restricted c).obj i ⟶ Ki := W_eval.mapCochainComplexPlus.map (P.resolveAll c)
  have hw : QuasiIso w.hom := by
    rw [HomologicalComplex.quasiIso_iff_evaluation]
    intro n
    have h := (HomologicalComplex.quasiIso_iff_evaluation (P.resolveAll c).hom).mp
      (P.resolveAll_quasiIso c) n
    exact (HomologicalComplex.quasiIso_iff_evaluation _).mp h i
  let aug_i : inDegreeZero (P.raisedNerves c ⋙ E_M) ⟶ Ki :=
    (ObjectProperty.isoMk _
        (X := W_eval.mapCochainComplexPlus.obj (inDegreeZero (P.raisedNerves c)))
        (Y := inDegreeZero (P.raisedNerves c ⋙ E_M))
        ((HomologicalComplex.singleMapHomologicalComplex W_eval upZ 0).app (P.raisedNerves c))).inv ≫
      W_eval.mapCochainComplexPlus.map (P.augmentAll c ≫ P.resolveAll c)
  have haug_qi : QuasiIso aug_i.hom := by
    have h1 : QuasiIso (P.augmentAll c ≫ P.resolveAll c).hom := by
      have := P.augmentAll_quasiIso c
      have := P.resolveAll_quasiIso c
      change QuasiIso ((P.augmentAll c).hom ≫ (P.resolveAll c).hom)
      infer_instance
    have h2 : QuasiIso (W_eval.mapCochainComplexPlus.map (P.augmentAll c ≫ P.resolveAll c)).hom := by
      rw [HomologicalComplex.quasiIso_iff_evaluation]
      intro n
      have h := (HomologicalComplex.quasiIso_iff_evaluation _).mp h1 n
      exact (HomologicalComplex.quasiIso_iff_evaluation _).mp h i
    let iso0 : W_eval.mapCochainComplexPlus.obj (inDegreeZero (P.raisedNerves c)) ≅
        inDegreeZero (P.raisedNerves c ⋙ E_M) :=
      ObjectProperty.isoMk _
        ((HomologicalComplex.singleMapHomologicalComplex W_eval upZ 0).app (P.raisedNerves c))
    have h3 : IsIso iso0.inv.hom :=
      inferInstanceAs (IsIso ((CochainComplex.Plus.ι (Δ₁ ⥤ M)).map iso0.inv))
    exact (quasiIso_iff_comp_left iso0.inv.hom _).mpr h2
  have : IsIso (DerivedCategory.Plus.Q.map aug_i) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso _) _ haug_qi
  let cancelIso : (qLower b).mapDerivedCategory.obj
      (DerivedCategory.Plus.ι.obj ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (inDegreeZero (P.raisedNerves c ⋙ E_M))))) ⟶
      (qLower b).mapDerivedCategory.obj
      (DerivedCategory.Plus.ι.obj ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj Ki))) :=
    (qLower b).mapDerivedCategory.map
      (DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map aug_i)))
  have : IsIso cancelIso := inferInstance
  apply (cancel_mono cancelIso).mp
  have hhd : (P.derivedAll c).inv ≫ DerivedCategory.Plus.ι.map
        ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlusUnit.app K) =
      (genericCompare (P.raisedNerves c)).hom ≫ DerivedCategory.Plus.ι.map
        ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (P.augmentAll c ≫ P.resolveAll c))) := by
    rw [← P.derivedAll_hom_fac c, Iso.inv_hom_id_assoc]
  have hgen := genericCompare_derived_eval i (P.injectiveAll_injective c)
    (P.augmentAll c ≫ P.resolveAll c) (P.derivedAll c).inv hhd
  have hsub0 := submap_transfer_unit F N (P.index c i) w hw
  have hsub :
      Plus.Q.map (submap F N (P.index c i) ≫ (lim (J := Δ₁) (C := M)).mapCochainComplexPlus.map w) ≫
          (lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki =
        (sectionsIso N).hom.app (op F) ≫
          diagramRestriction ((forgetPoint F).leftOp ⋙ N) (P.index c i) ≫
          (lim (J := Δ₁) (C := M)).rightDerivedFunctorPlus.map (Plus.Q.map aug_i) :=
    hsub0.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      (congrArg (lim (J := Δ₁) (C := M)).rightDerivedFunctorPlus.map
        (congrArg Plus.Q.map (aug_eval_eq c P i).symm))))
  have hsub_low : (qLower b).mapDerivedCategory.map
        (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map
            (submap F N (P.index c i) ≫ (lim (J := Δ₁) (C := M)).mapCochainComplexPlus.map w)) ≫
          DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki)) =
      (qLower b).mapDerivedCategory.map
          (DerivedCategory.Plus.ι.map ((sectionsIso N).hom.app (op F))) ≫
        smallRes b (P.B i).A (P.presentation c i) ≫ cancelIso := by
    have h1 := congrArg (fun f => (qLower b).mapDerivedCategory.map (DerivedCategory.Plus.ι.map f)) hsub
    have hL : (qLower b).mapDerivedCategory.map (DerivedCategory.Plus.ι.map
        (Plus.Q.map (submap F N (P.index c i) ≫ (lim (J := Δ₁) (C := M)).mapCochainComplexPlus.map w) ≫
          (lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki)) =
        (qLower b).mapDerivedCategory.map
          (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map
              (submap F N (P.index c i) ≫ (lim (J := Δ₁) (C := M)).mapCochainComplexPlus.map w)) ≫
            DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki)) :=
      congrArg (qLower b).mapDerivedCategory.map (DerivedCategory.Plus.ι.map_comp _ _)
    have hR : (qLower b).mapDerivedCategory.map (DerivedCategory.Plus.ι.map
        ((sectionsIso N).hom.app (op F) ≫
          diagramRestriction ((forgetPoint F).leftOp ⋙ N) (P.index c i) ≫
          (lim (J := Δ₁) (C := M)).rightDerivedFunctorPlus.map (Plus.Q.map aug_i))) =
        (qLower b).mapDerivedCategory.map (DerivedCategory.Plus.ι.map ((sectionsIso N).hom.app (op F))) ≫
          smallRes b (P.B i).A (P.presentation c i) ≫ cancelIso :=
      (congrArg (qLower b).mapDerivedCategory.map
        ((DerivedCategory.Plus.ι.map_comp _ _).trans
          (congrArg (_ ≫ ·) (DerivedCategory.Plus.ι.map_comp _ _)))).trans
        (((qLower b).mapDerivedCategory.map_comp _ _).trans
          (congrArg (_ ≫ ·) ((qLower b).mapDerivedCategory.map_comp _ _)))
    exact hL.symm.trans (h1.trans hR)
  have hrestrict_chain :
      (E_M.mapHomologicalComplex upZ).map (P.restrictAll c) ≫ (limEvalIso K.obj i).hom =
        (submap F N (P.index c i) ≫ (lim (J := Δ₁) (C := M)).mapCochainComplexPlus.map w).hom :=
    (congrArg (· ≫ (limEvalIso K.obj i).hom) (P.restrictAll_evaluation c i)).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (Iso.inv_hom_id (limEvalIso K.obj i))).trans (Category.comp_id _)))
  have hsite_step :
      (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
        (qLowerComplexIso b).hom.app (P.rings.obj i) ≫
        smallRes b (P.B i).A (P.presentation c i) ≫ cancelIso =
      E_Mw.mapDerivedCategory.map (Q.map (((Lw).mapHomologicalComplex upZ).map (P.restrictAll c))) ≫
        E_Mw.mapDerivedCategoryFactors.hom.app
          (((Lw).mapHomologicalComplex upZ).obj ((lim.mapHomologicalComplex upZ).obj K.obj)) ≫
        (qLower b).mapDerivedCategoryFactors.inv.app
          ((E_M.mapHomologicalComplex upZ).obj ((lim.mapHomologicalComplex upZ).obj K.obj)) ≫
        (qLower b).mapDerivedCategory.map
          (Q.map (limEvalIso K.obj i).hom ≫
            DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki)) := by
    have hqL : (qLowerComplexIso b).hom.app (P.rings.obj i) =
        (qLower b).mapDerivedCategoryFactors.inv.app ((qComplex b).obj (P.rings.obj i)) ≫
          (qLower b).mapDerivedCategory.map
            ((DerivedCategory.Plus.QCompιIso M).inv.app
              ((PointResolution.sections N).obj ((qPoints b).rightOp.obj (P.rings.obj i))) ≫
            DerivedCategory.Plus.ι.map
              ((sectionsIso N).hom.app ((qPoints b).rightOp.obj (P.rings.obj i)))) :=
      (qLowerComplexIso_hom_app b (P.rings.obj i)).trans
        (congrArg (_ ≫ ·) (qComplexIso_hom_app b (P.rings.obj i)))
    have hQcomp : (DerivedCategory.Plus.QCompιIso M).inv.app
        ((PointResolution.sections N).obj ((qPoints b).rightOp.obj (P.rings.obj i))) = 𝟙 _ := rfl
    have hqL' : (qLowerComplexIso b).hom.app (P.rings.obj i) =
        (qLower b).mapDerivedCategoryFactors.inv.app ((qComplex b).obj (P.rings.obj i)) ≫
          (qLower b).mapDerivedCategory.map
            (DerivedCategory.Plus.ι.map ((sectionsIso N).hom.app (op F))) :=
      hqL.trans (congrArg (_ ≫ ·) (congrArg (qLower b).mapDerivedCategory.map
        ((congrArg (· ≫ _) hQcomp).trans (Category.id_comp _))))
    have hLHS :
        (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
          (qLowerComplexIso b).hom.app (P.rings.obj i) ≫
          smallRes b (P.B i).A (P.presentation c i) ≫ cancelIso =
        (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
          (qLower b).mapDerivedCategoryFactors.inv.app ((qComplex b).obj (P.rings.obj i)) ≫
          (qLower b).mapDerivedCategory.map
            (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map
                (submap F N (P.index c i) ≫
                  (lim (J := Δ₁) (C := M)).mapCochainComplexPlus.map w)) ≫
              DerivedCategory.Plus.ι.map
                ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki)) :=
      congrArg (_ ≫ ·)
        ((congrArg (· ≫ _) hqL').trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hsub_low.symm)))
    have hnatE : E_Mw.mapDerivedCategory.map
          (Q.map (((Lw).mapHomologicalComplex upZ).map (P.restrictAll c))) ≫
        E_Mw.mapDerivedCategoryFactors.hom.app
          (((Lw).mapHomologicalComplex upZ).obj ((lim.mapHomologicalComplex upZ).obj K.obj)) =
      (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
        Q.map (((qLower b).mapHomologicalComplex upZ).map
          ((E_M.mapHomologicalComplex upZ).map (P.restrictAll c))) :=
      E_Mw.mapDerivedCategoryFactors_hom_naturality
        (((Lw).mapHomologicalComplex upZ).map (P.restrictAll c))
    have hnatL : Q.map (((qLower b).mapHomologicalComplex upZ).map
          ((E_M.mapHomologicalComplex upZ).map (P.restrictAll c))) ≫
        (qLower b).mapDerivedCategoryFactors.inv.app
          ((E_M.mapHomologicalComplex upZ).obj ((lim.mapHomologicalComplex upZ).obj K.obj)) =
      (qLower b).mapDerivedCategoryFactors.inv.app ((qComplex b).obj (P.rings.obj i)) ≫
        (qLower b).mapDerivedCategory.map
          (Q.map ((E_M.mapHomologicalComplex upZ).map (P.restrictAll c))) :=
      (qLower b).mapDerivedCategoryFactors.inv.naturality
        ((E_M.mapHomologicalComplex upZ).map (P.restrictAll c))
    have hcomp_low :
        (qLower b).mapDerivedCategory.map
            (Q.map ((E_M.mapHomologicalComplex upZ).map (P.restrictAll c))) ≫
          (qLower b).mapDerivedCategory.map
            (Q.map (limEvalIso K.obj i).hom ≫
              DerivedCategory.Plus.ι.map
                ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki)) =
        (qLower b).mapDerivedCategory.map
          (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map
              (submap F N (P.index c i) ≫
                (lim (J := Δ₁) (C := M)).mapCochainComplexPlus.map w)) ≫
            DerivedCategory.Plus.ι.map
              ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki)) :=
      ((qLower b).mapDerivedCategory.map_comp _ _).symm.trans
        (congrArg (qLower b).mapDerivedCategory.map
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ _) ((Q.map_comp _ _).symm.trans (congrArg Q.map hrestrict_chain)))))
    have hRHS :
        E_Mw.mapDerivedCategory.map
            (Q.map (((Lw).mapHomologicalComplex upZ).map (P.restrictAll c))) ≫
          E_Mw.mapDerivedCategoryFactors.hom.app
            (((Lw).mapHomologicalComplex upZ).obj ((lim.mapHomologicalComplex upZ).obj K.obj)) ≫
          (qLower b).mapDerivedCategoryFactors.inv.app
            ((E_M.mapHomologicalComplex upZ).obj ((lim.mapHomologicalComplex upZ).obj K.obj)) ≫
          (qLower b).mapDerivedCategory.map
            (Q.map (limEvalIso K.obj i).hom ≫
              DerivedCategory.Plus.ι.map
                ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki)) =
        (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
          (qLower b).mapDerivedCategoryFactors.inv.app ((qComplex b).obj (P.rings.obj i)) ≫
          (qLower b).mapDerivedCategory.map
            (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map
                (submap F N (P.index c i) ≫
                  (lim (J := Δ₁) (C := M)).mapCochainComplexPlus.map w)) ≫
              DerivedCategory.Plus.ι.map
                ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki)) :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hnatE).trans
          ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·)
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ _) hnatL).trans
                  ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hcomp_low)))))))
    exact hLHS.trans hRHS.symm
  have hL0 :
      (E_Mw.mapDerivedCategory.map (P.alternatingSite c).hom ≫
          (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
          (qLowerComplexIso b).hom.app (P.rings.obj i) ≫
          smallRes b (P.B i).A (P.presentation c i)) ≫ cancelIso =
      E_Mw.mapDerivedCategory.map (P.alternatingSite c).hom ≫
        (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
        (qLowerComplexIso b).hom.app (P.rings.obj i) ≫
        smallRes b (P.B i).A (P.presentation c i) ≫ cancelIso :=
    assoc_left5 _ _ _ _ _
  have hfac := (congrArg E_Mw.mapDerivedCategory.map (P.alternatingSite_hom_fac c)).trans
    (E_Mw.mapDerivedCategory.map_comp _ _)
  have hL1 :
      E_Mw.mapDerivedCategory.map (P.alternatingSite c).hom ≫
          (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
          (qLowerComplexIso b).hom.app (P.rings.obj i) ≫
          smallRes b (P.B i).A (P.presentation c i) ≫ cancelIso =
      (E_Mw.mapDerivedCategory.map ((Lw).mapDerivedCategory.map (P.derivedAll c).inv) ≫
          E_Mw.mapDerivedCategory.map
            (((Lw).mapDerivedCategoryFactors.app ((lim.mapHomologicalComplex upZ).obj K.obj)).hom)) ≫
        E_Mw.mapDerivedCategoryFactors.hom.app
          (((Lw).mapHomologicalComplex upZ).obj ((lim.mapHomologicalComplex upZ).obj K.obj)) ≫
        (qLower b).mapDerivedCategoryFactors.inv.app
          ((E_M.mapHomologicalComplex upZ).obj ((lim.mapHomologicalComplex upZ).obj K.obj)) ≫
        (qLower b).mapDerivedCategory.map
          (Q.map (limEvalIso K.obj i).hom ≫
            DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki)) :=
    (congrArg (_ ≫ ·) hsite_step).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) ((E_Mw.mapDerivedCategory.map_comp _ _).symm.trans hfac)))
  have heval_nat := (evalLowerIso c i).hom.naturality (P.derivedAll c).inv
  dsimp only [Functor.comp_map] at heval_nat
  have hQapp := evalLowerIso_hom_app_Q c i ((lim.mapHomologicalComplex upZ).obj K.obj)
  have hstep1 :
      (E_Mw.mapDerivedCategory.map ((Lw).mapDerivedCategory.map (P.derivedAll c).inv) ≫
          E_Mw.mapDerivedCategory.map
            (((Lw).mapDerivedCategoryFactors.app ((lim.mapHomologicalComplex upZ).obj K.obj)).hom)) ≫
        E_Mw.mapDerivedCategoryFactors.hom.app
          (((Lw).mapHomologicalComplex upZ).obj ((lim.mapHomologicalComplex upZ).obj K.obj)) ≫
        (qLower b).mapDerivedCategoryFactors.inv.app
          ((E_M.mapHomologicalComplex upZ).obj ((lim.mapHomologicalComplex upZ).obj K.obj)) ≫
        (qLower b).mapDerivedCategory.map
          (Q.map (limEvalIso K.obj i).hom ≫
            DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki)) =
      E_Mw.mapDerivedCategory.map ((Lw).mapDerivedCategory.map (P.derivedAll c).inv) ≫
        (evalLowerIso c i).hom.app (Q.obj ((lim.mapHomologicalComplex upZ).obj K.obj)) ≫
        (qLower b).mapDerivedCategory.map (E_M.mapDerivedCategoryFactors.hom.app
          ((lim.mapHomologicalComplex upZ).obj K.obj)) ≫
        (qLower b).mapDerivedCategory.map
          (Q.map (limEvalIso K.obj i).hom ≫
            DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki)) := by
    rw [hQapp]
    dsimp only [E_M, E_Mw]
    simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app_assoc]
    rw [Functor.map_comp, Category.assoc]
    rfl
  have hstep2 :
      E_Mw.mapDerivedCategory.map ((Lw).mapDerivedCategory.map (P.derivedAll c).inv) ≫
        (evalLowerIso c i).hom.app (Q.obj ((lim.mapHomologicalComplex upZ).obj K.obj)) ≫
        (qLower b).mapDerivedCategory.map (E_M.mapDerivedCategoryFactors.hom.app
          ((lim.mapHomologicalComplex upZ).obj K.obj)) ≫
        (qLower b).mapDerivedCategory.map
          (Q.map (limEvalIso K.obj i).hom ≫
            DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki)) =
      (evalLowerIso c i).hom.app ((positive (I ⥤ M)).obj (P.alternatingAll c)) ≫
        (qLower b).mapDerivedCategory.map (E_M.mapDerivedCategory.map (P.derivedAll c).inv) ≫
        (qLower b).mapDerivedCategory.map (E_M.mapDerivedCategoryFactors.hom.app
          ((lim.mapHomologicalComplex upZ).obj K.obj)) ≫
        (qLower b).mapDerivedCategory.map
          (Q.map (limEvalIso K.obj i).hom ≫
            DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki)) := by
    dsimp only [E_M, E_Mw]
    rw [← Category.assoc, heval_nat, Category.assoc]
    rfl
  have hstep3 :
      (evalLowerIso c i).hom.app ((positive (I ⥤ M)).obj (P.alternatingAll c)) ≫
        (qLower b).mapDerivedCategory.map (E_M.mapDerivedCategory.map (P.derivedAll c).inv) ≫
        (qLower b).mapDerivedCategory.map (E_M.mapDerivedCategoryFactors.hom.app
          ((lim.mapHomologicalComplex upZ).obj K.obj)) ≫
        (qLower b).mapDerivedCategory.map
          (Q.map (limEvalIso K.obj i).hom ≫
            DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki)) =
      (evalLowerIso c i).hom.app ((positive (I ⥤ M)).obj (P.alternatingAll c)) ≫
        ((qLower b).mapDerivedCategory.map
          ((genericChangePos E_M (P.alternatingAll c)).hom ≫
            (positive M).map (changeAltRead E_M (P.raisedNerves c)).hom ≫
            (genericCompare (P.raisedNerves c ⋙ E_M)).hom) ≫ cancelIso) := by
    congr 1
    exact (((qLower b).mapDerivedCategory.map_comp _ _).trans
        (congrArg (_ ≫ ·) ((qLower b).mapDerivedCategory.map_comp _ _))).symm.trans
      ((congrArg (qLower b).mapDerivedCategory.map (hgen.trans (assoc_left4 _ _ _ _).symm)).trans
        ((qLower b).mapDerivedCategory.map_comp _ _))
  have hstep4 :
      (evalLowerIso c i).hom.app ((positive (I ⥤ M)).obj (P.alternatingAll c)) ≫
        ((qLower b).mapDerivedCategory.map
          ((genericChangePos E_M (P.alternatingAll c)).hom ≫
            (positive M).map (changeAltRead E_M (P.raisedNerves c)).hom ≫
            (genericCompare (P.raisedNerves c ⋙ E_M)).hom) ≫ cancelIso) =
      ((evalLowerIso c i).hom.app ((positive (I ⥤ M)).obj (P.alternatingAll c)) ≫
          (qLower b).mapDerivedCategory.map
            ((genericChangePos E_M (P.alternatingAll c)).hom ≫
              (positive M).map (changeAltRead E_M (P.raisedNerves c)).hom ≫
              (genericCompare (P.raisedNerves c ⋙ E_M)).hom)) ≫ cancelIso :=
    (Category.assoc _ _ _).symm
  exact hL0.trans (hL1.trans (hstep1.trans (hstep2.trans (hstep3.trans hstep4))))

/-- Chain-level identification between any normalized-to-alternating comparison satisfying the
`normalizedAlternating_eval` formula and `genericPassAlt`. -/
private theorem eval_normalized_to_alt (i : I)
    (α : P.exactRealization c ≅ (Lw).mapDerivedCategory.obj ((positive (I ⥤ M)).obj (P.alternatingAll c)))
    (hnorm :
      ((evaluation I Mw).obj i).mapDerivedCategory.map (α.hom ≫
          ((Lw).mapDerivedCategoryFactors.app ((P.alternatingAll c).extend emb)).hom ≫
          Q.map (((Lw).mapExtendIso (P.alternatingAll c) emb).hom ≫
            (collectExtendIso (((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c))).hom)) ≫
        (collectQEval ((((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c)).asFunctor ⋙
          (emb).extendFunctor Mw) i).hom =
      (collectQEval (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙
          qLiftChains W) i).hom ≫
        Q.map (((U₁).mapExtendIso _ emb).hom ≫ HomologicalComplex.extendMap
          (((U₁).mapHomologicalComplex upN).map (System.normalizedInclusion ((P.nerveModules c).obj i)) ≫
            (changeAltIso (U₁) ((P.nerveModules c).obj i)).hom ≫
            (changeAltIso ((evaluation I M).obj i ⋙ qLower b)
              ((genericReadΔ (I ⥤ M)).obj (P.raisedNerves c))).inv) emb)) :
    ((evaluation I Mw).obj i).mapDerivedCategory.map α.hom ≫
        (evalLowerIso c i).hom.app ((positive (I ⥤ M)).obj (P.alternatingAll c)) ≫
        (qLower b).mapDerivedCategory.map
          ((genericChangePos ((evaluation I M).obj i) (P.alternatingAll c)).hom ≫
            (positive M).map (changeAltRead ((evaluation I M).obj i) (P.raisedNerves c)).hom) =
      (collectQEval (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙
          qLiftChains W) i).hom ≫
        (qLiftChainsIso W).hom.app
          ((P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W).obj i) ≫
        (liftComplex W).map
          (NormalizedLimit.inclusion (levelModules (smallNerve b (P.B i).A (P.presentation c i)))) ≫
        (genericPassAlt W (levelModules (smallNerve b (P.B i).A (P.presentation c i)))).hom := by
  let E_Mw := (evaluation I Mw).obj i
  let E_M := (evaluation I M).obj i
  let K₀ := P.alternatingAll c
  let X := levelModules (smallNerve b (P.B i).A (P.presentation c i))
  let ψ₁_iso :
      (E_Mw.mapHomologicalComplex upZ).obj (((Lw).mapHomologicalComplex upZ).obj (K₀.extend emb)) ≅
        ((((Lw).mapHomologicalComplex upN).obj K₀).asFunctor.obj i).extend emb :=
    (E_Mw.mapHomologicalComplex upZ).mapIso
      ((Lw).mapExtendIso K₀ emb ≪≫ collectExtendIso (((Lw).mapHomologicalComplex upN).obj K₀))
  let ψ₂_iso :
      ((qLower b).mapHomologicalComplex upZ).obj ((E_M.mapHomologicalComplex upZ).obj (K₀.extend emb)) ≅
        ((qLower b).mapHomologicalComplex upZ).obj
          (((alternatingCofaceMapComplex M).obj
            ((genericReadΔ M).obj (P.raisedNerves c ⋙ E_M))).extend emb) :=
    ((qLower b).mapHomologicalComplex upZ).mapIso
      (E_M.mapExtendIso K₀ emb ≪≫
        ((emb).extendFunctor M).mapIso (changeAltRead E_M (P.raisedNerves c)))
  have hQ := evalLowerIso_hom_app_Q c i (K₀.extend emb)
  have hLHS1 :
      (evalLowerIso c i).hom.app ((positive (I ⥤ M)).obj K₀) ≫
        (qLower b).mapDerivedCategory.map
          ((genericChangePos E_M K₀).hom ≫
            (positive M).map (changeAltRead E_M (P.raisedNerves c)).hom) =
      E_Mw.mapDerivedCategory.map ((Lw).mapDerivedCategoryFactors.hom.app (K₀.extend emb)) ≫
        E_Mw.mapDerivedCategoryFactors.hom.app (((Lw).mapHomologicalComplex upZ).obj (K₀.extend emb)) ≫
        Q.map ψ₂_iso.hom ≫
        (qLower b).mapDerivedCategoryFactors.inv.app _ := by
    change (evalLowerIso c i).hom.app (Q.obj (K₀.extend emb)) ≫ _ = _
    rw [hQ]
    dsimp only [genericChangePos, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, positive,
      Functor.comp_map, ψ₂_iso]
    simp only [Category.assoc]
    rw [← (qLower b).mapDerivedCategory.map_comp, ← Category.assoc (E_M.mapDerivedCategoryFactors.inv.app _),
      Iso.inv_hom_id_app, Category.id_comp]
    erw [← Q.map_comp]
    congr 1; congr 1
    exact ((qLower b).mapDerivedCategoryFactors.inv.naturality _).symm
  have hnatE :
      E_Mw.mapDerivedCategory.map (Q.map (((Lw).mapExtendIso K₀ emb).hom ≫
          (collectExtendIso (((Lw).mapHomologicalComplex upN).obj K₀)).hom)) ≫
        (collectQEval ((((Lw).mapHomologicalComplex upN).obj K₀).asFunctor ⋙
          (emb).extendFunctor Mw) i).hom =
      E_Mw.mapDerivedCategoryFactors.hom.app (((Lw).mapHomologicalComplex upZ).obj (K₀.extend emb)) ≫
        Q.map ψ₁_iso.hom :=
    E_Mw.mapDerivedCategoryFactors_hom_naturality _
  have hnorm' :
      E_Mw.mapDerivedCategory.map α.hom ≫
        E_Mw.mapDerivedCategory.map ((Lw).mapDerivedCategoryFactors.hom.app (K₀.extend emb)) ≫
        E_Mw.mapDerivedCategoryFactors.hom.app (((Lw).mapHomologicalComplex upZ).obj (K₀.extend emb)) =
      (collectQEval (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙
          qLiftChains W) i).hom ≫
        Q.map ((((U₁).mapExtendIso _ emb).hom ≫ HomologicalComplex.extendMap
          (((U₁).mapHomologicalComplex upN).map (System.normalizedInclusion ((P.nerveModules c).obj i)) ≫
            (changeAltIso (U₁) ((P.nerveModules c).obj i)).hom ≫
            (changeAltIso (E_M ⋙ qLower b)
              ((genericReadΔ (I ⥤ M)).obj (P.raisedNerves c))).inv) emb) ≫ ψ₁_iso.inv) := by
    have hnorm_split :
        E_Mw.mapDerivedCategory.map α.hom ≫
          E_Mw.mapDerivedCategory.map ((Lw).mapDerivedCategoryFactors.hom.app (K₀.extend emb)) ≫
          E_Mw.mapDerivedCategory.map (Q.map (((Lw).mapExtendIso K₀ emb).hom ≫
            (collectExtendIso (((Lw).mapHomologicalComplex upN).obj K₀)).hom)) ≫
          (collectQEval ((((Lw).mapHomologicalComplex upN).obj K₀).asFunctor ⋙
            (emb).extendFunctor Mw) i).hom =
        (collectQEval (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙
            qLiftChains W) i).hom ≫
          Q.map (((U₁).mapExtendIso _ emb).hom ≫ HomologicalComplex.extendMap
            (((U₁).mapHomologicalComplex upN).map (System.normalizedInclusion ((P.nerveModules c).obj i)) ≫
              (changeAltIso (U₁) ((P.nerveModules c).obj i)).hom ≫
              (changeAltIso (E_M ⋙ qLower b)
                ((genericReadΔ (I ⥤ M)).obj (P.raisedNerves c))).inv) emb) := by
      have hm1 : E_Mw.mapDerivedCategory.map (α.hom ≫
          ((Lw).mapDerivedCategoryFactors.app (K₀.extend emb)).hom ≫
          Q.map (((Lw).mapExtendIso K₀ emb).hom ≫
            (collectExtendIso (((Lw).mapHomologicalComplex upN).obj K₀)).hom)) =
        E_Mw.mapDerivedCategory.map α.hom ≫
          E_Mw.mapDerivedCategory.map ((Lw).mapDerivedCategoryFactors.hom.app (K₀.extend emb)) ≫
          E_Mw.mapDerivedCategory.map (Q.map (((Lw).mapExtendIso K₀ emb).hom ≫
            (collectExtendIso (((Lw).mapHomologicalComplex upN).obj K₀)).hom)) := by
        erw [E_Mw.mapDerivedCategory.map_comp, E_Mw.mapDerivedCategory.map_comp]
        rfl
      erw [hm1] at hnorm
      simpa only [Category.assoc] using hnorm
    have hstep :
        (E_Mw.mapDerivedCategory.map α.hom ≫
          E_Mw.mapDerivedCategory.map ((Lw).mapDerivedCategoryFactors.hom.app (K₀.extend emb)) ≫
          E_Mw.mapDerivedCategoryFactors.hom.app (((Lw).mapHomologicalComplex upZ).obj (K₀.extend emb))) ≫
          Q.map ψ₁_iso.hom =
        (collectQEval (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙
            qLiftChains W) i).hom ≫
          Q.map (((U₁).mapExtendIso _ emb).hom ≫ HomologicalComplex.extendMap
            (((U₁).mapHomologicalComplex upN).map (System.normalizedInclusion ((P.nerveModules c).obj i)) ≫
              (changeAltIso (U₁) ((P.nerveModules c).obj i)).hom ≫
              (changeAltIso (E_M ⋙ qLower b)
                ((genericReadΔ (I ⥤ M)).obj (P.raisedNerves c))).inv) emb) := by
      simp only [Category.assoc]
      rw [← hnatE]
      exact hnorm_split
    have hfin := congrArg (· ≫ Q.map ψ₁_iso.inv) hstep
    simp only [Category.assoc, ← Q.map_comp, Iso.hom_inv_id, Q.map_id] at hfin
    erw [Category.comp_id] at hfin
    exact hfin.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Q.map_comp _ _).symm))
  have hRHS :
      (qLiftChainsIso W).hom.app
          ((P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W).obj i) ≫
        (liftComplex W).map (NormalizedLimit.inclusion X) ≫
        (genericPassAlt W X).hom =
      Q.map (((U₁).mapExtendIso _ emb).hom ≫
          HomologicalComplex.extendMap (((U₁).mapHomologicalComplex upN).map
            (NormalizedLimit.inclusion X)) emb ≫
          ((qLower b).mapExtendIso
            (((raise W).mapHomologicalComplex upN).obj ((alternatingCofaceMapComplex _).obj X)) emb).inv ≫
          ((qLower b).mapHomologicalComplex upZ).map
            (HomologicalComplex.extendMap (genericChangeAlt (raise W) X).hom emb)) ≫
        (qLower b).mapDerivedCategoryFactors.inv.app _ := by
    rw [qLiftChainsIso_hom_app, genericPassAlt_eq]
    dsimp only [liftComplex, genericChangePos, positive, Functor.comp_map, Iso.trans_hom,
      Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv]
    have hU : (U₁).mapDerivedCategoryFactors.inv.app ((normComplex X).extend emb) ≫
        (U₁).mapDerivedCategory.map (Q.map (HomologicalComplex.extendMap (NormalizedLimit.inclusion X) emb)) ≫
        (U₁).mapDerivedCategoryFactors.hom.app (((alternatingCofaceMapComplex _).obj X).extend emb) =
      Q.map (((U₁).mapHomologicalComplex upZ).map
        (HomologicalComplex.extendMap (NormalizedLimit.inclusion X) emb)) := by
      rw [← Category.assoc]
      erw [← (U₁).mapDerivedCategoryFactors.inv.naturality]
      rw [Category.assoc]
      erw [Iso.inv_hom_id_app, Category.comp_id]
      rfl
    have hL : (qLower b).mapDerivedCategoryFactors.inv.app _ ≫
        (qLower b).mapDerivedCategory.map (Q.map
          (HomologicalComplex.extendMap (genericChangeAlt (raise W) X).hom emb)) =
      Q.map (((qLower b).mapHomologicalComplex upZ).map
        (HomologicalComplex.extendMap (genericChangeAlt (raise W) X).hom emb)) ≫
        (qLower b).mapDerivedCategoryFactors.inv.app _ :=
      ((qLower b).mapDerivedCategoryFactors.inv.naturality _).symm
    have hU_ext :
        ((U₁).mapHomologicalComplex upZ).map
            (HomologicalComplex.extendMap (NormalizedLimit.inclusion X) emb) ≫
          ((U₁).mapExtendIso ((alternatingCofaceMapComplex _).obj X) emb).hom =
        ((U₁).mapExtendIso (normComplex X) emb).hom ≫
          HomologicalComplex.extendMap
            (((U₁).mapHomologicalComplex upN).map (NormalizedLimit.inclusion X)) emb :=
      (U₁).mapExtendIso_hom_naturality (NormalizedLimit.inclusion X) emb
    calc
      (U₁).mapDerivedCategoryFactors.inv.app ((normComplex X).extend emb) ≫
          (U₁).mapDerivedCategory.map (Q.map (HomologicalComplex.extendMap (NormalizedLimit.inclusion X) emb)) ≫
          ((U₁).mapDerivedCategoryFactors.hom.app (((alternatingCofaceMapComplex _).obj X).extend emb) ≫
            Q.map (((U₁).mapExtendIso ((alternatingCofaceMapComplex _).obj X) emb).hom)) ≫
          (Q.map (((qLower b).mapExtendIso
            (((raise W).mapHomologicalComplex upN).obj ((alternatingCofaceMapComplex _).obj X)) emb).inv) ≫
            (qLower b).mapDerivedCategoryFactors.inv.app _) ≫
          (qLower b).mapDerivedCategory.map (Q.map
            (HomologicalComplex.extendMap (genericChangeAlt (raise W) X).hom emb))
        = ((U₁).mapDerivedCategoryFactors.inv.app ((normComplex X).extend emb) ≫
            (U₁).mapDerivedCategory.map (Q.map (HomologicalComplex.extendMap (NormalizedLimit.inclusion X) emb)) ≫
            (U₁).mapDerivedCategoryFactors.hom.app (((alternatingCofaceMapComplex _).obj X).extend emb)) ≫
          Q.map (((U₁).mapExtendIso ((alternatingCofaceMapComplex _).obj X) emb).hom) ≫
          Q.map (((qLower b).mapExtendIso
            (((raise W).mapHomologicalComplex upN).obj ((alternatingCofaceMapComplex _).obj X)) emb).inv) ≫
          ((qLower b).mapDerivedCategoryFactors.inv.app _ ≫
            (qLower b).mapDerivedCategory.map (Q.map
              (HomologicalComplex.extendMap (genericChangeAlt (raise W) X).hom emb))) := by
            simp only [Category.assoc]
      _ = Q.map (((U₁).mapHomologicalComplex upZ).map
            (HomologicalComplex.extendMap (NormalizedLimit.inclusion X) emb)) ≫
          Q.map (((U₁).mapExtendIso ((alternatingCofaceMapComplex _).obj X) emb).hom) ≫
          Q.map (((qLower b).mapExtendIso
            (((raise W).mapHomologicalComplex upN).obj ((alternatingCofaceMapComplex _).obj X)) emb).inv) ≫
          Q.map (((qLower b).mapHomologicalComplex upZ).map
            (HomologicalComplex.extendMap (genericChangeAlt (raise W) X).hom emb)) ≫
          (qLower b).mapDerivedCategoryFactors.inv.app _ := by
            rw [hU, hL]
      _ = Q.map (((U₁).mapExtendIso (normComplex X) emb).hom ≫
            HomologicalComplex.extendMap (((U₁).mapHomologicalComplex upN).map
              (NormalizedLimit.inclusion X)) emb ≫
            ((qLower b).mapExtendIso
              (((raise W).mapHomologicalComplex upN).obj ((alternatingCofaceMapComplex _).obj X)) emb).inv ≫
            ((qLower b).mapHomologicalComplex upZ).map
              (HomologicalComplex.extendMap (genericChangeAlt (raise W) X).hom emb)) ≫
          (qLower b).mapDerivedCategoryFactors.inv.app _ := by
            have hq :
                Q.map (((U₁).mapHomologicalComplex upZ).map
                    (HomologicalComplex.extendMap (NormalizedLimit.inclusion X) emb)) ≫
                  Q.map (((U₁).mapExtendIso ((alternatingCofaceMapComplex _).obj X) emb).hom) ≫
                  Q.map (((qLower b).mapExtendIso
                    (((raise W).mapHomologicalComplex upN).obj ((alternatingCofaceMapComplex _).obj X)) emb).inv) ≫
                  Q.map (((qLower b).mapHomologicalComplex upZ).map
                    (HomologicalComplex.extendMap (genericChangeAlt (raise W) X).hom emb)) =
                Q.map (((U₁).mapExtendIso (normComplex X) emb).hom ≫
                  HomologicalComplex.extendMap (((U₁).mapHomologicalComplex upN).map
                    (NormalizedLimit.inclusion X)) emb ≫
                  ((qLower b).mapExtendIso
                    (((raise W).mapHomologicalComplex upN).obj ((alternatingCofaceMapComplex _).obj X)) emb).inv ≫
                  ((qLower b).mapHomologicalComplex upZ).map
                    (HomologicalComplex.extendMap (genericChangeAlt (raise W) X).hom emb)) := by
              erw [← Q.map_comp, ← Q.map_comp, ← Q.map_comp]
              congr 1
              rw [← Category.assoc, ← Category.assoc, hU_ext]
            simpa only [Category.assoc] using
              congrArg (· ≫ (qLower b).mapDerivedCategoryFactors.inv.app _) hq
  have hchain :
      ((((U₁).mapExtendIso _ emb).hom ≫ HomologicalComplex.extendMap
          (((U₁).mapHomologicalComplex upN).map (System.normalizedInclusion ((P.nerveModules c).obj i)) ≫
            (changeAltIso (U₁) ((P.nerveModules c).obj i)).hom ≫
            (changeAltIso (E_M ⋙ qLower b)
              ((genericReadΔ (I ⥤ M)).obj (P.raisedNerves c))).inv) emb) ≫ ψ₁_iso.inv) ≫ ψ₂_iso.hom =
      ((U₁).mapExtendIso _ emb).hom ≫
        HomologicalComplex.extendMap (((U₁).mapHomologicalComplex upN).map
          (NormalizedLimit.inclusion X)) emb ≫
        ((qLower b).mapExtendIso
          (((raise W).mapHomologicalComplex upN).obj ((alternatingCofaceMapComplex _).obj X)) emb).inv ≫
        ((qLower b).mapHomologicalComplex upZ).map
          (HomologicalComplex.extendMap (genericChangeAlt (raise W) X).hom emb) := by
    apply (Iso.eq_comp_inv ψ₂_iso).mp
    apply HomologicalComplex.hom_ext
    rintro (n | n)
    · let isoR := ((E_M ⋙ qLower b).mapIso (K₀.extendXIso emb (i := n) rfl))
      apply (cancel_mono isoR.hom).mp
      have hψ₁ : ψ₁_iso.hom.f n ≫
          (((((Lw).mapHomologicalComplex upN).obj K₀).asFunctor.obj i).extendXIso emb (i := n) rfl).hom =
        isoR.hom := by
        have hdef : ψ₁_iso.hom =
            (E_Mw.mapHomologicalComplex upZ).map ((Lw).mapExtendIso K₀ emb).hom ≫
              (E_Mw.mapHomologicalComplex upZ).map
                (collectExtendIso (((Lw).mapHomologicalComplex upN).obj K₀)).hom :=
          (E_Mw.mapHomologicalComplex upZ).map_comp _ _
        rw [hdef, HomologicalComplex.comp_f]
        erw [Category.assoc,
          E_Mw.mapExtendIso_hom_f_comp_extendXIso (((Lw).mapHomologicalComplex upN).obj K₀) emb (i := n) rfl,
          ← E_Mw.map_comp, (Lw).mapExtendIso_hom_f_comp_extendXIso K₀ emb (i := n) rfl]
        rfl
      have hψ₁_inv : ψ₁_iso.inv.f n ≫ isoR.hom =
          (((((Lw).mapHomologicalComplex upN).obj K₀).asFunctor.obj i).extendXIso emb (i := n) rfl).hom := by
        rw [← hψ₁]
        erw [← Category.assoc, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
          HomologicalComplex.id_f, Category.id_comp]
      have hψ₂ : ψ₂_iso.hom.f n ≫
          (qLower b).map ((((alternatingCofaceMapComplex M).obj
            ((genericReadΔ M).obj (P.raisedNerves c ⋙ E_M))).extendXIso emb (i := n) rfl).hom) =
        isoR.hom := by
        have hdef : ψ₂_iso.hom =
            ((qLower b).mapHomologicalComplex upZ).map (E_M.mapExtendIso K₀ emb).hom ≫
              ((qLower b).mapHomologicalComplex upZ).map
                (HomologicalComplex.extendMap (changeAltRead E_M (P.raisedNerves c)).hom emb) :=
          ((qLower b).mapHomologicalComplex upZ).map_comp _ _
        rw [hdef, HomologicalComplex.comp_f]
        erw [Category.assoc, ← (qLower b).map_comp,
          HomologicalComplex.extendMap_f_comp_extendXIso _ emb (i := n) rfl]
        have hch : (changeAltRead E_M (P.raisedNerves c)).hom.f n = 𝟙 _ :=
          genericChangeAlt_hom_f E_M ((genericReadΔ (I ⥤ M)).obj (P.raisedNerves c)) n
        erw [hch, Category.comp_id]
        erw [← (qLower b).map_comp, E_M.mapExtendIso_hom_f_comp_extendXIso K₀ emb (i := n) rfl]
        rfl
      have hψ₂_inv : ψ₂_iso.inv.f n ≫ isoR.hom =
          (qLower b).map ((((alternatingCofaceMapComplex M).obj
            ((genericReadΔ M).obj (P.raisedNerves c ⋙ E_M))).extendXIso emb (i := n) rfl).hom) := by
        rw [← hψ₂]
        erw [← Category.assoc, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
          HomologicalComplex.id_f, Category.id_comp]
      have hLHS_n :
          ((((U₁).mapExtendIso _ emb).hom ≫ HomologicalComplex.extendMap
              (((U₁).mapHomologicalComplex upN).map (System.normalizedInclusion ((P.nerveModules c).obj i)) ≫
                (changeAltIso (U₁) ((P.nerveModules c).obj i)).hom ≫
                (changeAltIso (E_M ⋙ qLower b)
                  ((genericReadΔ (I ⥤ M)).obj (P.raisedNerves c))).inv) emb) ≫ ψ₁_iso.inv).f n ≫ isoR.hom =
          (U₁).map (((normComplex X).extendXIso emb (i := n) rfl).hom) ≫
            (U₁).map ((NormalizedLimit.inclusion X).f n) := by
        erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, Category.assoc,
          hψ₁_inv, HomologicalComplex.extendMap_f_comp_extendXIso _ emb (i := n) rfl,
          ← Category.assoc, (U₁).mapExtendIso_hom_f_comp_extendXIso _ emb (i := n) rfl]
        congr 1
      have hRHS_n :
          (((U₁).mapExtendIso _ emb).hom ≫
            HomologicalComplex.extendMap (((U₁).mapHomologicalComplex upN).map
              (NormalizedLimit.inclusion X)) emb ≫
            ((qLower b).mapExtendIso
              (((raise W).mapHomologicalComplex upN).obj ((alternatingCofaceMapComplex _).obj X)) emb).inv ≫
            ((qLower b).mapHomologicalComplex upZ).map
              (HomologicalComplex.extendMap (genericChangeAlt (raise W) X).hom emb) ≫ ψ₂_iso.inv).f n ≫ isoR.hom =
          (U₁).map (((normComplex X).extendXIso emb (i := n) rfl).hom) ≫
            (U₁).map ((NormalizedLimit.inclusion X).f n) := by
        erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
          HomologicalComplex.comp_f, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
          hψ₂_inv, ← (qLower b).map_comp, HomologicalComplex.extendMap_f_comp_extendXIso _ emb (i := n) rfl]
        have hgc : (genericChangeAlt (raise W) X).hom.f n = 𝟙 _ := genericChangeAlt_hom_f (raise W) X n
        erw [hgc, Category.comp_id]
        have hqL : (((qLower b).mapExtendIso
            (((raise W).mapHomologicalComplex upN).obj ((alternatingCofaceMapComplex _).obj X)) emb).inv.f n) ≫
            (qLower b).map ((((raise W).mapHomologicalComplex upN).obj
              ((alternatingCofaceMapComplex _).obj X)).extendXIso emb (i := n) rfl).hom =
          ((((U₁).mapHomologicalComplex upN).obj ((alternatingCofaceMapComplex _).obj X)).extendXIso
            emb (i := n) rfl).hom := by
          have h := (qLower b).mapExtendIso_hom_f_comp_extendXIso
            (((raise W).mapHomologicalComplex upN).obj ((alternatingCofaceMapComplex _).obj X))
            emb (i := n) rfl
          rw [← h]
          erw [← Category.assoc, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
            HomologicalComplex.id_f, Category.id_comp]
          rfl
        have hstepA :
            ((HomologicalComplex.extendMap (((U₁).mapHomologicalComplex upN).map
                (NormalizedLimit.inclusion X)) emb).f n) ≫
              ((((U₁).mapHomologicalComplex upN).obj
                ((alternatingCofaceMapComplex _).obj X)).extendXIso emb (i := n) rfl).hom =
            ((((U₁).mapHomologicalComplex upN).obj (normComplex X)).extendXIso emb (i := n) rfl).hom ≫
              (U₁).map ((NormalizedLimit.inclusion X).f n) :=
          HomologicalComplex.extendMap_f_comp_extendXIso _ emb (i := n) rfl
        have hstepB :
            ((U₁).mapExtendIso (normComplex X) emb).hom.f n ≫
              ((((U₁).mapHomologicalComplex upN).obj (normComplex X)).extendXIso emb (i := n) rfl).hom =
            (U₁).map (((normComplex X).extendXIso emb (i := n) rfl).hom) :=
          (U₁).mapExtendIso_hom_f_comp_extendXIso (normComplex X) emb (i := n) rfl
        exact (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hqL)).trans
          ((congrArg (_ ≫ ·) hstepA).trans
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hstepB)))
      exact hLHS_n.trans hRHS_n.symm
    · exact ((U₁).map_isZero ((normComplex X).isZero_extend_X emb (.negSucc n)
        (fun k => by simp only [ComplexShape.embeddingUpNat_f]; omega))).eq_of_src _ _
  have hL_fin := congrArg (· ≫ Q.map ψ₂_iso.hom ≫ (qLower b).mapDerivedCategoryFactors.inv.app _) hnorm'
  simp only [Category.assoc] at hL_fin
  have hstep1 := congrArg (E_Mw.mapDerivedCategory.map α.hom ≫ ·) hLHS1
  have hstep2 :
      ((collectQEval (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙
          qLiftChains W) i).hom ≫
        Q.map ((((U₁).mapExtendIso _ emb).hom ≫ HomologicalComplex.extendMap
          (((U₁).mapHomologicalComplex upN).map (System.normalizedInclusion ((P.nerveModules c).obj i)) ≫
            (changeAltIso (U₁) ((P.nerveModules c).obj i)).hom ≫
            (changeAltIso (E_M ⋙ qLower b)
              ((genericReadΔ (I ⥤ M)).obj (P.raisedNerves c))).inv) emb) ≫ ψ₁_iso.inv)) ≫
        Q.map ψ₂_iso.hom ≫ (qLower b).mapDerivedCategoryFactors.inv.app _ =
      (collectQEval (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙
          qLiftChains W) i).hom ≫
        (qLiftChainsIso W).hom.app
          ((P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W).obj i) ≫
        (liftComplex W).map (NormalizedLimit.inclusion X) ≫
        (genericPassAlt W X).hom := by
    rw [hRHS, Category.assoc]
    congr 1
    erw [← Category.assoc (Q.map _), ← Q.map_comp, hchain]
    rfl
  exact hstep1.trans (hL_fin.trans hstep2)

private theorem eval_qRealize_natural
    {F G : I ⥤ CochainComplex (ModuleCat.{0} W) ℕ} (η : F ⟶ G) (i : I) :
    ((evaluation I Mw).obj i).mapDerivedCategory.map
        (Q.map (collectQ.map (Functor.whiskerRight η (qLiftChains W)))) ≫
      (collectQEval (G ⋙ qLiftChains W) i).hom ≫
      (qLiftChainsIso W).hom.app (G.obj i) =
    (collectQEval (F ⋙ qLiftChains W) i).hom ≫
      (qLiftChainsIso W).hom.app (F.obj i) ≫
      (liftComplex W).map (η.app i) := by
  have h1 := ((evaluation I Mw).obj i).mapDerivedCategoryFactors_hom_naturality
    (collectQ.map (Functor.whiskerRight η (qLiftChains W)))
  have h2 := (qLiftChainsIso W).hom.naturality (η.app i)
  exact square_paste h1 h2

private theorem liftComplex_map_norm {X Y : SimplexCategory ⥤ CommAlgCat.{0} W} (f : X ⟶ Y) :
    (liftComplex W).map
        (((Functor.whiskeringRight SimplexCategory (CommAlgCat.{0} W) (ModuleCat.{0} W)).obj
          (modules W) ⋙ Hab.PeriodNormalization.moduleNormalization W).map f) =
      liftNormalizedMap f :=
  rfl

/-- Evaluation of `P.periodExactRealizationIso c` at `i : I` recovers
`liftNormalizedMap (blockNerveIso ...).hom`. -/
private theorem eval_periodExactRealizationIso (i : I) :
    ((evaluation I Mw).obj i).mapDerivedCategory.map (P.periodExactRealizationIso c).hom ≫
        (collectQEval (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙
          qLiftChains W) i).hom ≫
        (qLiftChainsIso W).hom.app
          ((P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W).obj i) =
      (collectQEval (P.normalized c ⋙ qLiftChains W) i).hom ≫
        (qLiftChainsIso W).hom.app ((P.normalized c).obj i) ≫
        liftNormalizedMap (blockNerveIso c (P.B i).q (P.B i).A (P.B i).φ).hom := by
  have h := eval_qRealize_natural c (P.normalizedExactIso c).hom i
  have hmap : (liftComplex W).map ((P.normalizedExactIso c).hom.app i) =
      liftNormalizedMap (blockNerveIso c (P.B i).q (P.B i).A (P.B i).φ).hom :=
    liftComplex_map_norm c (blockNerveIso c (P.B i).q (P.B i).A (P.B i).φ).hom
  exact h.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hmap))

/-- Shared core assembly: for any normalized-to-alternating iso `α` satisfying the
`normalizedAlternating_eval` formula, the three-step composite evaluates to `P.realizationAt c i`. -/
private theorem eval_three_step (i : I)
    (α : P.exactRealization c ≅ (Lw).mapDerivedCategory.obj ((positive (I ⥤ M)).obj (P.alternatingAll c)))
    (hnorm :
      ((evaluation I Mw).obj i).mapDerivedCategory.map (α.hom ≫
          ((Lw).mapDerivedCategoryFactors.app ((P.alternatingAll c).extend emb)).hom ≫
          Q.map (((Lw).mapExtendIso (P.alternatingAll c) emb).hom ≫
            (collectExtendIso (((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c))).hom)) ≫
        (collectQEval ((((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c)).asFunctor ⋙
          (emb).extendFunctor Mw) i).hom =
      (collectQEval (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙
          qLiftChains W) i).hom ≫
        Q.map (((U₁).mapExtendIso _ emb).hom ≫ HomologicalComplex.extendMap
          (((U₁).mapHomologicalComplex upN).map (System.normalizedInclusion ((P.nerveModules c).obj i)) ≫
            (changeAltIso (U₁) ((P.nerveModules c).obj i)).hom ≫
            (changeAltIso ((evaluation I M).obj i ⋙ qLower b)
              ((genericReadΔ (I ⥤ M)).obj (P.raisedNerves c))).inv) emb)) :
    ((evaluation I Mw).obj i).mapDerivedCategory.map
          ((P.periodExactRealizationIso c).hom ≫ α.hom ≫ (P.alternatingSite c).hom) ≫
        (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
        (qLowerComplexIso b).hom.app (P.rings.obj i) =
      (P.realizationAt c i).hom := by
  let E_Mw := (evaluation I Mw).obj i
  have := smallRes_isIso_period c (P.B i).A (P.presentation c i)
  apply (cancel_mono (smallRes b (P.B i).A (P.presentation c i))).mp
  have hRHS : (P.realizationAt c i).hom ≫ smallRes b (P.B i).A (P.presentation c i) =
      (collectQEval (P.normalized c ⋙ qLiftChains W) i).hom ≫
        (qLiftChainsIso W).hom.app ((P.normalized c).obj i) ≫
        (labelledN c (P.B i).q (P.B i).A (P.B i).φ).hom := by
    rw [P.realizationAt_hom c i, ← P.restriction_hom_app c i]
    erw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc,
      P.normalizedTotal_hom_app c i]
    rfl
  have hsplit : (qLower b).mapDerivedCategory.map
        ((genericChangePos ((evaluation I M).obj i) (P.alternatingAll c)).hom ≫
          (positive M).map (changeAltRead ((evaluation I M).obj i) (P.raisedNerves c)).hom ≫
          (genericCompare (P.raisedNerves c ⋙ (evaluation I M).obj i)).hom) =
      (qLower b).mapDerivedCategory.map
          ((genericChangePos ((evaluation I M).obj i) (P.alternatingAll c)).hom ≫
            (positive M).map (changeAltRead ((evaluation I M).obj i) (P.raisedNerves c)).hom) ≫
        (qLower b).mapDerivedCategory.map
          (genericCompare (P.raisedNerves c ⋙ (evaluation I M).obj i)).hom := by
    rw [← Functor.map_comp, Category.assoc]
  have hmid :
      E_Mw.mapDerivedCategory.map α.hom ≫
          (evalLowerIso c i).hom.app ((positive (I ⥤ M)).obj (P.alternatingAll c)) ≫
          (qLower b).mapDerivedCategory.map
            ((genericChangePos ((evaluation I M).obj i) (P.alternatingAll c)).hom ≫
              (positive M).map (changeAltRead ((evaluation I M).obj i) (P.raisedNerves c)).hom ≫
              (genericCompare (P.raisedNerves c ⋙ (evaluation I M).obj i)).hom) =
        (collectQEval (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙
            qLiftChains W) i).hom ≫
          (qLiftChainsIso W).hom.app
            ((P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W).obj i) ≫
          (normalizationLimit (smallNerve b (P.B i).A (P.presentation c i))).hom := by
    have h1 := congrArg (· ≫ (qLower b).mapDerivedCategory.map
      (genericCompare (P.raisedNerves c ⋙ (evaluation I M).obj i)).hom)
      (eval_normalized_to_alt c P i α hnorm)
    have hL : E_Mw.mapDerivedCategory.map α.hom ≫
          (evalLowerIso c i).hom.app ((positive (I ⥤ M)).obj (P.alternatingAll c)) ≫
          (qLower b).mapDerivedCategory.map
            ((genericChangePos ((evaluation I M).obj i) (P.alternatingAll c)).hom ≫
              (positive M).map (changeAltRead ((evaluation I M).obj i) (P.raisedNerves c)).hom ≫
              (genericCompare (P.raisedNerves c ⋙ (evaluation I M).obj i)).hom) =
        (E_Mw.mapDerivedCategory.map α.hom ≫
          (evalLowerIso c i).hom.app ((positive (I ⥤ M)).obj (P.alternatingAll c)) ≫
          (qLower b).mapDerivedCategory.map
            ((genericChangePos ((evaluation I M).obj i) (P.alternatingAll c)).hom ≫
              (positive M).map (changeAltRead ((evaluation I M).obj i) (P.raisedNerves c)).hom)) ≫
          (qLower b).mapDerivedCategory.map
            (genericCompare (P.raisedNerves c ⋙ (evaluation I M).obj i)).hom := by
      rw [hsplit]
      exact (assoc_left4 _ _ _ _).symm
    have hR : ((collectQEval (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙
              qLiftChains W) i).hom ≫
            (qLiftChainsIso W).hom.app
              ((P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W).obj i) ≫
            (liftComplex W).map
              (NormalizedLimit.inclusion (levelModules (smallNerve b (P.B i).A (P.presentation c i)))) ≫
            (genericPassAlt W (levelModules (smallNerve b (P.B i).A (P.presentation c i)))).hom) ≫
          (qLower b).mapDerivedCategory.map
            (genericCompare (P.raisedNerves c ⋙ (evaluation I M).obj i)).hom =
        (collectQEval (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙
            qLiftChains W) i).hom ≫
          (qLiftChainsIso W).hom.app
            ((P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W).obj i) ≫
          (normalizationLimit (smallNerve b (P.B i).A (P.presentation c i))).hom := by
      refine (assoc_left5 _ _ _ _ _).trans ?_
      exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
        (normalizationLimit_hom_eq (smallNerve b (P.B i).A (P.presentation c i))).symm)
    exact hL.trans (h1.trans hR)
  have hstep1 :
      (E_Mw.mapDerivedCategory.map ((P.periodExactRealizationIso c).hom ≫ α.hom ≫ (P.alternatingSite c).hom) ≫
          (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
          (qLowerComplexIso b).hom.app (P.rings.obj i)) ≫
        smallRes b (P.B i).A (P.presentation c i) =
      E_Mw.mapDerivedCategory.map (P.periodExactRealizationIso c).hom ≫
        E_Mw.mapDerivedCategory.map α.hom ≫
        (E_Mw.mapDerivedCategory.map (P.alternatingSite c).hom ≫
          (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
          (qLowerComplexIso b).hom.app (P.rings.obj i) ≫
          smallRes b (P.B i).A (P.presentation c i)) := by
    rw [E_Mw.mapDerivedCategory.map_comp, E_Mw.mapDerivedCategory.map_comp]
    exact assoc_nested6 _ _ _ _ _ _
  have hstep2 :
      E_Mw.mapDerivedCategory.map (P.periodExactRealizationIso c).hom ≫
        E_Mw.mapDerivedCategory.map α.hom ≫
        (E_Mw.mapDerivedCategory.map (P.alternatingSite c).hom ≫
          (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
          (qLowerComplexIso b).hom.app (P.rings.obj i) ≫
          smallRes b (P.B i).A (P.presentation c i)) =
      E_Mw.mapDerivedCategory.map (P.periodExactRealizationIso c).hom ≫
        (collectQEval (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙
            qLiftChains W) i).hom ≫
        (qLiftChainsIso W).hom.app
          ((P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W).obj i) ≫
        (normalizationLimit (smallNerve b (P.B i).A (P.presentation c i))).hom :=
    congrArg (E_Mw.mapDerivedCategory.map (P.periodExactRealizationIso c).hom ≫ ·)
      ((congrArg (E_Mw.mapDerivedCategory.map α.hom ≫ ·) (eval_alternatingSite c P i)).trans hmid)
  have hstep3 :
      E_Mw.mapDerivedCategory.map (P.periodExactRealizationIso c).hom ≫
        (collectQEval (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙
            qLiftChains W) i).hom ≫
        (qLiftChainsIso W).hom.app
          ((P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W).obj i) ≫
        (normalizationLimit (smallNerve b (P.B i).A (P.presentation c i))).hom =
      (collectQEval (P.normalized c ⋙ qLiftChains W) i).hom ≫
        (qLiftChainsIso W).hom.app ((P.normalized c).obj i) ≫
        (labelledN c (P.B i).q (P.B i).A (P.B i).φ).hom := by
    rw [labelledN_hom]
    exact (assoc_left4 _ _ _ _).symm.trans
      ((congrArg (· ≫ _) (eval_periodExactRealizationIso c P i)).trans (assoc_left4 _ _ _ _))
  exact hstep1.trans (hstep2.trans (hstep3.trans hRHS.symm))

end EvalCore

end System

end Masullo.Foundations.PrismaticSite.PeriodLabels

public section

namespace Masullo.Foundations.PrismaticSite.PeriodLabels

namespace System

section PeriodSiteEval

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
  {I : Type} [PartialOrder I] (P : System I)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic chosenSmallEnvelopes

local notation "b" => QBase.period c
local notation "W" => QBase.ring (QBase.period c)
local notation "Mw" => (ModuleCat W : Type 2)

/-- The exposed block realization isomorphism `periodExactRealizationIso` coincides with
`periodExactIso`. -/
theorem periodExactRealizationIso_eq_periodExactIso :
    P.periodExactRealizationIso c = P.periodExactIso c := by
  have hblk : P.blockNervesIso c = P.exactBlock c := by
    apply Iso.ext
    apply NatTrans.ext
    funext i
    exact (P.exactBlock_hom_app c i).symm ▸ (P.block_eq c i).symm ▸ rfl
  apply Iso.ext
  rw [P.periodExactIso_hom c]
  exact congrArg (fun e : P.periodNerves c ≅ P.exactNerves c =>
    (qRealize W).map (Functor.whiskerRight e.hom
      ((Functor.whiskeringRight _ _ _).obj (modules W) ⋙
        Hab.PeriodNormalization.moduleNormalization W))) hblk

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104; BS Remark 16.16, p. 113.
Evaluating `P.periodSiteIso c` at any index `i : I` recovers `P.realizationAt c i` on the nose. -/
theorem periodSiteIso_eval (i : I) :
    ((evaluation I Mw).obj i).mapDerivedCategory.map (P.periodSiteIso c).hom ≫
        (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
        (qLowerComplexIso b).hom.app (P.rings.obj i) =
      (P.realizationAt c i).hom := by
  rw [P.periodSiteIso_hom c, P.exactNormalizationIso_hom c,
    ← periodExactRealizationIso_eq_periodExactIso c P]
  exact eval_three_step c P i (P.normalizedAlternating c) (P.normalizedAlternating_eval c i)

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104; BS Remark 16.16, p. 113.
Evaluating the choice-free `SystemHom`-natural `P.canonicalPeriodSiteIso c` at any index `i : I`
recovers `P.realizationAt c i` on the nose. -/
theorem canonicalPeriodSiteIso_eval (i : I) :
    ((evaluation I Mw).obj i).mapDerivedCategory.map (P.canonicalPeriodSiteIso c).hom ≫
        (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
        (qLowerComplexIso b).hom.app (P.rings.obj i) =
      (P.realizationAt c i).hom := by
  rw [P.canonicalPeriodSiteIso_hom c, P.alternatingSiteExposed_eq_alternatingSite c]
  exact eval_three_step c P i (P.normalizedAlternatingExposed c)
    (P.normalizedAlternatingExposed_eval c i)

/-- At every chart index `i : I`, the evaluations of `canonicalPeriodSiteIso` and `periodSiteIso`
coincide on the nose. -/
theorem canonicalPeriodSiteIso_eval_eq_periodSiteIso_eval (i : I) :
    ((evaluation I Mw).obj i).mapDerivedCategory.map (P.canonicalPeriodSiteIso c).hom =
      ((evaluation I Mw).obj i).mapDerivedCategory.map (P.periodSiteIso c).hom := by
  apply (Iso.cancel_iso_hom_right _ _
    (collectQEval (P.rings ⋙ qLowerComplex b) i ≪≫ (qLowerComplexIso b).app (P.rings.obj i))).mp
  change ((evaluation I Mw).obj i).mapDerivedCategory.map (P.canonicalPeriodSiteIso c).hom ≫
      (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
      (qLowerComplexIso b).hom.app (P.rings.obj i) =
    ((evaluation I Mw).obj i).mapDerivedCategory.map (P.periodSiteIso c).hom ≫
      (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
      (qLowerComplexIso b).hom.app (P.rings.obj i)
  exact (canonicalPeriodSiteIso_eval c P i).trans (periodSiteIso_eval c P i).symm

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104; BS Remark 16.16, p. 113.
Evaluating `P.canonicalPeriodSiteIso c` at `i : I` and restricting along `smallRes` recovers the
local normalized block comparison `labelledN` on the nose. -/
theorem canonicalPeriodSiteIso_eval_restrict (i : I) :
    ((evaluation I Mw).obj i).mapDerivedCategory.map (P.canonicalPeriodSiteIso c).hom ≫
        (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
        (qLowerComplexIso b).hom.app (P.rings.obj i) ≫
        smallRes b (P.B i).A (P.presentation c i) =
      (collectQEval (P.normalized c ⋙ qLiftChains W) i).hom ≫
        (qLiftChainsIso W).hom.app ((P.normalized c).obj i) ≫
        (labelledN c (P.B i).q (P.B i).A (P.B i).φ).hom := by
  have h1 := congrArg (· ≫ smallRes b (P.B i).A (P.presentation c i))
    (canonicalPeriodSiteIso_eval c P i)
  have h2 : (P.realizationAt c i).hom ≫ smallRes b (P.B i).A (P.presentation c i) =
      (collectQEval (P.normalized c ⋙ qLiftChains W) i).hom ≫
        (qLiftChainsIso W).hom.app ((P.normalized c).obj i) ≫
        (labelledN c (P.B i).q (P.B i).A (P.B i).φ).hom := by
    rw [P.realizationAt_hom c i, ← P.restriction_hom_app c i]
    erw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc,
      P.normalizedTotal_hom_app c i]
    rfl
  exact (assoc_left4 _ _ _ _).symm.trans (h1.trans h2)

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104; BS Remark 16.16, p. 113.
Precomposing evaluated `P.canonicalPeriodSiteIso c` with `labelledComparison` (through the
evaluation/lifting identifications on normalized envelopes) recovers `labelledPeriodIso` on the
nose at every chart index `i : I`. -/
theorem canonicalPeriodSiteIso_eval_labelledPeriod (i : I) :
    (labelledComparison c (P.B i).q (P.B i).A (P.B i).φ).hom ≫
        (qLiftChainsIso W).inv.app ((P.normalized c).obj i) ≫
        (collectQEval (P.normalized c ⋙ qLiftChains W) i).inv ≫
        ((evaluation I Mw).obj i).mapDerivedCategory.map (P.canonicalPeriodSiteIso c).hom ≫
        (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
        (qLowerComplexIso b).hom.app (P.rings.obj i) =
      (labelledPeriodIso c (P.B i).q (P.B i).A (P.B i).φ).hom := by
  have := smallRes_isIso_period c (P.B i).A (P.presentation c i)
  apply (cancel_mono (smallRes b (P.B i).A (P.presentation c i))).mp
  refine Eq.trans ?_ (labelledPeriodIso_restrict c (P.B i).q (P.B i).A (P.B i).φ).symm
  have hev := canonicalPeriodSiteIso_eval_restrict c P i
  have h1 :
      ((labelledComparison c (P.B i).q (P.B i).A (P.B i).φ).hom ≫
          (qLiftChainsIso W).inv.app ((P.normalized c).obj i) ≫
          (collectQEval (P.normalized c ⋙ qLiftChains W) i).inv ≫
          ((evaluation I Mw).obj i).mapDerivedCategory.map (P.canonicalPeriodSiteIso c).hom ≫
          (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
          (qLowerComplexIso b).hom.app (P.rings.obj i)) ≫
        smallRes b (P.B i).A (P.presentation c i) =
      (labelledComparison c (P.B i).q (P.B i).A (P.B i).φ).hom ≫
        (qLiftChainsIso W).inv.app ((P.normalized c).obj i) ≫
        (collectQEval (P.normalized c ⋙ qLiftChains W) i).inv ≫
        (((evaluation I Mw).obj i).mapDerivedCategory.map (P.canonicalPeriodSiteIso c).hom ≫
          (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
          (qLowerComplexIso b).hom.app (P.rings.obj i) ≫
          smallRes b (P.B i).A (P.presentation c i)) :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (assoc_left4 _ _ _ _))))))
  have h2 :
      (labelledComparison c (P.B i).q (P.B i).A (P.B i).φ).hom ≫
        (qLiftChainsIso W).inv.app ((P.normalized c).obj i) ≫
        (collectQEval (P.normalized c ⋙ qLiftChains W) i).inv ≫
        (((evaluation I Mw).obj i).mapDerivedCategory.map (P.canonicalPeriodSiteIso c).hom ≫
          (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
          (qLowerComplexIso b).hom.app (P.rings.obj i) ≫
          smallRes b (P.B i).A (P.presentation c i)) =
      (labelledComparison c (P.B i).q (P.B i).A (P.B i).φ).hom ≫
        (qLiftChainsIso W).inv.app ((P.normalized c).obj i) ≫
        ((collectQEval (P.normalized c ⋙ qLiftChains W) i).inv ≫
          (collectQEval (P.normalized c ⋙ qLiftChains W) i).hom) ≫
        (qLiftChainsIso W).hom.app ((P.normalized c).obj i) ≫
        (labelledN c (P.B i).q (P.B i).A (P.B i).φ).hom :=
    congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      ((congrArg (_ ≫ ·) hev).trans (Category.assoc _ _ _).symm))
  have h3 :
      (labelledComparison c (P.B i).q (P.B i).A (P.B i).φ).hom ≫
        (qLiftChainsIso W).inv.app ((P.normalized c).obj i) ≫
        ((collectQEval (P.normalized c ⋙ qLiftChains W) i).inv ≫
          (collectQEval (P.normalized c ⋙ qLiftChains W) i).hom) ≫
        (qLiftChainsIso W).hom.app ((P.normalized c).obj i) ≫
        (labelledN c (P.B i).q (P.B i).A (P.B i).φ).hom =
      (labelledComparison c (P.B i).q (P.B i).A (P.B i).φ).hom ≫
        (labelledN c (P.B i).q (P.B i).A (P.B i).φ).hom := by
    have ha : (collectQEval (P.normalized c ⋙ qLiftChains W) i).inv ≫
        (collectQEval (P.normalized c ⋙ qLiftChains W) i).hom = 𝟙 _ := Iso.inv_hom_id _
    have hb : (qLiftChainsIso W).inv.app ((P.normalized c).obj i) ≫
        (qLiftChainsIso W).hom.app ((P.normalized c).obj i) = 𝟙 _ := Iso.inv_hom_id_app _ _
    refine congrArg (_ ≫ ·) ?_
    refine (congrArg (_ ≫ ·) ((congrArg (· ≫ _) ha).trans (Category.id_comp _))).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hb).trans (Category.id_comp _))
  exact h1.trans (h2.trans h3)

end PeriodSiteEval

section PeriodSiteEvalUnconditional

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
  {I : Type} [PartialOrder I] (P : System I)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local instance evalUncondNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance evalUncondComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "b" => QBase.period c
local notation "W" => QBase.ring (QBase.period c)
local notation "Mw" => (ModuleCat W : Type 2)

private theorem eval_algebra_ext {K : Type} [CommRing K] {X Y : CommAlgCat.{0} K}
    {f g : X ⟶ Y} (he : f.hom.toRingHom = g.hom.toRingHom) : f = g :=
  CommAlgCat.hom_ext (AlgHom.toRingHom_injective he)

private theorem eval_periodNerveIso_eq_block {R : Type} [CommRing R] [Algebra (Polynomial ℤ) R]
    {l : ℕ} {V : ToricPresentation l R} (q : Equations V) (A : smoothZ.FullSubcategory)
    (φ : (R ⧸ Ideal.span {algebraMap (Polynomial ℤ) R h}) ≃+* A.obj) :
    (letI := periodEnvelopes c q A φ; periodNerveIso c q A φ) = periodBlockNerveIso c q A φ := by
  letI := periodEnvelopes c q A φ
  apply Iso.ext
  apply NatTrans.ext
  funext m
  have h : (periodEnvelopeIso c q A φ ((periodEnvelopes c q A φ).env m)).hom.hom =
      𝟙 (periodChartTest c ((cech q).obj m) A φ) := by
    apply periodChartTest_hom_ext c ((cech q).obj m) A φ
    intro z
    obtain ⟨⟨i,j⟩, rfl⟩ := (finProdFinEquiv (m := m.len + 1) (n := l)).surjective z
    exact (periodEnvelopeIso_hom_apply c q A φ ((periodEnvelopes c q A φ).env m) i j).trans
      (TauCeti.Prism.Hom.id_apply
        (periodChartTest c ((cech q).obj m) A φ).U.right.obj.prism _).symm
  rw [periodNerveIso_hom_app, periodBlockNerveIso_hom_app]
  apply eval_algebra_ext
  refine RingHom.ext fun x => ?_
  have h1 := RingHom.congr_fun (periodNerveIsoAt_hom c q A φ m) x
  have h2 := RingHom.congr_fun (congrArg (fun u => u.map.right.hom.toRingHom) h) x
  exact h1.trans (h2.trans
    ((TauCeti.Prism.Hom.id_apply (periodChartTest c ((cech q).obj m) A φ).U.right.obj.prism x).trans
      (periodBlockAlgebraIso_hom_apply c q A φ m x).symm))

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104; BS Remark 16.16, p. 113.
Precomposing evaluated `P.canonicalPeriodSiteIso c` with `labelledComparison` recovers the
functorial affine comparison `(taylorQ c).hom.app (P.rings.obj i)` on the nose at every index `i`. -/
theorem canonicalPeriodSiteIso_eval_taylorQ (i : I) :
    (labelledComparison c (P.B i).q (P.B i).A (P.B i).φ).hom ≫
        (qLiftChainsIso W).inv.app ((P.normalized c).obj i) ≫
        (collectQEval (P.normalized c ⋙ qLiftChains W) i).inv ≫
        ((evaluation I Mw).obj i).mapDerivedCategory.map (P.canonicalPeriodSiteIso c).hom ≫
        (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
        (qLowerComplexIso b).hom.app (P.rings.obj i) =
      (taylorQ c).hom.app (P.rings.obj i) := by
  letI := periodEnvelopes c (P.B i).q (P.B i).A (P.B i).φ
  have : IsIso (smallRes b (P.B i).A (present c (P.B i).q (P.B i).A (P.B i).φ)) :=
    smallRes_isIso b (P.B i).A (present c (P.B i).q (P.B i).A (P.B i).φ)
  have htq : (taylorQ c).hom.app (P.rings.obj i) =
      (periodLabelledIso c (P.B i).q (P.B i).A (P.B i).φ).hom :=
    congrArg Iso.hom ((taylorQ_app c (P.B i)).trans (localPeriod_app_period c (P.B i)))
  rw [htq, P.canonicalPeriodSiteIso_eq_unconditional c]
  apply (cancel_mono (smallRes b (P.B i).A (present c (P.B i).q (P.B i).A (P.B i).φ))).mp
  refine Eq.trans ?_ (periodLabelledIso_restrict c (P.B i).q (P.B i).A (P.B i).φ).symm
  have hbn : liftNormalizedMap (periodNerveIso c (P.B i).q (P.B i).A (P.B i).φ).hom ≫
      (normalizationLimit (smallNerve b (P.B i).A
        (present c (P.B i).q (P.B i).A (P.B i).φ))).hom =
      (periodLabelledN c (P.B i).q (P.B i).A (P.B i).φ).hom := by
    rw [eval_periodNerveIso_eq_block c (P.B i).q (P.B i).A (P.B i).φ, periodLabelledN_hom]
  have hev := (P.canonicalPeriodSiteIso_unconditional_eval_restrict c i).trans
    (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hbn))
  have h1 :
      ((labelledComparison c (P.B i).q (P.B i).A (P.B i).φ).hom ≫
          (qLiftChainsIso W).inv.app ((P.normalized c).obj i) ≫
          (collectQEval (P.normalized c ⋙ qLiftChains W) i).inv ≫
          ((evaluation I Mw).obj i).mapDerivedCategory.map
            (P.canonicalPeriodSiteIso_unconditional c).hom ≫
          (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
          (qLowerComplexIso b).hom.app (P.rings.obj i)) ≫
        smallRes b (P.B i).A (present c (P.B i).q (P.B i).A (P.B i).φ) =
      (labelledComparison c (P.B i).q (P.B i).A (P.B i).φ).hom ≫
        (qLiftChainsIso W).inv.app ((P.normalized c).obj i) ≫
        (collectQEval (P.normalized c ⋙ qLiftChains W) i).inv ≫
        (((evaluation I Mw).obj i).mapDerivedCategory.map
            (P.canonicalPeriodSiteIso_unconditional c).hom ≫
          (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
          (qLowerComplexIso b).hom.app (P.rings.obj i) ≫
          smallRes b (P.B i).A (present c (P.B i).q (P.B i).A (P.B i).φ)) :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (assoc_left4 _ _ _ _))))))
  have h2 :
      (labelledComparison c (P.B i).q (P.B i).A (P.B i).φ).hom ≫
        (qLiftChainsIso W).inv.app ((P.normalized c).obj i) ≫
        (collectQEval (P.normalized c ⋙ qLiftChains W) i).inv ≫
        (((evaluation I Mw).obj i).mapDerivedCategory.map
            (P.canonicalPeriodSiteIso_unconditional c).hom ≫
          (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
          (qLowerComplexIso b).hom.app (P.rings.obj i) ≫
          smallRes b (P.B i).A (present c (P.B i).q (P.B i).A (P.B i).φ)) =
      (labelledComparison c (P.B i).q (P.B i).A (P.B i).φ).hom ≫
        (qLiftChainsIso W).inv.app ((P.normalized c).obj i) ≫
        ((collectQEval (P.normalized c ⋙ qLiftChains W) i).inv ≫
          (collectQEval (P.normalized c ⋙ qLiftChains W) i).hom) ≫
        (qLiftChainsIso W).hom.app ((P.normalized c).obj i) ≫
        (periodLabelledN c (P.B i).q (P.B i).A (P.B i).φ).hom :=
    congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      ((congrArg (_ ≫ ·) hev).trans (Category.assoc _ _ _).symm))
  have h3 :
      (labelledComparison c (P.B i).q (P.B i).A (P.B i).φ).hom ≫
        (qLiftChainsIso W).inv.app ((P.normalized c).obj i) ≫
        ((collectQEval (P.normalized c ⋙ qLiftChains W) i).inv ≫
          (collectQEval (P.normalized c ⋙ qLiftChains W) i).hom) ≫
        (qLiftChainsIso W).hom.app ((P.normalized c).obj i) ≫
        (periodLabelledN c (P.B i).q (P.B i).A (P.B i).φ).hom =
      (labelledComparison c (P.B i).q (P.B i).A (P.B i).φ).hom ≫
        (periodLabelledN c (P.B i).q (P.B i).A (P.B i).φ).hom := by
    have ha : (collectQEval (P.normalized c ⋙ qLiftChains W) i).inv ≫
        (collectQEval (P.normalized c ⋙ qLiftChains W) i).hom = 𝟙 _ := Iso.inv_hom_id _
    have hb : (qLiftChainsIso W).inv.app ((P.normalized c).obj i) ≫
        (qLiftChainsIso W).hom.app ((P.normalized c).obj i) = 𝟙 _ := Iso.inv_hom_id_app _ _
    refine congrArg (_ ≫ ·) ?_
    refine (congrArg (_ ≫ ·) ((congrArg (· ≫ _) ha).trans (Category.id_comp _))).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hb).trans (Category.id_comp _))
  exact h1.trans (h2.trans h3)

end PeriodSiteEvalUnconditional

end System

/-! ### Section 2: Affine singleton and `spectrumCover` specialization (including `Gaussian.algebra`) -/

section SingletonAndSpectrum

local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "Sp(" R ")" => smoothSpec.obj (op R)

/-- Constant simultaneous labelled system on a poset `I` built from a single `PeriodBasis`. -/
@[expose] def singletonSystem (I : Type) [PartialOrder I] (B : PeriodBasis) : System I where
  B _ := B
  map _ := 𝟙 B.A
  map_id _ := rfl
  map_comp _ _ := (Category.id_comp _).symm
  label _ := id
  label_id _ := rfl
  label_comp _ _ := rfl
  value _ _ := rfl

/-- Ring isomorphism underlying an isomorphism in `SmoothZ`. -/
@[expose] def smoothZIsoToRingEquiv {A A' : SmoothZ} (e : A ≅ A') : A.obj ≃+* A'.obj where
  toFun := e.hom.hom.hom
  invFun := e.inv.hom.hom
  left_inv x := congrArg (fun f : A ⟶ A => f.hom.hom x) e.hom_inv_id
  right_inv x := congrArg (fun f : A' ⟶ A' => f.hom.hom x) e.inv_hom_id
  map_mul' := e.hom.hom.hom.map_mul
  map_add' := e.hom.hom.hom.map_add

/-- Transport a `PeriodBasis` along an isomorphism of smooth `ℤ`-algebras. -/
@[expose] def transportBasis (B : PeriodBasis) {A' : SmoothZ} (e : B.A ≅ A') : PeriodBasis where
  A := A'
  R := B.R
  l := B.l
  V := B.V
  q := B.q
  φ := B.φ.trans (smoothZIsoToRingEquiv e)

/-- Every intersection of the one-chart cover `spectrumCover E` equals `AOmega.spectrumTop E`. -/
theorem spectrumCover_eq_top (E : SmoothZ) (i : (spectrumCover E).intersections) :
    i = AOmega.spectrumTop E := by
  apply Subtype.ext
  ext x
  constructor
  · intro _
    trivial
  · intro _
    obtain ⟨y, hy⟩ := i.property
    have : x = y := Subsingleton.elim (α := Unit) x y
    exact this ▸ hy

/-- The constant labelled system on `(spectrumCover B.A).intersections` whose ring at
`spectrumTop B.A` is `(rings Sp(B.A) (spectrumCover B.A)).obj (spectrumTop B.A)`. -/
@[expose] def spectrumSystemOfBasis (B : PeriodBasis) :
    System (spectrumCover B.A).intersections :=
  have := AOmega.spectrumTop_restriction_iso B.A
  singletonSystem (spectrumCover B.A).intersections
    (transportBasis B (asIso (periodRestriction B.A (spectrumCover B.A) (AOmega.spectrumTop B.A))))

/-- Canonical isomorphism between `(spectrumSystemOfBasis B).rings` and
`rings Sp(B.A) (spectrumCover B.A)`, whose component at `spectrumTop B.A` is the identity. -/
@[expose] def spectrumSystemOfBasis_ringsIso (B : PeriodBasis) :
    (spectrumSystemOfBasis B).rings ≅ rings Sp(B.A) (spectrumCover B.A) :=
  NatIso.ofComponents
    (fun i => eqToIso (congrArg (rings Sp(B.A) (spectrumCover B.A)).obj
      (spectrumCover_eq_top B.A i).symm))
    (fun {i j} f => by
      have hi := spectrumCover_eq_top B.A i
      have hj := spectrumCover_eq_top B.A j
      subst hi hj
      have hf : f = 𝟙 (AOmega.spectrumTop B.A) := Subsingleton.elim _ _
      subst hf
      exact (Category.id_comp _).trans
        ((Category.id_comp _).trans
          ((rings Sp(B.A) (spectrumCover B.A)).map_id (AOmega.spectrumTop B.A))).symm)

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic chosenSmallEnvelopes

local notation "b" => QBase.period c
local notation "W" => QBase.ring (QBase.period c)
local notation "Mw" => (ModuleCat W : Type 2)

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104; BS Remark 16.16, p. 113.
Evaluating `canonicalPeriodSiteIso` on the constant system `singletonSystem I B` at any `i : I`
recovers the affine `labelledPeriodIso` comparison on the nose. -/
theorem canonicalPeriodSiteIso_singleton (I : Type) [PartialOrder I] (B : PeriodBasis) (i : I) :
    (labelledComparison c B.q B.A B.φ).hom ≫
        (qLiftChainsIso W).inv.app (((singletonSystem I B).normalized c).obj i) ≫
        (collectQEval ((singletonSystem I B).normalized c ⋙ qLiftChains W) i).inv ≫
        ((evaluation I Mw).obj i).mapDerivedCategory.map
          ((singletonSystem I B).canonicalPeriodSiteIso c).hom ≫
        (collectQEval ((singletonSystem I B).rings ⋙ qLowerComplex b) i).hom ≫
        (qLowerComplexIso b).hom.app B.A =
      (labelledPeriodIso c B.q B.A B.φ).hom :=
  System.canonicalPeriodSiteIso_eval_labelledPeriod c (singletonSystem I B) i

/-- Evaluating `canonicalPeriodSiteIso` on `singletonSystem I B` at any `i : I` recovers
`(taylorQ c).hom.app B.A` on the nose. -/
theorem canonicalPeriodSiteIso_singleton_taylorQ (I : Type) [PartialOrder I]
    (B : PeriodBasis) (i : I) :
    (labelledComparison c B.q B.A B.φ).hom ≫
        (qLiftChainsIso W).inv.app (((singletonSystem I B).normalized c).obj i) ≫
        (collectQEval ((singletonSystem I B).normalized c ⋙ qLiftChains W) i).inv ≫
        ((evaluation I Mw).obj i).mapDerivedCategory.map
          ((singletonSystem I B).canonicalPeriodSiteIso c).hom ≫
        (collectQEval ((singletonSystem I B).rings ⋙ qLowerComplex b) i).hom ≫
        (qLowerComplexIso b).hom.app B.A =
      (taylorQ c).hom.app B.A :=
  System.canonicalPeriodSiteIso_eval_taylorQ c (singletonSystem I B) i

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104; BS Remark 16.16, p. 113.
On the one-chart cover `spectrumCover B.A` of a smooth algebra carrying a `PeriodBasis`,
evaluating `(spectrumSystemOfBasis B).canonicalPeriodSiteIso c` at `spectrumTop B.A` (and
equivalently via `coverDerivedLimitUniqueIso c B.A`, matching `affineIsoOfCoherent`) recovers
`labelledPeriodIso c B.q B.A B.φ` and `(taylorQ c).app B.A` after transporting along
`periodRestriction`. -/
theorem canonicalPeriodSiteIso_spectrumCover_ofBasis (B : PeriodBasis) :
    let t := AOmega.spectrumTop B.A
    let P := spectrumSystemOfBasis B
    have := AOmega.spectrumTop_restriction_iso B.A
    let ρ := asIso (periodRestriction B.A (spectrumCover B.A) t)
    let Btop := transportBasis B ρ
    (taylorOverPeriod c).map ρ.hom ≫
        (labelledComparison c Btop.q Btop.A Btop.φ).hom ≫
        (qLiftChainsIso W).inv.app ((P.normalized c).obj t) ≫
        (collectQEval (P.normalized c ⋙ qLiftChains W) t).inv ≫
        (AOmega.coverDerivedLimitUniqueIso c B.A).inv.app (P.periodRealization c) ≫
        (coverDerivedLimit (spectrumCover B.A).intersections (Ainf c)).map
          (P.canonicalPeriodSiteIso c).hom ≫
        (AOmega.coverDerivedLimitUniqueIso c B.A).hom.app
          (Q.obj (collectQ.obj (P.rings ⋙ qLowerComplex b))) ≫
        (collectQEval (P.rings ⋙ qLowerComplex b) t).hom ≫
        (qLowerComplexIso b).hom.app (P.rings.obj t) ≫
        (qSections b).map ρ.inv =
      (labelledPeriodIso c B.q B.A B.φ).hom := by
  intro t P _ ρ Btop
  have hlim : (AOmega.coverDerivedLimitUniqueIso c B.A).inv.app (P.periodRealization c) ≫
      (coverDerivedLimit (spectrumCover B.A).intersections (Ainf c)).map
        (P.canonicalPeriodSiteIso c).hom ≫
      (AOmega.coverDerivedLimitUniqueIso c B.A).hom.app
        (Q.obj (collectQ.obj (P.rings ⋙ qLowerComplex b))) =
      ((evaluation (spectrumCover B.A).intersections Mw).obj t).mapDerivedCategory.map
        (P.canonicalPeriodSiteIso c).hom := by
    have hnat := (AOmega.coverDerivedLimitUniqueIso c B.A).hom.naturality
      (P.canonicalPeriodSiteIso c).hom
    exact (congrArg (_ ≫ ·) hnat).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Iso.inv_hom_id_app _ _)).trans
        (Category.id_comp _)))
  have hev := System.canonicalPeriodSiteIso_eval_labelledPeriod c P t
  have hnat_lp := labelledPeriodIso_natural c B.q B.A B.φ Btop.q Btop.φ ρ.hom
  have hconj : (taylorOverPeriod c).map ρ.hom ≫
      (labelledPeriodIso c Btop.q Btop.A Btop.φ).hom ≫ (qSections b).map ρ.inv =
    (labelledPeriodIso c B.q B.A B.φ).hom :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hnat_lp).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·)
            (((qSections b).map_comp ρ.hom ρ.inv).symm.trans
              ((congrArg (qSections b).map ρ.hom_inv_id).trans ((qSections b).map_id _)))).trans
            (Category.comp_id _))))
  have hmid :
      (AOmega.coverDerivedLimitUniqueIso c B.A).inv.app (P.periodRealization c) ≫
        (coverDerivedLimit (spectrumCover B.A).intersections (Ainf c)).map
          (P.canonicalPeriodSiteIso c).hom ≫
        (AOmega.coverDerivedLimitUniqueIso c B.A).hom.app
          (Q.obj (collectQ.obj (P.rings ⋙ qLowerComplex b))) ≫
        (collectQEval (P.rings ⋙ qLowerComplex b) t).hom ≫
        (qLowerComplexIso b).hom.app (P.rings.obj t) ≫
        (qSections b).map ρ.inv =
      ((evaluation (spectrumCover B.A).intersections Mw).obj t).mapDerivedCategory.map
          (P.canonicalPeriodSiteIso c).hom ≫
        (collectQEval (P.rings ⋙ qLowerComplex b) t).hom ≫
        (qLowerComplexIso b).hom.app (P.rings.obj t) ≫
        (qSections b).map ρ.inv :=
    (assoc_left4 _ _ _ _).symm.trans (congrArg (· ≫ _) hlim)
  have hstep1 :
      (taylorOverPeriod c).map ρ.hom ≫
          (labelledComparison c Btop.q Btop.A Btop.φ).hom ≫
          (qLiftChainsIso W).inv.app ((P.normalized c).obj t) ≫
          (collectQEval (P.normalized c ⋙ qLiftChains W) t).inv ≫
          (AOmega.coverDerivedLimitUniqueIso c B.A).inv.app (P.periodRealization c) ≫
          (coverDerivedLimit (spectrumCover B.A).intersections (Ainf c)).map
            (P.canonicalPeriodSiteIso c).hom ≫
          (AOmega.coverDerivedLimitUniqueIso c B.A).hom.app
            (Q.obj (collectQ.obj (P.rings ⋙ qLowerComplex b))) ≫
          (collectQEval (P.rings ⋙ qLowerComplex b) t).hom ≫
          (qLowerComplexIso b).hom.app (P.rings.obj t) ≫
          (qSections b).map ρ.inv =
        (taylorOverPeriod c).map ρ.hom ≫
          ((labelledComparison c Btop.q Btop.A Btop.φ).hom ≫
            (qLiftChainsIso W).inv.app ((P.normalized c).obj t) ≫
            (collectQEval (P.normalized c ⋙ qLiftChains W) t).inv ≫
            ((evaluation (spectrumCover B.A).intersections Mw).obj t).mapDerivedCategory.map
              (P.canonicalPeriodSiteIso c).hom ≫
            (collectQEval (P.rings ⋙ qLowerComplex b) t).hom ≫
            (qLowerComplexIso b).hom.app (P.rings.obj t)) ≫
          (qSections b).map ρ.inv := by
    refine congrArg (_ ≫ ·) ?_
    refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hmid))).trans ?_
    exact (assoc_left7 _ _ _ _ _ _ _).symm
  exact hstep1.trans ((congrArg (_ ≫ ·) (congrArg (· ≫ _) hev)).trans hconj)

/-- For any smooth `ℤ`-algebra `E`, any labelled system `P` on `spectrumCover E`, and any retract
`r : Retract (rings Sp(E) (spectrumCover E)) P.rings`, evaluating the transported retract
projection `(SystemHom.retract_periodRealization c r).r` at `spectrumTop E` recovers
`P.realizationAt c (spectrumTop E)` followed by `(qSections b).map (r.r.app (spectrumTop E))`. -/
theorem canonicalPeriodSiteIso_spectrumCover_retract_realization (E : SmoothZ)
    (P : System (spectrumCover E).intersections)
    (r : Retract (rings Sp(E) (spectrumCover E)) P.rings) :
    let t := AOmega.spectrumTop E
    let rP := SystemHom.retract_periodRealization c r
    ((evaluation (spectrumCover E).intersections Mw).obj t).mapDerivedCategory.map rP.r ≫
        (collectQEval (rings Sp(E) (spectrumCover E) ⋙ qLowerComplex b) t).hom ≫
        (qLowerComplexIso b).hom.app ((rings Sp(E) (spectrumCover E)).obj t) =
      (P.realizationAt c t).hom ≫ (qSections b).map (r.r.app t) := by
  intro t rP
  let E_Mw := (evaluation (spectrumCover E).intersections Mw).obj t
  let rQ := r.map ((Functor.whiskeringRight (spectrumCover E).intersections SmoothZ _).obj
    (qLowerComplex b) ⋙ collectQ ⋙ Q)
  have h1 : E_Mw.mapDerivedCategory.map rQ.r ≫
      (collectQEval (rings Sp(E) (spectrumCover E) ⋙ qLowerComplex b) t).hom =
    (collectQEval (P.rings ⋙ qLowerComplex b) t).hom ≫
      Q.map ((qLowerComplex b).map (r.r.app t)) :=
    E_Mw.mapDerivedCategoryFactors_hom_naturality
      (collectQ.map (Functor.whiskerRight r.r (qLowerComplex b)))
  have h2 : Q.map ((qLowerComplex b).map (r.r.app t)) ≫
      (qLowerComplexIso b).hom.app ((rings Sp(E) (spectrumCover E)).obj t) =
    (qLowerComplexIso b).hom.app (P.rings.obj t) ≫ (qSections b).map (r.r.app t) :=
    (qLowerComplexIso b).hom.naturality (r.r.app t)
  have hstep :
      E_Mw.mapDerivedCategory.map rQ.r ≫
          (collectQEval (rings Sp(E) (spectrumCover E) ⋙ qLowerComplex b) t).hom ≫
          (qLowerComplexIso b).hom.app ((rings Sp(E) (spectrumCover E)).obj t) =
        (collectQEval (P.rings ⋙ qLowerComplex b) t).hom ≫
          (qLowerComplexIso b).hom.app (P.rings.obj t) ≫ (qSections b).map (r.r.app t) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h1).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h2)))
  exact (congrArg (· ≫ _) (E_Mw.mapDerivedCategory.map_comp (P.canonicalPeriodSiteIso c).hom rQ.r)).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hstep).trans
        ((assoc_left4 _ _ _ _).symm.trans
          (congrArg (· ≫ _) (System.canonicalPeriodSiteIso_eval c P t)))))

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104; BS Remark 16.16, p. 113.
For any smooth `ℤ`-algebra `E` (without requiring a global `PeriodBasis` on `E`), any labelled
system `P` on `spectrumCover E` with a retract `r : Retract (rings Sp(E) (spectrumCover E)) P.rings`,
evaluating `(SystemHom.retract_periodRealization c r).r` via `coverDerivedLimitUniqueIso c E`
(matching `affineIsoOfCoherent`) recovers `(taylorQ c).hom.app E` on the nose. -/
theorem canonicalPeriodSiteIso_spectrumCover_retract (E : SmoothZ)
    (P : System (spectrumCover E).intersections)
    (r : Retract (rings Sp(E) (spectrumCover E)) P.rings) :
    let t := AOmega.spectrumTop E
    have := AOmega.spectrumTop_restriction_iso E
    let ρ := asIso (periodRestriction E (spectrumCover E) t)
    let rP := SystemHom.retract_periodRealization c r
    (taylorOverPeriod c).map (ρ.hom ≫ r.i.app t) ≫
        (labelledComparison c (P.B t).q (P.B t).A (P.B t).φ).hom ≫
        (qLiftChainsIso W).inv.app ((P.normalized c).obj t) ≫
        (collectQEval (P.normalized c ⋙ qLiftChains W) t).inv ≫
        (AOmega.coverDerivedLimitUniqueIso c E).inv.app (P.periodRealization c) ≫
        (coverDerivedLimit (spectrumCover E).intersections (Ainf c)).map rP.r ≫
        (AOmega.coverDerivedLimitUniqueIso c E).hom.app (qDiagram b Sp(E) (spectrumCover E)) ≫
        (collectQEval (rings Sp(E) (spectrumCover E) ⋙ qLowerComplex b) t).hom ≫
        (qLowerComplexIso b).hom.app ((rings Sp(E) (spectrumCover E)).obj t) ≫
        (qSections b).map ρ.inv =
      (taylorQ c).hom.app E := by
  intro t _ ρ rP
  let E_Mw := (evaluation (spectrumCover E).intersections Mw).obj t
  have hlim : (AOmega.coverDerivedLimitUniqueIso c E).inv.app (P.periodRealization c) ≫
      (coverDerivedLimit (spectrumCover E).intersections (Ainf c)).map rP.r ≫
      (AOmega.coverDerivedLimitUniqueIso c E).hom.app (qDiagram b Sp(E) (spectrumCover E)) =
    E_Mw.mapDerivedCategory.map rP.r := by
    have hnat := (AOmega.coverDerivedLimitUniqueIso c E).hom.naturality rP.r
    exact (congrArg (_ ≫ ·) hnat).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Iso.inv_hom_id_app _ _)).trans
        (Category.id_comp _)))
  have hret := canonicalPeriodSiteIso_spectrumCover_retract_realization c E P r
  have hev := System.canonicalPeriodSiteIso_eval_taylorQ c P t
  have hev_real :
      (labelledComparison c (P.B t).q (P.B t).A (P.B t).φ).hom ≫
          (qLiftChainsIso W).inv.app ((P.normalized c).obj t) ≫
          (collectQEval (P.normalized c ⋙ qLiftChains W) t).inv ≫
          (P.realizationAt c t).hom =
        (taylorQ c).hom.app (P.rings.obj t) := by
    have hs := congrArg (fun f =>
      (labelledComparison c (P.B t).q (P.B t).A (P.B t).φ).hom ≫
        (qLiftChainsIso W).inv.app ((P.normalized c).obj t) ≫
        (collectQEval (P.normalized c ⋙ qLiftChains W) t).inv ≫ f)
      (System.canonicalPeriodSiteIso_eval c P t).symm
    exact hs.trans hev
  have hrE : (ρ.hom ≫ r.i.app t) ≫ (r.r.app t ≫ ρ.inv) = 𝟙 E :=
    (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (congrArg (fun τ => τ.app t) r.retract)).trans (Category.id_comp _)))).trans
        ρ.hom_inv_id)
  have htq_nat : (taylorOverPeriod c).map (ρ.hom ≫ r.i.app t) ≫
      (taylorQ c).hom.app (P.rings.obj t) ≫ (qSections b).map (r.r.app t ≫ ρ.inv) =
    (taylorQ c).hom.app E :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) ((taylorQ c).hom.naturality (ρ.hom ≫ r.i.app t))).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·)
            (((qSections b).map_comp _ _).symm.trans
              ((congrArg (qSections b).map hrE).trans ((qSections b).map_id _)))).trans
            (Category.comp_id _))))
  have hstep1 :
      (AOmega.coverDerivedLimitUniqueIso c E).inv.app (P.periodRealization c) ≫
          (coverDerivedLimit (spectrumCover E).intersections (Ainf c)).map rP.r ≫
          (AOmega.coverDerivedLimitUniqueIso c E).hom.app (qDiagram b Sp(E) (spectrumCover E)) ≫
          (collectQEval (rings Sp(E) (spectrumCover E) ⋙ qLowerComplex b) t).hom ≫
          (qLowerComplexIso b).hom.app ((rings Sp(E) (spectrumCover E)).obj t) ≫
          (qSections b).map ρ.inv =
        (P.realizationAt c t).hom ≫ (qSections b).map (r.r.app t ≫ ρ.inv) := by
    have ha :
        (AOmega.coverDerivedLimitUniqueIso c E).inv.app (P.periodRealization c) ≫
            (coverDerivedLimit (spectrumCover E).intersections (Ainf c)).map rP.r ≫
            (AOmega.coverDerivedLimitUniqueIso c E).hom.app (qDiagram b Sp(E) (spectrumCover E)) ≫
            (collectQEval (rings Sp(E) (spectrumCover E) ⋙ qLowerComplex b) t).hom ≫
            (qLowerComplexIso b).hom.app ((rings Sp(E) (spectrumCover E)).obj t) ≫
            (qSections b).map ρ.inv =
          E_Mw.mapDerivedCategory.map rP.r ≫
            (collectQEval (rings Sp(E) (spectrumCover E) ⋙ qLowerComplex b) t).hom ≫
            (qLowerComplexIso b).hom.app ((rings Sp(E) (spectrumCover E)).obj t) ≫
            (qSections b).map ρ.inv :=
      (assoc_left4 _ _ _ _).symm.trans (congrArg (· ≫ _) hlim)
    have hb :
        E_Mw.mapDerivedCategory.map rP.r ≫
            (collectQEval (rings Sp(E) (spectrumCover E) ⋙ qLowerComplex b) t).hom ≫
            (qLowerComplexIso b).hom.app ((rings Sp(E) (spectrumCover E)).obj t) ≫
            (qSections b).map ρ.inv =
          (P.realizationAt c t).hom ≫ (qSections b).map (r.r.app t) ≫ (qSections b).map ρ.inv :=
      (assoc_left4 _ _ _ _).symm.trans
        ((congrArg (· ≫ _) hret).trans (Category.assoc _ _ _))
    exact ha.trans (hb.trans (congrArg (_ ≫ ·) ((qSections b).map_comp (r.r.app t) ρ.inv).symm))
  have hstep2 :
      (labelledComparison c (P.B t).q (P.B t).A (P.B t).φ).hom ≫
          (qLiftChainsIso W).inv.app ((P.normalized c).obj t) ≫
          (collectQEval (P.normalized c ⋙ qLiftChains W) t).inv ≫
          (P.realizationAt c t).hom ≫ (qSections b).map (r.r.app t ≫ ρ.inv) =
        (taylorQ c).hom.app (P.rings.obj t) ≫ (qSections b).map (r.r.app t ≫ ρ.inv) :=
    (assoc_left5 _ _ _ _ _).symm.trans (congrArg (· ≫ _) hev_real)
  exact (congrArg (_ ≫ ·)
    ((congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hstep1))).trans hstep2)).trans htq_nat

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104; BS Remark 16.16, p. 113.
Every smooth `ℤ`-algebra `E` admits a simultaneous labelled presentation `P` on `spectrumCover E`,
a retract `r`, a strict idempotent `e : SystemHom P P` intertwining `canonicalPeriodSiteIso`,
and a coherent retract `rP` of `qDiagram (.period c) Sp(E) (spectrumCover E)` onto
`P.periodRealization c` whose evaluation via `coverDerivedLimitUniqueIso c E` (matching
`affineIsoOfCoherent`) recovers `(taylorQ c).hom.app E` on the nose. -/
theorem canonicalPeriodSiteIso_spectrumCover (E : SmoothZ) :
    let t := AOmega.spectrumTop E
    have := AOmega.spectrumTop_restriction_iso E
    let ρ := asIso (periodRestriction E (spectrumCover E) t)
    ∃ P : System (spectrumCover E).intersections,
      ∃ r : Retract (rings Sp(E) (spectrumCover E)) P.rings,
      ∃ e : SystemHom P P,
      ∃ rP : Retract (qDiagram b Sp(E) (spectrumCover E)) (P.periodRealization c),
        e.rings = r.r ≫ r.i ∧
        e.comp e = e ∧
        rP.r ≫ rP.i = e.periodRealizationMap c ∧
        e.periodRealizationMap c ≫ (P.canonicalPeriodSiteIso c).hom =
          (P.canonicalPeriodSiteIso c).hom ≫ e.qDiagramMap c ∧
        (taylorOverPeriod c).map (ρ.hom ≫ r.i.app t) ≫
          (labelledComparison c (P.B t).q (P.B t).A (P.B t).φ).hom ≫
          (qLiftChainsIso W).inv.app ((P.normalized c).obj t) ≫
          (collectQEval (P.normalized c ⋙ qLiftChains W) t).inv ≫
          (AOmega.coverDerivedLimitUniqueIso c E).inv.app (P.periodRealization c) ≫
          (coverDerivedLimit (spectrumCover E).intersections (Ainf c)).map rP.r ≫
          (AOmega.coverDerivedLimitUniqueIso c E).hom.app (qDiagram b Sp(E) (spectrumCover E)) ≫
          (collectQEval (rings Sp(E) (spectrumCover E) ⋙ qLowerComplex b) t).hom ≫
          (qLowerComplexIso b).hom.app ((rings Sp(E) (spectrumCover E)).obj t) ≫
          (qSections b).map ρ.inv =
        (taylorQ c).hom.app E := by
  intro t _ ρ
  obtain ⟨P, r, e, he, hidem⟩ := cover_with_idempotent Sp(E) (spectrumCover E)
  exact ⟨P, r, e, SystemHom.retract_periodRealization c r, he, hidem,
    e.retract_periodRealization_idem c r he,
    e.canonicalPeriodSiteIso_natural c,
    canonicalPeriodSiteIso_spectrumCover_retract c E P r⟩

/-- Paper: Complete I.3.5.3.2, p. 104 (`Gaussian.algebra` specialization).
Specialization of `canonicalPeriodSiteIso_spectrumCover` to the Gaussian double cover
`AOmega.Gaussian.algebra` (which carries no global étale coordinates but admits the
idempotent-retract coherent comparison recovering `(taylorQ c).hom.app AOmega.Gaussian.algebra`
on `spectrumCover AOmega.Gaussian.algebra`). -/
theorem canonicalPeriodSiteIso_gaussian :
    let E := AOmega.Gaussian.algebra
    let t := AOmega.spectrumTop E
    have := AOmega.spectrumTop_restriction_iso E
    let ρ := asIso (periodRestriction E (spectrumCover E) t)
    ∃ P : System (spectrumCover E).intersections,
      ∃ r : Retract (rings Sp(E) (spectrumCover E)) P.rings,
      ∃ e : SystemHom P P,
      ∃ rP : Retract (qDiagram b Sp(E) (spectrumCover E)) (P.periodRealization c),
        e.rings = r.r ≫ r.i ∧
        e.comp e = e ∧
        rP.r ≫ rP.i = e.periodRealizationMap c ∧
        e.periodRealizationMap c ≫ (P.canonicalPeriodSiteIso c).hom =
          (P.canonicalPeriodSiteIso c).hom ≫ e.qDiagramMap c ∧
        (taylorOverPeriod c).map (ρ.hom ≫ r.i.app t) ≫
          (labelledComparison c (P.B t).q (P.B t).A (P.B t).φ).hom ≫
          (qLiftChainsIso W).inv.app ((P.normalized c).obj t) ≫
          (collectQEval (P.normalized c ⋙ qLiftChains W) t).inv ≫
          (AOmega.coverDerivedLimitUniqueIso c E).inv.app (P.periodRealization c) ≫
          (coverDerivedLimit (spectrumCover E).intersections (Ainf c)).map rP.r ≫
          (AOmega.coverDerivedLimitUniqueIso c E).hom.app (qDiagram b Sp(E) (spectrumCover E)) ≫
          (collectQEval (rings Sp(E) (spectrumCover E) ⋙ qLowerComplex b) t).hom ≫
          (qLowerComplexIso b).hom.app ((rings Sp(E) (spectrumCover E)).obj t) ≫
          (qSections b).map ρ.inv =
        (taylorQ c).hom.app E :=
  canonicalPeriodSiteIso_spectrumCover c AOmega.Gaussian.algebra

end SingletonAndSpectrum

end Masullo.Foundations.PrismaticSite.PeriodLabels

/-! ### Section 3: Evaluation of the unconditional coherent Taylor–q-site comparisons

We evaluate the comparisons of `CoherentTaylorIdempotentDescent` (`canonicalTaylorSiteIso`,
`coherentTaylorToQSiteIsoOfRetract`, `taylorToQDiagramIso`, `taylorToQDiagramIsoAt`) and tie the
one-chart value on `spectrumCover E` to the affine extraction `affineIsoOfCoherent` of BS Theorem
17.2 (and hence to `CombinedPrismaticAOmegaComparisonData.agree`). -/

namespace Masullo.Foundations.PrismaticSite

section TaylorSiteHelpers

private theorem cancel_chain {C : Type*} [Category* C] {X₀ X₁ X₂ X₃ X₄ X₅ : C}
    (t : X₀ ⟶ X₁) (m : X₁ ⟶ X₂) (qh : X₂ ⟶ X₃) (si : X₃ ⟶ X₄) (s : X₄ ⟶ X₃)
    (qi : X₃ ⟶ X₂) (g : X₂ ⟶ X₅) (hq : qh ≫ si ≫ s ≫ qi = 𝟙 X₂) :
    (t ≫ m ≫ qh) ≫ si ≫ s ≫ qi ≫ g = t ≫ m ≫ g := by
  simp only [Category.assoc]
  rw [reassoc_of% hq]

private theorem paste_natural {C : Type*} [Category* C] {X₀ X₁ X₂ X₃ Y₁ Y₂ Y₃ : C}
    (t : X₀ ⟶ X₁) (m : X₁ ⟶ X₂) (v : X₂ ⟶ Y₂) (w : X₁ ⟶ Y₁) (lt : Y₁ ⟶ Y₂) (la : Y₂ ⟶ Y₃)
    (lta : Y₁ ⟶ Y₃) (d : Y₃ ⟶ X₃) (hu : m ≫ v = w ≫ lt) (hl : lta = lt ≫ la) :
    t ≫ m ≫ v ≫ la ≫ d = t ≫ w ≫ lta ≫ d := by
  rw [reassoc_of% hu, hl, Category.assoc]

end TaylorSiteHelpers

section TaylorSiteEval

open AOmega PullbackClosure IntegralQPeriod

local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sp(" R ")" => smoothSpec.obj (op R)

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic chosenSmallEnvelopes

local instance taylorSiteEvalNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance taylorSiteEvalComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "b" => QBase.period c
local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "Mw" => (ModuleCat W : Type 2)
local notation "PJ" => ![(p.val : W), xi p.val c.C c.ε c.roots]

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104; BS Remark 16.16, p. 113.
Evaluating the unconditional coherent comparison `P.canonicalTaylorSiteIso c` at any index
`i : I` is the evaluated `P.unconditionalTaylorPeriodIso c` followed by `P.realizationAt c i`. -/
theorem PeriodLabels.System.canonicalTaylorSiteIso_eval {I : Type} [PartialOrder I]
    (P : PeriodLabels.System I) (i : I) :
    ((evaluation I Mw).obj i).mapDerivedCategory.map (P.canonicalTaylorSiteIso c).hom ≫
        (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
        (qLowerComplexIso b).hom.app (P.rings.obj i) =
      ((evaluation I Mw).obj i).mapDerivedCategory.map (P.unconditionalTaylorPeriodIso c).hom ≫
        (P.realizationAt c i).hom :=
  (congrArg (fun e => ((evaluation I Mw).obj i).mapDerivedCategory.map e.hom ≫
      (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
      (qLowerComplexIso b).hom.app (P.rings.obj i)) (P.canonicalTaylorSiteIso_def c)).trans
    ((congrArg (· ≫ _) (((evaluation I Mw).obj i).mapDerivedCategory.map_comp
      (P.unconditionalTaylorPeriodIso c).hom (P.canonicalPeriodSiteIso c).hom)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (PeriodLabels.System.canonicalPeriodSiteIso_eval c P i))))

/-- Evaluating `P.canonicalTaylorSiteIso c` at `i : I` and restricting along `smallRes` is the
evaluated `P.unconditionalTaylorPeriodIso c` followed by the local block comparison `labelledN`. -/
theorem PeriodLabels.System.canonicalTaylorSiteIso_eval_restrict {I : Type} [PartialOrder I]
    (P : PeriodLabels.System I) (i : I) :
    ((evaluation I Mw).obj i).mapDerivedCategory.map (P.canonicalTaylorSiteIso c).hom ≫
        (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
        (qLowerComplexIso b).hom.app (P.rings.obj i) ≫
        smallRes b (P.B i).A (P.presentation c i) =
      ((evaluation I Mw).obj i).mapDerivedCategory.map (P.unconditionalTaylorPeriodIso c).hom ≫
        (collectQEval (P.normalized c ⋙ qLiftChains W) i).hom ≫
        (qLiftChainsIso W).hom.app ((P.normalized c).obj i) ≫
        (labelledN c (P.B i).q (P.B i).A (P.B i).φ).hom :=
  (congrArg (fun e => ((evaluation I Mw).obj i).mapDerivedCategory.map e.hom ≫
      (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
      (qLowerComplexIso b).hom.app (P.rings.obj i) ≫
      smallRes b (P.B i).A (P.presentation c i)) (P.canonicalTaylorSiteIso_def c)).trans
    ((congrArg (· ≫ _) (((evaluation I Mw).obj i).mapDerivedCategory.map_comp
      (P.unconditionalTaylorPeriodIso c).hom (P.canonicalPeriodSiteIso c).hom)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (PeriodLabels.System.canonicalPeriodSiteIso_eval_restrict c P i))))

/-- Calibrated pointwise evaluation of `(canonicalCompletionUnit I W PJ).unit`: composing
`completeDiagramEvalAtIso` with `cechUnitToDerivedCompletionUnitIso` recovers
`DerivedCompletion.derivedCompletionUnit W PJ` on every diagram `K` and index `i : I`. -/
theorem canonicalCompletionUnit_eval_derivedCompletionUnit {I : Type} [SmallCategory I]
    (i : I) (K : DerivedCategory (I ⥤ ModuleCat.{0} W)) :
    ((evaluation I (ModuleCat.{0} W)).obj i).mapDerivedCategory.map
          ((CoherentChange.canonicalCompletionUnit I W PJ).unit.app K) ≫
        (completeDiagramEvalAtIso I W PJ i).hom.app K ≫
        (cechUnitToDerivedCompletionUnitIso W PJ).hom.app
          (((evaluation I (ModuleCat.{0} W)).obj i).mapDerivedCategory.obj K) =
      (DerivedCompletion.derivedCompletionUnit W PJ).app
        (((evaluation I (ModuleCat.{0} W)).obj i).mapDerivedCategory.obj K) :=
  completeDiagramUnit_eval_at_derivedCompletionUnit I W PJ i K

/-- Evaluation of the coherent q-crystalline map induced by a natural transformation of
diagrams of smooth rings: after `collectQEval` and `qLowerComplexIso` it is the q-site
restriction `(qSections b).map (α.app i)`. -/
theorem collectQ_qLowerComplex_eval {I : Type} [PartialOrder I] {F G : I ⥤ SmoothZ}
    (α : F ⟶ G) (i : I) :
    ((evaluation I Mw).obj i).mapDerivedCategory.map
          (Q.map (collectQ.map (Functor.whiskerRight α (qLowerComplex b)))) ≫
        (collectQEval (G ⋙ qLowerComplex b) i).hom ≫
        (qLowerComplexIso b).hom.app (G.obj i) =
      (collectQEval (F ⋙ qLowerComplex b) i).hom ≫
        (qLowerComplexIso b).hom.app (F.obj i) ≫ (qSections b).map (α.app i) := by
  have h1 : ((evaluation I Mw).obj i).mapDerivedCategory.map
        (Q.map (collectQ.map (Functor.whiskerRight α (qLowerComplex b)))) ≫
        (collectQEval (G ⋙ qLowerComplex b) i).hom =
      (collectQEval (F ⋙ qLowerComplex b) i).hom ≫ Q.map ((qLowerComplex b).map (α.app i)) :=
    ((evaluation I Mw).obj i).mapDerivedCategoryFactors_hom_naturality
      (collectQ.map (Functor.whiskerRight α (qLowerComplex b)))
  have h2 : Q.map ((qLowerComplex b).map (α.app i)) ≫ (qLowerComplexIso b).hom.app (G.obj i) =
      (qLowerComplexIso b).hom.app (F.obj i) ≫ (qSections b).map (α.app i) :=
    (qLowerComplexIso b).hom.naturality (α.app i)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h1).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h2)))

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104; BS Remark 16.16, p. 113.
Evaluation of the retract descent `coherentTaylorToQSiteIsoOfRetract c r e he` at an index
`i : I`: the Taylor inclusion `r.i`, then the evaluated `P.unconditionalTaylorPeriodIso c`,
then `P.realizationAt c i`, then the q-site restriction along `r.r.app i`. -/
theorem coherentTaylorToQSiteIsoOfRetract_eval {I : Type} [PartialOrder I]
    {D : I ⥤ SmoothZ} {P : PeriodLabels.System I}
    (r : Retract D P.rings) (e : PeriodLabels.SystemHom P P) (he : e.rings = r.r ≫ r.i)
    (i : I) :
    ((evaluation I Mw).obj i).mapDerivedCategory.map
          (coherentTaylorToQSiteIsoOfRetract c r e he).hom ≫
        (collectQEval (D ⋙ qLowerComplex b) i).hom ≫
        (qLowerComplexIso b).hom.app (D.obj i) =
      ((evaluation I Mw).obj i).mapDerivedCategory.map ((taylorDiagramFunctor c I).map r.i) ≫
        ((evaluation I Mw).obj i).mapDerivedCategory.map (P.unconditionalTaylorPeriodIso c).hom ≫
        (P.realizationAt c i).hom ≫ (qSections b).map (r.r.app i) := by
  let E := ((evaluation I Mw).obj i).mapDerivedCategory
  let X := (collectQEval (D ⋙ qLowerComplex b) i).hom ≫ (qLowerComplexIso b).hom.app (D.obj i)
  have hhom : E.map (coherentTaylorToQSiteIsoOfRetract c r e he).hom =
      E.map ((taylorDiagramFunctor c I).map r.i) ≫ E.map (P.canonicalTaylorSiteIso c).hom ≫
        E.map (Q.map (collectQ.map (Functor.whiskerRight r.r (qLowerComplex b)))) :=
    (congrArg E.map (coherentTaylorToQSiteIsoOfRetract_hom c r e he)).trans
      ((E.map_comp _ _).trans (congrArg (_ ≫ ·) (E.map_comp _ _)))
  have hr := collectQ_qLowerComplex_eval c r.r i
  have ht := PeriodLabels.System.canonicalTaylorSiteIso_eval c P i
  have hmid : E.map (P.canonicalTaylorSiteIso c).hom ≫
        E.map (Q.map (collectQ.map (Functor.whiskerRight r.r (qLowerComplex b)))) ≫ X =
      E.map (P.unconditionalTaylorPeriodIso c).hom ≫ (P.realizationAt c i).hom ≫
        (qSections b).map (r.r.app i) :=
    (congrArg (_ ≫ ·) hr).trans ((assoc_left4 _ _ _ _).symm.trans
      ((congrArg (· ≫ _) ht).trans (Category.assoc _ _ _)))
  exact (congrArg (· ≫ X) hhom).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans hmid)))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103, with BS Remark 16.16.
For every finite affine cover `U` of a smooth scheme `Y`, the unconditional coherent
comparison `taylorToQDiagramIso c Y U` is computed at every intersection by a simultaneous
labelled presentation `P`, a retract `r` of `rings Y U` onto `P.rings` whose idempotent is the
strict `SystemHom` `e`, the evaluated `P.unconditionalTaylorPeriodIso c` and
`P.realizationAt c i`. -/
theorem taylorToQDiagramIso_eval (Y : SmSch) (U : FiniteAffines Y.obj) :
    ∃ (P : PeriodLabels.System U.intersections) (r : Retract (FiniteAffines.rings Y U) P.rings)
      (e : PeriodLabels.SystemHom P P), e.rings = r.r ≫ r.i ∧
      ∀ i : U.intersections,
        ((evaluation U.intersections Mw).obj i).mapDerivedCategory.map
              (taylorToQDiagramIso c Y U).hom ≫
            (collectQEval (FiniteAffines.rings Y U ⋙ qLowerComplex b) i).hom ≫
            (qLowerComplexIso b).hom.app ((FiniteAffines.rings Y U).obj i) =
          ((evaluation U.intersections Mw).obj i).mapDerivedCategory.map
              ((taylorDiagramFunctor c U.intersections).map r.i) ≫
            ((evaluation U.intersections Mw).obj i).mapDerivedCategory.map
              (P.unconditionalTaylorPeriodIso c).hom ≫
            (P.realizationAt c i).hom ≫ (qSections b).map (r.r.app i) := by
  obtain ⟨P, r, e, he, h⟩ := coherentTaylorToQSiteIso_exists_retract c (FiniteAffines.rings Y U)
  exact ⟨P, r, e, he, fun i =>
    (congrArg (fun φ => ((evaluation U.intersections Mw).obj i).mapDerivedCategory.map φ.hom ≫
        (collectQEval (FiniteAffines.rings Y U ⋙ qLowerComplex b) i).hom ≫
        (qLowerComplexIso b).hom.app ((FiniteAffines.rings Y U).obj i)) h).trans
      (coherentTaylorToQSiteIsoOfRetract_eval c r e he i)⟩

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104, with BS Remark 16.16 and BS Theorem 17.2.
On the one-chart cover `spectrumCover E` of a smooth `ℤ`-algebra `E`, the value
`taylorToQDiagramIsoAt c Sp(E) (spectrumCover E) (spectrumTop E)` followed by the affine
extraction `affineIsoOfCoherent c α E` of any coherent comparison `α` is the derived limit
(computed by `coverDerivedLimitUniqueIso`) of the coherent composite
`taylorToQDiagramIso ≫ α`, followed by formal cover descent. -/
theorem taylorToQDiagramIsoAt_spectrumCover (E : SmoothZ)
    (α : ∀ (Y : SmSch) (U : FiniteAffines Y.obj) (D : QIntegralModel c Y),
      qDiagram (.period c) Y U ≅ formalCoverDiagram c Y U D) :
    have := spectrumTop_restriction_iso E
    (taylorToQDiagramIsoAt c Sp(E) (spectrumCover E) (spectrumTop E)).hom ≫
        (qSections b).map (inv (periodRestriction E (spectrumCover E) (spectrumTop E))) ≫
        (affineIsoOfCoherent c α E).hom =
      (taylorDiagramAt c (FiniteAffines.rings Sp(E) (spectrumCover E)) (spectrumTop E)).inv ≫
        (coverDerivedLimitUniqueIso c E).inv.app
          (taylorDiagram c (FiniteAffines.rings Sp(E) (spectrumCover E))) ≫
        (coverDerivedLimit (spectrumCover E).intersections (Ainf c)).map
          ((taylorToQDiagramIso c Sp(E) (spectrumCover E)).hom ≫
            (α Sp(E) (spectrumCover E) (.ofAffine c E)).hom) ≫
        (formalCoverDescent c Sp(E) (spectrumCover E) (.ofAffine c E)).inv := by
  intro _
  let t := spectrumTop E
  let ρ := periodRestriction E (spectrumCover E) t
  let qA := qDiagramAt (.period c) Sp(E) (spectrumCover E) t
  let τ := (taylorToQDiagramIso c Sp(E) (spectrumCover E)).hom
  let L := coverDerivedLimit (spectrumCover E).intersections (Ainf c)
  let u := coverDerivedLimitUniqueIso c E
  let a := (α Sp(E) (spectrumCover E) (.ofAffine c E)).hom
  let d := (formalCoverDescent c Sp(E) (spectrumCover E) (.ofAffine c E)).inv
  let Ev := ((evaluation (spectrumCover E).intersections (ModuleCat.{1} W)).obj t).mapDerivedCategory
  have hρ : (qSections b).map (inv ρ) ≫ (qSections b).map ρ = 𝟙 _ :=
    ((qSections b).map_comp _ _).symm.trans
      ((congrArg (qSections b).map (IsIso.inv_hom_id ρ)).trans ((qSections b).map_id _))
  have hq : qA.hom ≫ (qSections b).map (inv ρ) ≫ (qSections b).map ρ ≫ qA.inv = 𝟙 _ :=
    (congrArg (qA.hom ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ qA.inv) hρ).trans (Category.id_comp _)))).trans qA.hom_inv_id
  have hu : Ev.map τ ≫ u.inv.app (qDiagram (.period c) Sp(E) (spectrumCover E)) =
      u.inv.app (taylorDiagram c (FiniteAffines.rings Sp(E) (spectrumCover E))) ≫ L.map τ :=
    u.inv.naturality τ
  have hA : (affineIsoOfCoherent c α E).hom =
      (qSections b).map ρ ≫ qA.inv ≫ u.inv.app (qDiagram (.period c) Sp(E) (spectrumCover E)) ≫
        L.map a ≫ d :=
    affineIsoOfCoherent_hom c α E
  have hT : (taylorToQDiagramIsoAt c Sp(E) (spectrumCover E) t).hom =
      (taylorDiagramAt c (FiniteAffines.rings Sp(E) (spectrumCover E)) t).inv ≫ Ev.map τ ≫ qA.hom :=
    taylorToQDiagramIsoAt_hom c Sp(E) (spectrumCover E) t
  have h1 := cancel_chain
    (taylorDiagramAt c (FiniteAffines.rings Sp(E) (spectrumCover E)) t).inv (Ev.map τ) qA.hom
    ((qSections b).map (inv ρ)) ((qSections b).map ρ) qA.inv
    (u.inv.app (qDiagram (.period c) Sp(E) (spectrumCover E)) ≫ L.map a ≫ d) hq
  have h2 := paste_natural
    (taylorDiagramAt c (FiniteAffines.rings Sp(E) (spectrumCover E)) t).inv (Ev.map τ)
    (u.inv.app (qDiagram (.period c) Sp(E) (spectrumCover E)))
    (u.inv.app (taylorDiagram c (FiniteAffines.rings Sp(E) (spectrumCover E))))
    (L.map τ) (L.map a) (L.map (τ ≫ a)) d hu (L.map_comp τ a)
  exact (congrArg₂ (fun x y => x ≫ (qSections b).map (inv ρ) ≫ y) hT hA).trans (h1.trans h2)

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104, with BS Theorem 17.2.
For any combined canonical comparison record `d` (such as the BS Theorem 17.2 leaf
`bs_17_2_combined_prismatic_aomega_comparison`), the one-chart value of `taylorToQDiagramIso`
followed by the affine BS comparison `d.affine.iso E` is the derived limit of the coherent
composite `taylorToQDiagramIso ≫ d.coherent.iso` followed by formal cover descent. -/
theorem taylorToQDiagramIsoAt_spectrumCover_combined (E : SmoothZ)
    (d : CombinedPrismaticAOmegaComparisonData c) :
    have := spectrumTop_restriction_iso E
    (taylorToQDiagramIsoAt c Sp(E) (spectrumCover E) (spectrumTop E)).hom ≫
        (qSections b).map (inv (periodRestriction E (spectrumCover E) (spectrumTop E))) ≫
        (d.affine.iso E).hom =
      (taylorDiagramAt c (FiniteAffines.rings Sp(E) (spectrumCover E)) (spectrumTop E)).inv ≫
        (coverDerivedLimitUniqueIso c E).inv.app
          (taylorDiagram c (FiniteAffines.rings Sp(E) (spectrumCover E))) ≫
        (coverDerivedLimit (spectrumCover E).intersections (Ainf c)).map
          ((taylorToQDiagramIso c Sp(E) (spectrumCover E)).hom ≫
            (d.coherent.iso Sp(E) (spectrumCover E) (.ofAffine c E)).hom) ≫
        (formalCoverDescent c Sp(E) (spectrumCover E) (.ofAffine c E)).inv := by
  intro _
  rw [d.agree E]
  exact taylorToQDiagramIsoAt_spectrumCover c E d.coherent.iso

/-- Paper: Complete I.3.5.3.2, p. 104 (`Gaussian.algebra` specialization), with BS Theorem 17.2.
`taylorToQDiagramIsoAt_spectrumCover_combined` on the Gaussian double cover
`AOmega.Gaussian.algebra`. -/
theorem taylorToQDiagramIsoAt_gaussian (d : CombinedPrismaticAOmegaComparisonData c) :
    have := spectrumTop_restriction_iso Gaussian.algebra
    (taylorToQDiagramIsoAt c Sp(Gaussian.algebra) (spectrumCover Gaussian.algebra)
          (spectrumTop Gaussian.algebra)).hom ≫
        (qSections b).map (inv (periodRestriction Gaussian.algebra (spectrumCover Gaussian.algebra)
          (spectrumTop Gaussian.algebra))) ≫
        (d.affine.iso Gaussian.algebra).hom =
      (taylorDiagramAt c (FiniteAffines.rings Sp(Gaussian.algebra) (spectrumCover Gaussian.algebra))
          (spectrumTop Gaussian.algebra)).inv ≫
        (coverDerivedLimitUniqueIso c Gaussian.algebra).inv.app
          (taylorDiagram c (FiniteAffines.rings Sp(Gaussian.algebra) (spectrumCover Gaussian.algebra))) ≫
        (coverDerivedLimit (spectrumCover Gaussian.algebra).intersections (Ainf c)).map
          ((taylorToQDiagramIso c Sp(Gaussian.algebra) (spectrumCover Gaussian.algebra)).hom ≫
            (d.coherent.iso Sp(Gaussian.algebra) (spectrumCover Gaussian.algebra)
              (.ofAffine c Gaussian.algebra)).hom) ≫
        (formalCoverDescent c Sp(Gaussian.algebra) (spectrumCover Gaussian.algebra)
          (.ofAffine c Gaussian.algebra)).inv :=
  taylorToQDiagramIsoAt_spectrumCover_combined c Gaussian.algebra d

/-- Paper: Complete Theorem I.3.5.3.2, p. 104, with BS Remark 16.16.
On the one-chart cover `spectrumCover E` (in particular for `E = Gaussian.algebra`), the
coherent `taylorToQDiagramIso` at `spectrumTop E` is computed by a labelled presentation, a
retract with strict idempotent, the evaluated `unconditionalTaylorPeriodIso` and
`realizationAt` (specialization of `taylorToQDiagramIso_eval`). -/
theorem taylorToQDiagramIso_eval_spectrumTop (E : SmoothZ) :
    ∃ (P : PeriodLabels.System (spectrumCover E).intersections)
      (r : Retract (FiniteAffines.rings Sp(E) (spectrumCover E)) P.rings)
      (e : PeriodLabels.SystemHom P P), e.rings = r.r ≫ r.i ∧
        ((evaluation (spectrumCover E).intersections Mw).obj (spectrumTop E)).mapDerivedCategory.map
              (taylorToQDiagramIso c Sp(E) (spectrumCover E)).hom ≫
            (collectQEval (FiniteAffines.rings Sp(E) (spectrumCover E) ⋙ qLowerComplex b)
              (spectrumTop E)).hom ≫
            (qLowerComplexIso b).hom.app ((FiniteAffines.rings Sp(E) (spectrumCover E)).obj
              (spectrumTop E)) =
          ((evaluation (spectrumCover E).intersections Mw).obj (spectrumTop E)).mapDerivedCategory.map
              ((taylorDiagramFunctor c (spectrumCover E).intersections).map r.i) ≫
            ((evaluation (spectrumCover E).intersections Mw).obj (spectrumTop E)).mapDerivedCategory.map
              (P.unconditionalTaylorPeriodIso c).hom ≫
            (P.realizationAt c (spectrumTop E)).hom ≫ (qSections b).map (r.r.app (spectrumTop E)) := by
  obtain ⟨P, r, e, he, h⟩ := taylorToQDiagramIso_eval c Sp(E) (spectrumCover E)
  exact ⟨P, r, e, he, h (spectrumTop E)⟩

end TaylorSiteEval

end Masullo.Foundations.PrismaticSite
