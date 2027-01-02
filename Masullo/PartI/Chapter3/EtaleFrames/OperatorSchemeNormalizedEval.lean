module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeRestrictionEval
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUncollapsed_Application

/-!
# Normalized evaluation of a simultaneous family of frames

Paper: Complete I.3.5.3.1, pp. 102–103. The normalization at each
index is the small-envelope restriction with its specified limit
comparison. Adapt the calculation in CoherentQSiteGlobalization_Period_Eval
to the normalized nerve of a framed ring.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open scoped NormedField Valued nonZeroDivisors Classical

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

open Masullo.Foundations.ChartSite

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

open Masullo.ADII.Scholze Masullo.ADII.Higher Masullo.Complete.EInfinity
open Masullo.ADI.Scholze
open scoped Simplicial
attribute [local instance] SplitEnvelope.frameEnvelopes

namespace Principal

namespace Frames

open DerivedCategory PointResolution Masullo.ADII ToricNerve

variable {I : Type} [SmallCategory I] (P : Frames I)
local notation "b" => QBase.period c
local notation "W" => QBase.ring (QBase.period c)
local notation "M" => (ModuleCat (ULift W : Type 1) : Type 2)
local notation "F(" i ")" => CategoryTheory.Functor.obj (qPoints b)
  (op (CategoryTheory.Functor.obj (Frames.rings P) i))

open AlgebraicTopology ChartSite.NormalizedLimit
open Masullo.Foundations.PrismaticSite.CoherentLimit

local notation "Mw" => (ModuleCat W : Type 2)
local notation "emb" => ComplexShape.embeddingUpNat
local notation "upN" => ComplexShape.up ℕ
local notation "upZ" => ComplexShape.up ℤ

open Masullo.ADIV.PrimeComparison
attribute [local instance] lowerAllLimits lowerAllColimits
local notation "Lw" => CategoryTheory.Functor.obj (Functor.whiskeringRight I M Mw) (qLower b)
local notation "U₁" => (ModuleCat.uliftFunctor W : (ModuleCat W : Type 1) ⥤ (ModuleCat W : Type 2))

attribute [local instance] schemeRaiseAdditive enoughAll limAllAdditive limTestAdditive spreadAdditive
open Masullo.Foundations.PrismaticSite.PeriodLabels
private theorem assoc_left4 {C : Type*} [Category* C]
    {A B D E F : C} (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E) (k : E ⟶ F) :
    (f ≫ g ≫ h) ≫ k = f ≫ g ≫ h ≫ k := by
  rw [Category.assoc, Category.assoc]

private theorem assoc_left5 {C : Type*} [Category* C]
    {A B D E F G : C} (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E) (k : E ⟶ F) (l : F ⟶ G) :
    (f ≫ g ≫ h ≫ k) ≫ l = f ≫ g ≫ h ≫ k ≫ l := by
  rw [Category.assoc, Category.assoc, Category.assoc]

/-- Chain-level identification between any normalized-to-alternating comparison satisfying the
`normalizedAlternating_eval` formula and `genericPassAlt`. -/
private theorem eval_normalized_to_alt (i : I)
    (α : (qRealize W).obj (P.nerves c ⋙ BEPeriods.normalizedNerve W) ≅ (Lw).mapDerivedCategory.obj ((positive (I ⥤ M)).obj (P.alternatingAll c)))
    (hnorm :
      ((CategoryTheory.evaluation I Mw).obj i).mapDerivedCategory.map (α.hom ≫
          ((Lw).mapDerivedCategoryFactors.app ((P.alternatingAll c).extend emb)).hom ≫
          Q.map (((Lw).mapExtendIso (P.alternatingAll c) emb).hom ≫
            (collectExtendIso (((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c))).hom)) ≫
        (collectQEval ((((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c)).asFunctor ⋙
          (emb).extendFunctor Mw) i).hom =
      (collectQEval (P.nerves c ⋙ BEPeriods.normalizedNerve W ⋙
          qLiftChains W) i).hom ≫
        Q.map (((U₁).mapExtendIso _ emb).hom ≫ HomologicalComplex.extendMap
          (((U₁).mapHomologicalComplex upN).map (NormalizedLimit.inclusion ((P.nerveModules c).obj i)) ≫
            (changeAltIso (U₁) ((P.nerveModules c).obj i)).hom ≫
            (changeAltIso ((CategoryTheory.evaluation I M).obj i ⋙ qLower b)
              ((genericReadΔ (I ⥤ M)).obj (P.raisedNerves c))).inv) emb)) :
    ((CategoryTheory.evaluation I Mw).obj i).mapDerivedCategory.map α.hom ≫
        (evalLowerIso c i).hom.app ((positive (I ⥤ M)).obj (P.alternatingAll c)) ≫
        (qLower b).mapDerivedCategory.map
          ((genericChangePos ((CategoryTheory.evaluation I M).obj i) (P.alternatingAll c)).hom ≫
            (positive M).map (changeAltRead ((CategoryTheory.evaluation I M).obj i) (P.raisedNerves c)).hom) =
      (collectQEval (P.nerves c ⋙ BEPeriods.normalizedNerve W ⋙
          qLiftChains W) i).hom ≫
        (qLiftChainsIso W).hom.app
          ((P.nerves c ⋙ BEPeriods.normalizedNerve W).obj i) ≫
        (liftComplex W).map
          (NormalizedLimit.inclusion (levelModules (smallNerve b (P.rings.obj i) (framePolynomial b (P.frame i))))) ≫
        (genericPassAlt W (levelModules (smallNerve b (P.rings.obj i) (framePolynomial b (P.frame i))))).hom := by
  let E_Mw := (CategoryTheory.evaluation I Mw).obj i
  let E_M := (CategoryTheory.evaluation I M).obj i
  let K₀ := P.alternatingAll c
  let X := levelModules (smallNerve b (P.rings.obj i) (framePolynomial b (P.frame i)))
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
      (collectQEval (P.nerves c ⋙ BEPeriods.normalizedNerve W ⋙
          qLiftChains W) i).hom ≫
        Q.map ((((U₁).mapExtendIso _ emb).hom ≫ HomologicalComplex.extendMap
          (((U₁).mapHomologicalComplex upN).map (NormalizedLimit.inclusion ((P.nerveModules c).obj i)) ≫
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
        (collectQEval (P.nerves c ⋙ BEPeriods.normalizedNerve W ⋙
            qLiftChains W) i).hom ≫
          Q.map (((U₁).mapExtendIso _ emb).hom ≫ HomologicalComplex.extendMap
            (((U₁).mapHomologicalComplex upN).map (NormalizedLimit.inclusion ((P.nerveModules c).obj i)) ≫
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
        (collectQEval (P.nerves c ⋙ BEPeriods.normalizedNerve W ⋙
            qLiftChains W) i).hom ≫
          Q.map (((U₁).mapExtendIso _ emb).hom ≫ HomologicalComplex.extendMap
            (((U₁).mapHomologicalComplex upN).map (NormalizedLimit.inclusion ((P.nerveModules c).obj i)) ≫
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
          ((P.nerves c ⋙ BEPeriods.normalizedNerve W).obj i) ≫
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
          (((U₁).mapHomologicalComplex upN).map (NormalizedLimit.inclusion ((P.nerveModules c).obj i)) ≫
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
              (((U₁).mapHomologicalComplex upN).map (NormalizedLimit.inclusion ((P.nerveModules c).obj i)) ≫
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
      ((collectQEval (P.nerves c ⋙ BEPeriods.normalizedNerve W ⋙
          qLiftChains W) i).hom ≫
        Q.map ((((U₁).mapExtendIso _ emb).hom ≫ HomologicalComplex.extendMap
          (((U₁).mapHomologicalComplex upN).map (NormalizedLimit.inclusion ((P.nerveModules c).obj i)) ≫
            (changeAltIso (U₁) ((P.nerveModules c).obj i)).hom ≫
            (changeAltIso (E_M ⋙ qLower b)
              ((genericReadΔ (I ⥤ M)).obj (P.raisedNerves c))).inv) emb) ≫ ψ₁_iso.inv)) ≫
        Q.map ψ₂_iso.hom ≫ (qLower b).mapDerivedCategoryFactors.inv.app _ =
      (collectQEval (P.nerves c ⋙ BEPeriods.normalizedNerve W ⋙
          qLiftChains W) i).hom ≫
        (qLiftChainsIso W).hom.app
          ((P.nerves c ⋙ BEPeriods.normalizedNerve W).obj i) ≫
        (liftComplex W).map (NormalizedLimit.inclusion X) ≫
        (genericPassAlt W X).hom := by
    rw [hRHS, Category.assoc]
    congr 1
    erw [← Category.assoc (Q.map _), ← Q.map_comp, hchain]
    rfl
  exact hstep1.trans (hL_fin.trans hstep2)

/-- Extension by zero of the comparison with the raised alternating complexes. -/
@[expose] def vertexExtend :
    P.alternating c ⋙ (U₁).mapHomologicalComplex upZ ≅
      (P.loweredAlternating c).asFunctor ⋙ (emb).extendFunctor Mw :=
  Functor.isoWhiskerLeft (P.nerves c ⋙ affineCochains W)
    (NatIso.ofComponents (fun K => (U₁).mapExtendIso K emb)
      (fun f => (U₁).mapExtendIso_hom_naturality f emb) :
      (emb).extendFunctor _ ⋙ (U₁).mapHomologicalComplex upZ ≅
        (U₁).mapHomologicalComplex upN ⋙ (emb).extendFunctor Mw) ≪≫
    Functor.isoWhiskerRight (P.alternatingFamily c) ((emb).extendFunctor Mw)

/-- Alternating comparison through the chosen replacement. -/
@[expose] def vertexAlternating :
    (realize c).obj (P.alternating c) ≅
      (Lw).mapDerivedCategory.obj ((positive (I ⥤ M)).obj (P.alternatingAll c)) :=
  Q.mapIso (collectQ.mapIso (P.vertexExtend c)) ≪≫
    Q.mapIso (collectExtendIso (P.loweredAlternating c)).symm ≪≫
    Q.mapIso ((Lw).mapExtendIso (P.alternatingAll c) emb).symm ≪≫
    ((Lw).mapDerivedCategoryFactors.app ((P.alternatingAll c).extend emb)).symm

/-- Precompose with inclusion of normalized cochains. -/
@[expose] def normalizedAlternating :
    (realize c).obj (P.normalized c) ≅
      (Lw).mapDerivedCategory.obj ((positive (I ⥤ M)).obj (P.alternatingAll c)) :=
  @asIso _ _ _ _ _ (realize_inverts c (P.fromNormalized c)
    (P.fromNormalized_quasiIso c)) ≪≫ P.vertexAlternating c

private theorem normalizedAlternating_eval (i : I) :
    ((CategoryTheory.evaluation I Mw).obj i).mapDerivedCategory.map ((P.normalizedAlternating c).hom ≫
        ((Lw).mapDerivedCategoryFactors.app ((P.alternatingAll c).extend emb)).hom ≫
        DerivedCategory.Q.map (((Lw).mapExtendIso (P.alternatingAll c) emb).hom ≫
          (collectExtendIso (((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c))).hom)) ≫
      (collectQEval ((((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c)).asFunctor ⋙
        (emb).extendFunctor Mw) i).hom =
    (collectQEval (P.nerves c ⋙ BEPeriods.normalizedNerve W ⋙
        qLiftChains W) i).hom ≫
      DerivedCategory.Q.map (((U₁).mapExtendIso _ emb).hom ≫ HomologicalComplex.extendMap
        (((U₁).mapHomologicalComplex upN).map (NormalizedLimit.inclusion ((P.nerveModules c).obj i)) ≫
          (changeAltIso (U₁) ((P.nerveModules c).obj i)).hom ≫
          (changeAltIso ((CategoryTheory.evaluation I M).obj i ⋙ qLower b)
            ((genericReadΔ (I ⥤ M)).obj (P.raisedNerves c))).inv) emb) := by

  let g := Functor.whiskerRight (P.fromNormalized c) ((U₁).mapHomologicalComplex upZ) ≫
    (P.vertexExtend c).hom
  have h₀ : (P.normalizedAlternating c).hom ≫
      ((Lw).mapDerivedCategoryFactors.app ((P.alternatingAll c).extend emb)).hom ≫
        DerivedCategory.Q.map (((Lw).mapExtendIso (P.alternatingAll c) emb).hom ≫
          (collectExtendIso (((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c))).hom) =
      DerivedCategory.Q.map (collectQ.map g) := by
    let E := DerivedCategory.Q.mapIso
        (collectExtendIso (((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c))).symm ≪≫
      DerivedCategory.Q.mapIso ((Lw).mapExtendIso (P.alternatingAll c) emb).symm ≪≫
      ((Lw).mapDerivedCategoryFactors.app ((P.alternatingAll c).extend emb)).symm
    have e₁ : (P.normalizedAlternating c).hom ≫ E.inv =
        DerivedCategory.Q.map (collectQ.map g) := by
      dsimp only [g]
      rw [collectQ.map_comp, Q.map_comp]
      change (Q.map (collectQ.map _) ≫ Q.map (collectQ.map _) ≫ E.hom) ≫ E.inv = _
      rw [Category.assoc, Category.assoc, E.hom_inv_id, Category.comp_id]
      rfl
    simp only [E, Iso.trans_inv, Iso.symm_inv, Category.assoc] at e₁
    rw [DerivedCategory.Q.map_comp]
    exact e₁
  have h₁ := ((CategoryTheory.evaluation I Mw).obj i).mapDerivedCategoryFactors_hom_naturality
    (collectQ.map g)
  refine (congrArg (fun z => ((CategoryTheory.evaluation I Mw).obj i).mapDerivedCategory.map z ≫
    ((CategoryTheory.evaluation I Mw).obj i).mapDerivedCategoryFactors.hom.app _) h₀).trans (h₁.trans ?_)
  apply congrArg (_ ≫ ·)
  apply congrArg Q.map
  let X := (P.nerveModules c).obj i
  let f := NormalizedLimit.inclusion X
  let a := (P.alternatingAt c i).hom
  change ((U₁).mapHomologicalComplex upZ).map (HomologicalComplex.extendMap f emb) ≫
    ((U₁).mapExtendIso _ emb).hom ≫ HomologicalComplex.extendMap a emb =
      ((U₁).mapExtendIso _ emb).hom ≫ HomologicalComplex.extendMap
        (((U₁).mapHomologicalComplex upN).map f ≫ a) emb
  rw [← Category.assoc, (U₁).mapExtendIso_hom_naturality, Category.assoc,
    HomologicalComplex.extendMap_comp]

/-- Normalized cochains evaluated at a single index. -/
theorem vertexNormalized (i : I) :
    ((CategoryTheory.evaluation I Mw).obj i).mapDerivedCategory.map
        ((P.normalizedAlternating c).hom ≫ (P.fromAlternating c).hom) ≫
        (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
        (qLowerComplexIso b).hom.app (P.rings.obj i) ≫
        smallRes b (P.rings.obj i) (framePolynomial b (P.frame i)) =
      (collectQEval (P.nerves c ⋙ BEPeriods.normalizedNerve W ⋙ qLiftChains W) i).hom ≫
        (qLiftChainsIso W).hom.app ((P.nerves c ⋙ BEPeriods.normalizedNerve W).obj i) ≫
        (normalizationLimit (smallNerve b (P.rings.obj i) (framePolynomial b (P.frame i)))).hom := by
  let E_Mw := (CategoryTheory.evaluation I Mw).obj i
  let α := P.normalizedAlternating c
  have hsplit : (qLower b).mapDerivedCategory.map
        ((genericChangePos ((CategoryTheory.evaluation I M).obj i) (P.alternatingAll c)).hom ≫
          (positive M).map (changeAltRead ((CategoryTheory.evaluation I M).obj i) (P.raisedNerves c)).hom ≫
          (genericCompare (P.raisedNerves c ⋙ (CategoryTheory.evaluation I M).obj i)).hom) =
      (qLower b).mapDerivedCategory.map
          ((genericChangePos ((CategoryTheory.evaluation I M).obj i) (P.alternatingAll c)).hom ≫
            (positive M).map (changeAltRead ((CategoryTheory.evaluation I M).obj i) (P.raisedNerves c)).hom) ≫
        (qLower b).mapDerivedCategory.map
          (genericCompare (P.raisedNerves c ⋙ (CategoryTheory.evaluation I M).obj i)).hom := by
    rw [← Functor.map_comp, Category.assoc]
  have hmid :
      E_Mw.mapDerivedCategory.map α.hom ≫
          (evalLowerIso c i).hom.app ((positive (I ⥤ M)).obj (P.alternatingAll c)) ≫
          (qLower b).mapDerivedCategory.map
            ((genericChangePos ((CategoryTheory.evaluation I M).obj i) (P.alternatingAll c)).hom ≫
              (positive M).map (changeAltRead ((CategoryTheory.evaluation I M).obj i) (P.raisedNerves c)).hom ≫
              (genericCompare (P.raisedNerves c ⋙ (CategoryTheory.evaluation I M).obj i)).hom) =
        (collectQEval (P.nerves c ⋙ BEPeriods.normalizedNerve W ⋙
            qLiftChains W) i).hom ≫
          (qLiftChainsIso W).hom.app
            ((P.nerves c ⋙ BEPeriods.normalizedNerve W).obj i) ≫
          (normalizationLimit (smallNerve b (P.rings.obj i) (framePolynomial b (P.frame i)))).hom := by
    have h1 := congrArg (· ≫ (qLower b).mapDerivedCategory.map
      (genericCompare (P.raisedNerves c ⋙ (CategoryTheory.evaluation I M).obj i)).hom)
      (eval_normalized_to_alt c P i α (P.normalizedAlternating_eval c i))
    have hL : E_Mw.mapDerivedCategory.map α.hom ≫
          (evalLowerIso c i).hom.app ((positive (I ⥤ M)).obj (P.alternatingAll c)) ≫
          (qLower b).mapDerivedCategory.map
            ((genericChangePos ((CategoryTheory.evaluation I M).obj i) (P.alternatingAll c)).hom ≫
              (positive M).map (changeAltRead ((CategoryTheory.evaluation I M).obj i) (P.raisedNerves c)).hom ≫
              (genericCompare (P.raisedNerves c ⋙ (CategoryTheory.evaluation I M).obj i)).hom) =
        (E_Mw.mapDerivedCategory.map α.hom ≫
          (evalLowerIso c i).hom.app ((positive (I ⥤ M)).obj (P.alternatingAll c)) ≫
          (qLower b).mapDerivedCategory.map
            ((genericChangePos ((CategoryTheory.evaluation I M).obj i) (P.alternatingAll c)).hom ≫
              (positive M).map (changeAltRead ((CategoryTheory.evaluation I M).obj i) (P.raisedNerves c)).hom)) ≫
          (qLower b).mapDerivedCategory.map
            (genericCompare (P.raisedNerves c ⋙ (CategoryTheory.evaluation I M).obj i)).hom := by
      rw [hsplit]
      exact (assoc_left4 _ _ _ _).symm
    have hR : ((collectQEval (P.nerves c ⋙ BEPeriods.normalizedNerve W ⋙
              qLiftChains W) i).hom ≫
            (qLiftChainsIso W).hom.app
              ((P.nerves c ⋙ BEPeriods.normalizedNerve W).obj i) ≫
            (liftComplex W).map
              (NormalizedLimit.inclusion (levelModules (smallNerve b (P.rings.obj i) (framePolynomial b (P.frame i))))) ≫
            (genericPassAlt W (levelModules (smallNerve b (P.rings.obj i) (framePolynomial b (P.frame i))))).hom) ≫
          (qLower b).mapDerivedCategory.map
            (genericCompare (P.raisedNerves c ⋙ (CategoryTheory.evaluation I M).obj i)).hom =
        (collectQEval (P.nerves c ⋙ BEPeriods.normalizedNerve W ⋙
            qLiftChains W) i).hom ≫
          (qLiftChainsIso W).hom.app
            ((P.nerves c ⋙ BEPeriods.normalizedNerve W).obj i) ≫
          (normalizationLimit (smallNerve b (P.rings.obj i) (framePolynomial b (P.frame i)))).hom := by
      refine (assoc_left5 _ _ _ _ _).trans ?_
      exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
        (normalizationLimit_hom_eq (smallNerve b (P.rings.obj i) (framePolynomial b (P.frame i)))).symm)
    exact hL.trans (h1.trans hR)

  rw [Functor.map_comp, Category.assoc, eval_fromAlternating]
  exact hmid

end Frames

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
