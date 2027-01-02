module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFrameNormalization_Factors
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentNormalizationEval
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Evaluation of simultaneous small-envelope restriction

Paper: Complete I.3.5.3.1, pp. 102–103. Adapt the evaluation calculation
of CoherentQSiteGlobalization_Period_Eval to diagrams of arbitrary
framed rings. This presentation keeps the augmentation and comparison
with the derived limit explicit for the evaluation formula.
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
local notation "N" => QTest.forget b ⋙ testModules (QBase.P b)
local notation "F(" i ")" => CategoryTheory.Functor.obj (qPoints b)
  (op (CategoryTheory.Functor.obj (Frames.rings P) i))
local notation "Δ₁" => (AsSmall SimplexCategory : Type 1)

open AlgebraicTopology ChartSite.NormalizedLimit
open Masullo.Foundations.PrismaticSite.CoherentLimit

local notation "Mw" => (ModuleCat W : Type 2)
local notation "upZ" => ComplexShape.up ℤ

open Masullo.ADIV.PrimeComparison
attribute [local instance] lowerAllLimits lowerAllColimits
local notation "Lw" => CategoryTheory.Functor.obj (Functor.whiskeringRight I M Mw) (qLower b)

attribute [local instance] enoughAll limAllAdditive limTestAdditive spreadAdditive
open Masullo.Foundations.PrismaticSite.PeriodLabels
local instance schemeRaiseAdditive : (raise W).Additive := by unfold raise; infer_instance

private theorem assoc_left4 {C : Type*} [Category* C]
    {A B D E F : C} (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E) (k : E ⟶ F) :
    (f ≫ g ≫ h) ≫ k = f ≫ g ≫ h ≫ k := by
  rw [Category.assoc, Category.assoc]

private theorem assoc_left5 {C : Type*} [Category* C]
    {A B D E F G : C} (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E) (k : E ⟶ F) (l : F ⟶ G) :
    (f ≫ g ≫ h ≫ k) ≫ l = f ≫ g ≫ h ≫ k ≫ l := by
  rw [Category.assoc, Category.assoc, Category.assoc]

private theorem spreadVertices {K L : CochainComplex (AsSmall.{1} (QTest b) ⥤ M) ℤ} (φ : K ⟶ L)
    (hφ : QuasiIso φ) :
    QuasiIso (((P.spread c).mapHomologicalComplex upZ).map φ) := by
  rw [HomologicalComplex.quasiIso_iff_evaluation]
  intro n
  rw [HomologicalComplex.quasiIso_iff_evaluation]
  intro i
  have h := (HomologicalComplex.quasiIso_iff_evaluation φ).mp hφ
    (((P.testFamily c).obj i).obj n)
  exact h

@[expose] def vertexSingle : (P.spread c).mapCochainComplexPlus.obj (inDegreeZero (AsSmall.down ⋙ N)) ≅
    inDegreeZero (P.raisedNerves c) :=
  ObjectProperty.isoMk _ ((HomologicalComplex.singleMapHomologicalComplex (P.spread c) upZ 0).app
    (AsSmall.down ⋙ N))

/-- The augmentation of the restricted resolution. -/
@[expose] def augmentSites : inDegreeZero (P.raisedNerves c) ⟶ P.restrictedAll c :=
  (P.vertexSingle c).inv ≫ (P.spread c).mapCochainComplexPlus.map (PointResolution.unit N)

/-- The augmentation of the spread nerves into the spread resolutions is a
quasi-isomorphism. -/
theorem augmentSites_quasiIso : QuasiIso (P.augmentSites c).hom := by
  let e := P.vertexSingle c
  have : IsIso e.inv.hom := inferInstanceAs (IsIso ((ObjectProperty.ι _).map e.inv))
  exact (quasiIso_iff_comp_left e.inv.hom _).mpr (P.spreadVertices c _ (unit_quasiIso N))

private theorem augmentSites_hom : (P.augmentSites c).hom =
    (HomologicalComplex.singleMapHomologicalComplex (P.spread c) upZ 0).inv.app (AsSmall.down ⋙ N) ≫
      ((P.spread c).mapHomologicalComplex upZ).map (unit N).hom := by rfl

theorem vertexPlusIso {K L : CochainComplex.Plus (Δ₁ ⥤ I ⥤ M)} (f : K ⟶ L)
    (hf : QuasiIso f.hom) : IsIso (DerivedCategory.Plus.Q.map f) :=
  Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ hf

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Limits over Δ₁ of the single
replacement compute the derived limit of the raised nerve modules, hence the
alternating cochains of the diagram of nerves. -/
@[expose] def computedLimit : Q.obj ((lim.mapHomologicalComplex upZ).obj (P.injectiveAll c).obj) ≅
    (positive (I ⥤ M)).obj ((alternatingCofaceMapComplex (I ⥤ M)).obj
      ((genericReadΔ (I ⥤ M)).obj (P.raisedNerves c))) := by
  haveI := unit_isIso_of_injective (lim (J := Δ₁) (C := I ⥤ M)) (P.injectiveAll c)
    (P.replacementAll c).injective
  haveI := vertexPlusIso c (P.resolveAll c) (P.replacementAll c).quasiIso
  haveI := vertexPlusIso c (P.augmentSites c) (P.augmentSites_quasiIso c)
  exact asIso (DerivedCategory.Plus.ι.map
      ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlusUnit.app (P.injectiveAll c))) ≪≫
    (DerivedCategory.Plus.ι.mapIso ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.mapIso
      (asIso (DerivedCategory.Plus.Q.map (P.resolveAll c))))).symm ≪≫
    (DerivedCategory.Plus.ι.mapIso ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.mapIso
      (asIso (DerivedCategory.Plus.Q.map (P.augmentSites c))))).symm ≪≫
    (genericCompare (P.raisedNerves c)).symm

/-- The comparison with q-sections computed using the same resolution. -/
@[expose] def fromAlternating : (Lw).mapDerivedCategory.obj ((positive (I ⥤ M)).obj (P.alternatingAll c)) ≅
    Q.obj (collectQ.obj (P.rings ⋙ qLowerComplex b)) := by
  haveI : IsIso (Q.map (((Lw).mapHomologicalComplex upZ).map (P.restrictAll c))) :=
    (isIso_Q_map_iff_quasiIso _ _).mpr (P.restrictAll_quasiIso c)
  exact (Lw).mapDerivedCategory.mapIso (P.computedLimit c).symm ≪≫
    (Lw).mapDerivedCategoryFactors.app _ ≪≫
    (asIso (Q.map (((Lw).mapHomologicalComplex upZ).map (P.restrictAll c)))).symm

/-- The terms of `injectiveAll` are injective. -/
private theorem injectiveAll_injective (n : ℤ) : Injective ((P.injectiveAll c).obj.X n) :=
  (P.replacementAll c).injective n

/-- `resolveAll` is a quasi-isomorphism. -/
private theorem resolveAll_quasiIso : QuasiIso (P.resolveAll c).hom := (P.replacementAll c).quasiIso

/-- Public form of the evaluation of `restrictAll` at an index. -/
private theorem restrictAll_evaluation (i : I) :
    (((CategoryTheory.evaluation I M).obj i).mapHomologicalComplex upZ).map (P.restrictAll c) =
      (((P.restrictMap c).app i).hom ≫ (lim.mapHomologicalComplex upZ).map
        ((((Functor.whiskeringRight Δ₁ _ M).obj ((CategoryTheory.evaluation I M).obj i)).mapHomologicalComplex
          upZ).map (P.resolveAll c).hom)) ≫ (limEvalIso (P.injectiveAll c).obj i).inv :=
  P.restrictAll_eval c i

/-- The defining property of `computedLimit`: after the comparison of alternating
cochains with the derived limit and the derived augmentation of the single
replacement, it is the derived unit of the replacement. The instances are taken
as arguments; they are propositions. -/
private theorem computedLimit_hom_fac :
    (P.computedLimit c).hom ≫ (genericCompare (P.raisedNerves c)).hom ≫
      DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (P.augmentSites c ≫ P.resolveAll c))) =
    DerivedCategory.Plus.ι.map
      ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlusUnit.app (P.injectiveAll c)) := by
  have := unit_isIso_of_injective (lim (J := Δ₁) (C := I ⥤ M)) (P.injectiveAll c)
    (P.replacementAll c).injective
  have : IsIso (DerivedCategory.Plus.Q.map (P.resolveAll c)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ (P.replacementAll c).quasiIso
  have : IsIso (DerivedCategory.Plus.Q.map (P.augmentSites c)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ (P.augmentSites_quasiIso c)
  have h : (P.computedLimit c).hom = DerivedCategory.Plus.ι.map
        ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlusUnit.app (P.injectiveAll c)) ≫
      DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.map
        (inv (DerivedCategory.Plus.Q.map (P.resolveAll c)))) ≫
      DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.map
        (inv (DerivedCategory.Plus.Q.map (P.augmentSites c)))) ≫
      (genericCompare (P.raisedNerves c)).inv := by
    rfl
  have k : (lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.map
        (inv (DerivedCategory.Plus.Q.map (P.resolveAll c))) ≫
      (lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.map
        (inv (DerivedCategory.Plus.Q.map (P.augmentSites c))) ≫
      (lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (P.augmentSites c ≫ P.resolveAll c)) = 𝟙 _ := by
    rw [← Functor.map_comp, ← Functor.map_comp, Functor.map_comp DerivedCategory.Plus.Q,
      IsIso.inv_hom_id_assoc, IsIso.inv_hom_id, CategoryTheory.Functor.map_id]
  rw [h]
  erw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, k, Category.comp_id]

private theorem finishRestriction {C : Type*} [Category* C] {a b₀ d e : C}
    (s : a ≅ b₀) (t : b₀ ≅ d) (u : e ≅ d) :
    (s ≪≫ t ≪≫ u.symm).hom ≫ u.hom = s.hom ≫ t.hom := by
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
    u.inv_hom_id, Category.comp_id]

private theorem fromAlternating_hom_fac :
    (P.fromAlternating c).hom ≫ Q.map (((Lw).mapHomologicalComplex upZ).map (P.restrictAll c)) =
      (Lw).mapDerivedCategory.map (P.computedLimit c).inv ≫
        ((Lw).mapDerivedCategoryFactors.app _).hom := by

  have : IsIso (Q.map (((Lw).mapHomologicalComplex upZ).map (P.restrictAll c))) :=
    (isIso_Q_map_iff_quasiIso _ _).mpr (P.restrictAll_quasiIso c)
  exact finishRestriction ((Lw).mapDerivedCategory.mapIso (P.computedLimit c).symm)
    ((Lw).mapDerivedCategoryFactors.app _) (@asIso _ _ _ _ _ this)

/-- Evaluation and scalar lowering commute on derived categories. -/
@[expose] def evalLowerIso (i : I) :
    (Lw).mapDerivedCategory ⋙ ((CategoryTheory.evaluation I Mw).obj i).mapDerivedCategory ≅
      ((CategoryTheory.evaluation I M).obj i).mapDerivedCategory ⋙ (qLower b).mapDerivedCategory :=
  Functor.mapDerivedCategoryCompIso (Lw) ((CategoryTheory.evaluation I Mw).obj i) ≪≫
    (Functor.mapDerivedCategoryCompIso ((CategoryTheory.evaluation I M).obj i) (qLower b)).symm

theorem evalLowerIso_hom_app_Q (i : I) (X : CochainComplex (I ⥤ M) ℤ) :
    (evalLowerIso c i).hom.app (Q.obj X) =
      ((CategoryTheory.evaluation I Mw).obj i).mapDerivedCategory.map ((Lw).mapDerivedCategoryFactors.hom.app X) ≫
        ((CategoryTheory.evaluation I Mw).obj i).mapDerivedCategoryFactors.hom.app
          (((Lw).mapHomologicalComplex upZ).obj X) ≫
        (qLower b).mapDerivedCategoryFactors.inv.app
          ((((CategoryTheory.evaluation I M).obj i).mapHomologicalComplex upZ).obj X) ≫
        (qLower b).mapDerivedCategory.map
          (((CategoryTheory.evaluation I M).obj i).mapDerivedCategoryFactors.inv.app X) := by
  have h1 := Functor.mapDerivedCategoryCompIso_hom_app_Q_obj (Lw) ((CategoryTheory.evaluation I Mw).obj i) X
  have h2 := Functor.mapDerivedCategoryCompIso_hom_app_Q_obj ((CategoryTheory.evaluation I M).obj i) (qLower b) X
  have hcomp1 : Q.map ((Functor.mapHomologicalComplexCompIso
      (Iso.refl ((Lw) ⋙ (CategoryTheory.evaluation I Mw).obj i)) upZ).hom.app X) = 𝟙 _ := by
    have h0 : (Functor.mapHomologicalComplexCompIso
        (Iso.refl ((Lw) ⋙ (CategoryTheory.evaluation I Mw).obj i)) upZ).hom.app X = 𝟙 _ := by
      ext n : 1; rfl
    rw [h0]
    exact Q.map_id _
  have hcomp2 : Q.map ((Functor.mapHomologicalComplexCompIso
      (Iso.refl (((CategoryTheory.evaluation I M).obj i) ⋙ qLower b)) upZ).hom.app X) = 𝟙 _ := by
    have h0 : (Functor.mapHomologicalComplexCompIso
        (Iso.refl (((CategoryTheory.evaluation I M).obj i) ⋙ qLower b)) upZ).hom.app X = 𝟙 _ := by
      ext n : 1; rfl
    rw [h0]
    exact Q.map_id _
  rw [hcomp1] at h1
  erw [Category.id_comp] at h1
  rw [hcomp2] at h2
  erw [Category.id_comp] at h2
  have hinv : (Functor.mapDerivedCategoryCompIso ((CategoryTheory.evaluation I M).obj i) (qLower b)).inv.app (Q.obj X) =
      (((CategoryTheory.evaluation I M).obj i ⋙ qLower b).mapDerivedCategoryFactors.hom.app X) ≫
        (qLower b).mapDerivedCategoryFactors.inv.app
          ((((CategoryTheory.evaluation I M).obj i).mapHomologicalComplex upZ).obj X) ≫
        (qLower b).mapDerivedCategory.map
          (((CategoryTheory.evaluation I M).obj i).mapDerivedCategoryFactors.inv.app X) := by
    have h := congrArg (fun f =>
      ((Functor.mapDerivedCategoryCompIso ((CategoryTheory.evaluation I M).obj i) (qLower b)).inv.app (Q.obj X)) ≫ f) h2
    have hl : (Functor.mapDerivedCategoryCompIso ((CategoryTheory.evaluation I M).obj i) (qLower b)).inv.app (Q.obj X) ≫
        (Functor.mapDerivedCategoryCompIso ((CategoryTheory.evaluation I M).obj i) (qLower b)).hom.app (Q.obj X) = 𝟙 _ :=
      Iso.inv_hom_id_app _ _
    rw [hl] at h
    have h' := congrArg (fun f =>
      f ≫ (((CategoryTheory.evaluation I M).obj i ⋙ qLower b).mapDerivedCategoryFactors.hom.app X) ≫
        (qLower b).mapDerivedCategoryFactors.inv.app
          ((((CategoryTheory.evaluation I M).obj i).mapHomologicalComplex upZ).obj X) ≫
        (qLower b).mapDerivedCategory.map
          (((CategoryTheory.evaluation I M).obj i).mapDerivedCategoryFactors.inv.app X)) h
    simp only [Category.id_comp, Category.assoc, Iso.inv_hom_id_app_assoc,
      Iso.hom_inv_id_app_assoc, ← Functor.map_comp, Iso.hom_inv_id_app] at h'
    rw [(qLower b).mapDerivedCategory.map_id] at h'
    erw [Category.comp_id] at h'
    exact h'.symm
  change (Functor.mapDerivedCategoryCompIso (Lw) ((CategoryTheory.evaluation I Mw).obj i)).hom.app (Q.obj X) ≫
      (Functor.mapDerivedCategoryCompIso ((CategoryTheory.evaluation I M).obj i) (qLower b)).inv.app (Q.obj X) = _
  rw [h1, hinv]
  simp only [Category.assoc]
  erw [Iso.inv_hom_id_app_assoc]

local instance indexedIndexCompZero (i : I) :
    ((Functor.whiskeringLeft _ _ M).obj (projection ((qPoints b).obj (op (P.rings.obj i)))) ⋙
      (Functor.whiskeringLeft _ _ M).obj (P.index c i)).PreservesZeroMorphisms :=
  ⟨fun _ _ => by ext; rfl⟩

local instance indexedSpreadZero : (P.spread c).PreservesZeroMorphisms :=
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
            ((CategoryTheory.evaluation I M).obj i)).mapCochainComplexPlus.obj (inDegreeZero (P.raisedNerves c))))
        (Y := inDegreeZero (P.raisedNerves c ⋙ (CategoryTheory.evaluation I M).obj i))
        ((HomologicalComplex.singleMapHomologicalComplex ((Functor.whiskeringRight Δ₁ (I ⥤ M) M).obj
          ((CategoryTheory.evaluation I M).obj i)) upZ 0).app (P.raisedNerves c))).inv ≫
      ((Functor.whiskeringRight Δ₁ (I ⥤ M) M).obj
        ((CategoryTheory.evaluation I M).obj i)).mapCochainComplexPlus.map (P.augmentSites c ≫ P.resolveAll c) =
    (ObjectProperty.isoMk _
        (X := (((Functor.whiskeringLeft _ _ M).obj (projection ((qPoints b).obj (op (P.rings.obj i)))) ⋙
          (Functor.whiskeringLeft _ _ M).obj (P.index c i)).mapCochainComplexPlus.obj
            (inDegreeZero (AsSmall.down ⋙ N))))
        (Y := inDegreeZero (P.index c i ⋙ (forgetPoint ((qPoints b).obj (op (P.rings.obj i)))).leftOp ⋙ N))
        ((HomologicalComplex.singleMapHomologicalComplex
          ((Functor.whiskeringLeft _ _ M).obj (projection ((qPoints b).obj (op (P.rings.obj i)))) ⋙
            (Functor.whiskeringLeft _ _ M).obj (P.index c i)) upZ 0).app (AsSmall.down ⋙ N))).inv ≫
      ((Functor.whiskeringLeft _ _ M).obj (projection ((qPoints b).obj (op (P.rings.obj i)))) ⋙
        (Functor.whiskeringLeft _ _ M).obj (P.index c i)).mapCochainComplexPlus.map (unit N) ≫
      ((Functor.whiskeringRight Δ₁ (I ⥤ M) M).obj
        ((CategoryTheory.evaluation I M).obj i)).mapCochainComplexPlus.map (P.resolveAll c) := by
  let W_eval := (Functor.whiskeringRight Δ₁ (I ⥤ M) M).obj ((CategoryTheory.evaluation I M).obj i)
  let F := (qPoints b).obj (op (P.rings.obj i))
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.from_single_hom_ext
  have haug := P.augmentSites_hom c
  change ((HomologicalComplex.singleMapHomologicalComplex W_eval upZ 0).inv.app (P.raisedNerves c)).f 0 ≫
      ((W_eval.mapHomologicalComplex upZ).map ((P.augmentSites c).hom ≫ (P.resolveAll c).hom)).f 0 =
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
  have haug0 : (P.augmentSites c).hom.f 0 =
      (P.spread c).map ((unit N).hom.f 0) := by
    have h0 := congrArg (fun g => g.f 0) haug
    exact h0.trans ((congrArg (· ≫ _) h2).trans (Category.id_comp _))
  have hL :
      ((HomologicalComplex.singleMapHomologicalComplex W_eval upZ 0).inv.app
          (P.raisedNerves c)).f 0 ≫
        ((W_eval.mapHomologicalComplex upZ).map
          ((P.augmentSites c).hom ≫ (P.resolveAll c).hom)).f 0 =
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

/-- Evaluation of `P.fromAlternating c` at an index `i : I`. -/
theorem eval_fromAlternating (i : I) :
    ((CategoryTheory.evaluation I Mw).obj i).mapDerivedCategory.map (P.fromAlternating c).hom ≫
        (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
        (qLowerComplexIso b).hom.app (P.rings.obj i) ≫
        smallRes b (P.rings.obj i) (framePolynomial b (P.frame i)) =
      (evalLowerIso c i).hom.app ((positive (I ⥤ M)).obj (P.alternatingAll c)) ≫
        (qLower b).mapDerivedCategory.map
          ((genericChangePos ((CategoryTheory.evaluation I M).obj i) (P.alternatingAll c)).hom ≫
            (positive M).map (changeAltRead ((CategoryTheory.evaluation I M).obj i) (P.raisedNerves c)).hom ≫
            (genericCompare (P.raisedNerves c ⋙ (CategoryTheory.evaluation I M).obj i)).hom) := by
  have : HasCoproducts.{0} M := hasCoproducts_shrink.{0, 1}
  have : AB4OfSize.{0} M := AB4OfSize_shrink.{0, 1} M
  let E_Mw := (CategoryTheory.evaluation I Mw).obj i
  let E_M := (CategoryTheory.evaluation I M).obj i
  let W_eval := (Functor.whiskeringRight Δ₁ (I ⥤ M) M).obj E_M
  let F := (qPoints b).obj (op (P.rings.obj i))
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
      W_eval.mapCochainComplexPlus.map (P.augmentSites c ≫ P.resolveAll c)
  have haug_qi : QuasiIso aug_i.hom := by
    have h1 : QuasiIso (P.augmentSites c ≫ P.resolveAll c).hom := by
      have := P.augmentSites_quasiIso c
      have := P.resolveAll_quasiIso c
      change QuasiIso ((P.augmentSites c).hom ≫ (P.resolveAll c).hom)
      infer_instance
    have h2 : QuasiIso (W_eval.mapCochainComplexPlus.map (P.augmentSites c ≫ P.resolveAll c)).hom := by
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
  have hhd : (P.computedLimit c).inv ≫ DerivedCategory.Plus.ι.map
        ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlusUnit.app K) =
      (genericCompare (P.raisedNerves c)).hom ≫ DerivedCategory.Plus.ι.map
        ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (P.augmentSites c ≫ P.resolveAll c))) := by
    rw [← P.computedLimit_hom_fac c, Iso.inv_hom_id_assoc]
  have hgen := genericCompare_derived_eval i (P.injectiveAll_injective c)
    (P.augmentSites c ≫ P.resolveAll c) (P.computedLimit c).inv hhd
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
        smallRes b (P.rings.obj i) (framePolynomial b (P.frame i)) ≫ cancelIso := by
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
          smallRes b (P.rings.obj i) (framePolynomial b (P.frame i)) ≫ cancelIso :=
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
        smallRes b (P.rings.obj i) (framePolynomial b (P.frame i)) ≫ cancelIso =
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
          smallRes b (P.rings.obj i) (framePolynomial b (P.frame i)) ≫ cancelIso =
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
      (E_Mw.mapDerivedCategory.map (P.fromAlternating c).hom ≫
          (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
          (qLowerComplexIso b).hom.app (P.rings.obj i) ≫
          smallRes b (P.rings.obj i) (framePolynomial b (P.frame i))) ≫ cancelIso =
      E_Mw.mapDerivedCategory.map (P.fromAlternating c).hom ≫
        (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
        (qLowerComplexIso b).hom.app (P.rings.obj i) ≫
        smallRes b (P.rings.obj i) (framePolynomial b (P.frame i)) ≫ cancelIso :=
    assoc_left5 _ _ _ _ _
  have hfac := (congrArg E_Mw.mapDerivedCategory.map (P.fromAlternating_hom_fac c)).trans
    (E_Mw.mapDerivedCategory.map_comp _ _)
  have hL1 :
      E_Mw.mapDerivedCategory.map (P.fromAlternating c).hom ≫
          (collectQEval (P.rings ⋙ qLowerComplex b) i).hom ≫
          (qLowerComplexIso b).hom.app (P.rings.obj i) ≫
          smallRes b (P.rings.obj i) (framePolynomial b (P.frame i)) ≫ cancelIso =
      (E_Mw.mapDerivedCategory.map ((Lw).mapDerivedCategory.map (P.computedLimit c).inv) ≫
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
  have heval_nat := (evalLowerIso c i).hom.naturality (P.computedLimit c).inv
  dsimp only [Functor.comp_map] at heval_nat
  have hQapp := evalLowerIso_hom_app_Q c i ((lim.mapHomologicalComplex upZ).obj K.obj)
  have hstep1 :
      (E_Mw.mapDerivedCategory.map ((Lw).mapDerivedCategory.map (P.computedLimit c).inv) ≫
          E_Mw.mapDerivedCategory.map
            (((Lw).mapDerivedCategoryFactors.app ((lim.mapHomologicalComplex upZ).obj K.obj)).hom)) ≫
        E_Mw.mapDerivedCategoryFactors.hom.app
          (((Lw).mapHomologicalComplex upZ).obj ((lim.mapHomologicalComplex upZ).obj K.obj)) ≫
        (qLower b).mapDerivedCategoryFactors.inv.app
          ((E_M.mapHomologicalComplex upZ).obj ((lim.mapHomologicalComplex upZ).obj K.obj)) ≫
        (qLower b).mapDerivedCategory.map
          (Q.map (limEvalIso K.obj i).hom ≫
            DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki)) =
      E_Mw.mapDerivedCategory.map ((Lw).mapDerivedCategory.map (P.computedLimit c).inv) ≫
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
      E_Mw.mapDerivedCategory.map ((Lw).mapDerivedCategory.map (P.computedLimit c).inv) ≫
        (evalLowerIso c i).hom.app (Q.obj ((lim.mapHomologicalComplex upZ).obj K.obj)) ≫
        (qLower b).mapDerivedCategory.map (E_M.mapDerivedCategoryFactors.hom.app
          ((lim.mapHomologicalComplex upZ).obj K.obj)) ≫
        (qLower b).mapDerivedCategory.map
          (Q.map (limEvalIso K.obj i).hom ≫
            DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := M)).rightDerivedFunctorPlusUnit.app Ki)) =
      (evalLowerIso c i).hom.app ((positive (I ⥤ M)).obj (P.alternatingAll c)) ≫
        (qLower b).mapDerivedCategory.map (E_M.mapDerivedCategory.map (P.computedLimit c).inv) ≫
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
        (qLower b).mapDerivedCategory.map (E_M.mapDerivedCategory.map (P.computedLimit c).inv) ≫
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

end Frames

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
