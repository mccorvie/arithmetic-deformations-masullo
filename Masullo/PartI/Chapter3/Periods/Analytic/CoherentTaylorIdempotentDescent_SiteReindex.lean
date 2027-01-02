module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentTaylorIdempotentDescent_Reindex
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentTaylorIdempotentDescent_SitePre
import Masullo.PartI.Chapter3.Periods.Analytic.CoherentTaylorIdempotentDescent_SiteReindex_Imports

/-!
# Reindexing the canonical coherent period site comparison

Paper: Complete, Theorem I.3.5.3.2, pp. 103–104, with BS Remark 16.16.
The normalized inclusion and the inverse site comparison have a common target,
the alternating cochains. The first comparison is computed degree by degree.
For the second we transport a single injective replacement along each of
the two inclusions in the arrow poset.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Limits DerivedCategory HomologicalComplex AlgebraicTopology
open Masullo.ADII Masullo.ADII.Scholze ToricNerve
open Masullo.Complete.BettiLattices FiniteAffines
open Masullo.Foundations.ChartSite ChartSite.NormalizedLimit PointResolution
open Masullo.Foundations.PrismaticSite.CoherentLimit
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard


private theorem paste_site {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {A₀ A₁ A₂ A₃ : C} {B₀ B₁ B₂ B₃ : D}
    (p : A₀ ⟶ A₁) (q : A₁ ⟶ A₂) (r : A₂ ≅ A₃)
    (s : B₀ ⟶ B₁) (t : B₁ ⟶ B₂) (v : B₂ ≅ B₃)
    {a : F.obj A₀ ⟶ B₀} {b : F.obj A₁ ⟶ B₁} {d : F.obj A₂ ⟶ B₂} {e : F.obj A₃ ⟶ B₃}
    (h₁ : F.map p ≫ b = a ≫ s)
    (h₂ : F.map q ≫ d = b ≫ t)
    (h₃ : F.map r.inv ≫ d = e ≫ v.inv) :
    F.map (p ≫ q ≫ r.hom) ≫ e = a ≫ s ≫ t ≫ v.hom := by
  have hr : F.map r.hom ≫ e = d ≫ v.hom := by
    apply (cancel_mono v.inv).mp
    rw [Category.assoc, ← h₃, ← F.map_comp_assoc, Iso.hom_inv_id, F.map_id, Category.id_comp,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, hr,
    ← Category.assoc (F.map q), h₂, Category.assoc, ← Category.assoc (F.map p), h₁, Category.assoc]

namespace PeriodLabels

section SiteReindexDefs

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic chosenSmallEnvelopes

local notation "b" => QBase.period c
local notation "W" => QBase.ring (QBase.period c)
local notation "Mw" => (ModuleCat W : Type 2)
local notation "M" => (ModuleCat (ULift W : Type 1) : Type 2)
local notation "Lw" => CategoryTheory.Functor.obj (Functor.whiskeringRight _ M Mw) (qLower b)
local notation "U₁" => (ModuleCat.uliftFunctor W : (ModuleCat W : Type 1) ⥤ (ModuleCat W : Type 2))
local notation "Δ₁" => (AsSmall SimplexCategory : Type 1)
local notation "upN" => ComplexShape.up ℕ
local notation "upZ" => ComplexShape.up ℤ
local notation "emb" => ComplexShape.embeddingUpNat

attribute [local instance] idempTestNonunit idempTestComplete idempLimAdditive idempLimAllAdditive
  idempLowerAllLimits idempLowerAllColimits idempEnoughAllInst


/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; BS Remark 16.16.
The reindexing commutation square for `P.canonicalPeriodSiteIso c` along a monotone functor
`u : J ⥤ I` between posets. -/
@[expose] def CanonicalPeriodSiteReindex {J I : Type} [PartialOrder J] [PartialOrder I]
    (u : J ⥤ I) (P : System I) : Prop :=
  ((Functor.whiskeringLeft J I Mw).obj u).mapDerivedCategory.map
      (P.canonicalPeriodSiteIso c).hom ≫
    ((Functor.whiskeringLeft J I Mw).obj u).mapDerivedCategoryFactors.hom.app
      (collectQ.obj (P.rings ⋙ qLowerComplex b)) =
  ((Functor.whiskeringLeft J I Mw).obj u).mapDerivedCategoryFactors.hom.app
      (collectQ.obj (P.normalized c ⋙ qLiftChains W)) ≫
    ((P.reindex u).canonicalPeriodSiteIso c).hom

/-- The limit-evaluation isomorphism for `P.restrictedAll c`, matching the private
`limRestrictedE` in `CoherentPeriodLabelsIdempotent`. -/
private def System.limRestrictedIso {I : Type} [PartialOrder I] (P : System I) :
    (lim.mapHomologicalComplex upZ).obj (P.restrictedAll c).obj ≅
      collectQ.obj (P.restricted c ⋙ lim.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι M) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => NatIso.ofComponents
      (fun i => limitObjIsoLimitCompEvaluation ((P.restrictedAll c).obj.X n) i)
      (fun f => limit_map_limitObjIsoLimitCompEvaluation_hom ((P.restrictedAll c).obj.X n) f))
    (fun n m _ => NatTrans.ext (funext fun i =>
      (limit_eval_natural ((P.restrictedAll c).obj.d n m) i).symm))


/-- Unconditional reindexing commutation for `System.periodExactRealizationIso`. -/
theorem System.periodExactRealizationIso_reindex {J I : Type} [PartialOrder J] [PartialOrder I]
    (u : J ⥤ I) (P : System I) :
    ((Functor.whiskeringLeft J I Mw).obj u).mapDerivedCategory.map
        (P.periodExactRealizationIso c).hom ≫
      ((Functor.whiskeringLeft J I Mw).obj u).mapDerivedCategoryFactors.hom.app
        (collectQ.obj (P.nerveModules c ⋙
          Hab.PeriodNormalization.moduleNormalization W ⋙ qLiftChains W)) =
    ((Functor.whiskeringLeft J I Mw).obj u).mapDerivedCategoryFactors.hom.app
        (collectQ.obj (P.normalized c ⋙ qLiftChains W)) ≫
      ((P.reindex u).periodExactRealizationIso c).hom := by
  let PW := (Functor.whiskeringLeft J I Mw).obj u
  exact PW.mapDerivedCategoryFactors.hom.naturality
    (collectQ.map (Functor.whiskerRight (P.normalizedExactIso c).hom (qLiftChains W)))


end SiteReindexDefs

section SiteReindexPeriod

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
  {I J : Type} [PartialOrder I] [PartialOrder J]

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "b" => QBase.period c
local notation "W" => QBase.ring (QBase.period c)
local notation "Mw" => (ModuleCat W : Type 2)
local notation "M" => (ModuleCat (ULift W : Type 1) : Type 2)
local notation "U₁" => (ModuleCat.uliftFunctor W : (ModuleCat W : Type 1) ⥤ (ModuleCat W : Type 2))
local notation "Δ₁" => (AsSmall SimplexCategory : Type 1)
local notation "upN" => ComplexShape.up ℕ
local notation "upZ" => ComplexShape.up ℤ
local notation "emb" => ComplexShape.embeddingUpNat
local notation "PW" => Functor.obj (Functor.whiskeringLeft J I Mw)
local notation "PM" => Functor.obj (Functor.whiskeringLeft J I M)
local notation "N" => QTest.forget b ⋙ testModules (QBase.P b)
local notation "WR" => Functor.obj (Functor.whiskeringRight Δ₁ (I ⥤ M) (J ⥤ M))

local instance reindexPeriodNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance reindexPeriodComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic
local instance reindexLimAllAdditive {K : Type} [PartialOrder K] :
    (lim : (Δ₁ ⥤ K ⥤ M) ⥤ (K ⥤ M)).Additive :=
  preservesFiniteLimits_le_additiveFunctor _ _ _ inferInstance
local instance reindexLowerAllLimits {K : Type} [PartialOrder K] :
    PreservesFiniteLimits ((Functor.whiskeringRight K M Mw).obj (qLower b)) :=
  ⟨fun _ _ _ => inferInstance⟩
local instance reindexLowerAllColimits {K : Type} [PartialOrder K] :
    PreservesFiniteColimits ((Functor.whiskeringRight K M Mw).obj (qLower b)) :=
  ⟨fun _ _ _ => inferInstance⟩

private theorem reindexEnoughAll {K : Type} [PartialOrder K] : EnoughInjectives (Δ₁ ⥤ K ⥤ M) := by
  let e := (AsSmall.equiv : K ≌ AsSmall.{1} K).congrLeft (E := M)
  exact EnoughInjectives.of_equivalence ((e.congrRight (E := Δ₁)).trans
    (Functor.currying : _ ≌ (Δ₁ × AsSmall.{1} K ⥤ M))).functor

local instance reindexEnoughAllInst {K : Type} [PartialOrder K] :
    EnoughInjectives (Δ₁ ⥤ K ⥤ M) := reindexEnoughAll c

local instance reindexEnvelopedSpreadAdditive {K : Type} [PartialOrder K] (E : EnvelopedSystem c K) :
    (E.spread c).Additive where
  map_add := by intros; rfl

private def EnvelopedSystem.reindex (E : EnvelopedSystem c I) (w : J ⥤ I) :
    EnvelopedSystem c J where
  sys := E.sys.reindex w
  env j := E.env (w.obj j)

private theorem periodExact_reindex (w : J ⥤ I) (E : EnvelopedSystem c I) :
    (PW w).mapDerivedCategory.map (E.periodExactRealizationIso c).hom ≫
      (PW w).mapDerivedCategoryFactors.hom.app
        (collectQ.obj (E.nerveModules c ⋙
          Hab.PeriodNormalization.moduleNormalization W ⋙ qLiftChains W)) =
    (PW w).mapDerivedCategoryFactors.hom.app
        (collectQ.obj (E.sys.normalized c ⋙ qLiftChains W)) ≫
      ((E.reindex c w).periodExactRealizationIso c).hom :=
  (PW w).mapDerivedCategoryFactors.hom.naturality
    (collectQ.map (Functor.whiskerRight (E.normalizedExactIso c).hom (qLiftChains W)))

private def pNormMap {K : Type} [PartialOrder K] (E : EnvelopedSystem c K) :
    collectQ.obj (E.nerveModules c ⋙
      Hab.PeriodNormalization.moduleNormalization W ⋙ qLiftChains W) ⟶
    (((Functor.whiskeringRight K M Mw).obj (qLower b)).mapHomologicalComplex upZ).obj
      ((E.alternatingAll c).extend emb) :=
  collectQ.map (E.toExtended c) ≫
    (collectExtendIso ((((Functor.whiskeringRight K M Mw).obj (qLower b)).mapHomologicalComplex upN).obj
      (E.alternatingAll c))).inv ≫
    (((Functor.whiskeringRight K M Mw).obj (qLower b)).mapExtendIso
      (E.alternatingAll c) emb).inv

private theorem pNormMap_fac {K : Type} [PartialOrder K] (E : EnvelopedSystem c K) :
    (E.normalizedAlternating c).hom =
      Q.map (pNormMap c E) ≫
        (((Functor.whiskeringRight K M Mw).obj (qLower b)).mapDerivedCategoryFactors.app
          ((E.alternatingAll c).extend emb)).inv := by
  rw [E.normalizedAlternating_hom c, pNormMap, Q.map_comp,
    Q.map_comp, Category.assoc, Category.assoc]

private theorem pNormMap_component {K : Type} [PartialOrder K] (E : EnvelopedSystem c K)
    (i : K) (n : ℕ) :
    ((pNormMap c E).f ((emb).f n)).app i ≫
        (qLower b).map (((E.alternatingAll c).extendXIso emb (i := n) rfl).hom.app i) =
      (U₁).map ((((Hab.PeriodNormalization.moduleNormalization W).obj
        ((E.nerveModules c).obj i)).extendXIso emb (i := n) rfl).hom) ≫
        (U₁).map ((viaInclusion ((E.nerveModules c).obj i)).f n) := by
  refine (Category.assoc (((E.toExtended c).app i).f ((emb).f n)) _ _).trans ?_
  refine (congrArg (_ ≫ ·) (lower_extend_component (qLower b)
    (E.alternatingAll c) i n)).trans ?_
  erw [E.toExtended_app c i, comp_f, Category.assoc,
    extendMap_f_comp_extendXIso, ← Category.assoc, Functor.mapExtendIso_hom_f_comp_extendXIso,
    E.toAlternating_app_f c i n]
  rfl

private theorem pNormMap_pre (w : J ⥤ I) (E : EnvelopedSystem c I) :
    ((PW w).mapHomologicalComplex upZ).map (pNormMap c E) ≫
      (((Functor.whiskeringRight J M Mw).obj (qLower b)).mapHomologicalComplex upZ).map
        (extendPreMap w (changeAltRead (PM w) (E.raisedNerves c)).hom) =
      pNormMap c (E.reindex c w) := by
  ext m : 1
  by_cases hm : ∃ n, (emb).f n = m
  · obtain ⟨n, rfl⟩ := hm
    apply NatTrans.ext
    funext j
    let e := ((E.reindex c w).alternatingAll c).extendXIso emb (i := n) rfl
    apply (cancel_mono ((qLower b).map (e.hom.app j))).mp
    have h := extendPreMap_f w (changeAltRead (PM w) (E.raisedNerves c)).hom n
    erw [changeAltRead, genericChangeAlt_hom_f, Category.comp_id] at h
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (((qLower b).map_comp _ _).symm.trans
      (congrArg (qLower b).map (NatTrans.congr_app h j)))).trans ?_
    exact (pNormMap_component c E (w.obj j) n).trans (pNormMap_component c (E.reindex c w) j n).symm
  · exact (((Functor.whiskeringRight J M Mw).obj (qLower b)).map_isZero
      (isZero_extend_X ((E.reindex c w).alternatingAll c) emb m
        (fun k hk => hm ⟨k, hk⟩))).eq_of_tgt _ _

private def pSiteTransport (w : J ⥤ I) (E : EnvelopedSystem c I) :
    (PW w).mapDerivedCategory.obj
      (((Functor.whiskeringRight I M Mw).obj (qLower b)).mapDerivedCategory.obj
        ((positive (I ⥤ M)).obj (E.alternatingAll c))) ⟶
    ((Functor.whiskeringRight J M Mw).obj (qLower b)).mapDerivedCategory.obj
      ((positive (J ⥤ M)).obj ((E.reindex c w).alternatingAll c)) :=
  (whiskerRightPreIso w (qLower b)).hom.app
      ((positive (I ⥤ M)).obj (E.alternatingAll c)) ≫
    ((Functor.whiskeringRight J M Mw).obj (qLower b)).mapDerivedCategory.map
      ((genericChangePos (PM w) (E.alternatingAll c)).hom ≫
        (positive (J ⥤ M)).map (changeAltRead (PM w) (E.raisedNerves c)).hom)

private theorem pNorm_pre (w : J ⥤ I) (E : EnvelopedSystem c I) :
    (PW w).mapDerivedCategory.map (E.normalizedAlternating c).hom ≫
      pSiteTransport c w E =
    (PW w).mapDerivedCategoryFactors.hom.app
        (collectQ.obj (E.nerveModules c ⋙
          Hab.PeriodNormalization.moduleNormalization W ⋙ qLiftChains W)) ≫
      ((E.reindex c w).normalizedAlternating c).hom := by
  rw [pNormMap_fac, pNormMap_fac]
  have h := lower_pre_chain w (qLower b) (pNormMap c E) (pNormMap c (E.reindex c w))
    (extendPreMap w (changeAltRead (PM w) (E.raisedNerves c)).hom)
    (pNormMap_pre c w E)
  unfold pSiteTransport
  erw [genericChangePos, Iso.trans_hom, Category.assoc]
  unfold extendPreMap at h
  erw [Q.map_comp _ (extendMap _ emb)] at h
  exact h

private def pLimRestrictedIso {K : Type} [PartialOrder K] (E : EnvelopedSystem c K) :
    (lim.mapHomologicalComplex upZ).obj (E.restrictedAll c).obj ≅
      collectQ.obj (E.restricted c ⋙ lim.mapCochainComplexPlus ⋙
        CochainComplex.Plus.ι M) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => NatIso.ofComponents
      (fun i => limitObjIsoLimitCompEvaluation ((E.restrictedAll c).obj.X n) i)
      (fun f => limit_map_limitObjIsoLimitCompEvaluation_hom
        ((E.restrictedAll c).obj.X n) f))
    (fun n m _ => NatTrans.ext (funext fun i =>
      (limit_eval_natural ((E.restrictedAll c).obj.d n m) i).symm))

private def pRaw {K : Type} [PartialOrder K] (E : EnvelopedSystem c K) :
    collectQ.obj (E.sys.rings ⋙ qComplex b) ⟶
      (lim.mapHomologicalComplex upZ).obj (E.restrictedAll c).obj :=
  collectQ.map (Functor.whiskerRight (E.restrictMap c)
      (CochainComplex.Plus.ι M)) ≫
    (pLimRestrictedIso c E).inv

private theorem pRaw_eval {K : Type} [PartialOrder K] (E : EnvelopedSystem c K) (n : ℤ) (i : K) :
    ((pRaw c E).f n).app i ≫
      (limitObjIsoLimitCompEvaluation ((E.restrictedAll c).obj.X n) i).hom =
    ((E.restrictMap c).app i).hom.f n :=
  (Category.assoc (((E.restrictMap c).app i).hom.f n)
    (limitObjIsoLimitCompEvaluation ((E.restrictedAll c).obj.X n) i).inv
    (limitObjIsoLimitCompEvaluation ((E.restrictedAll c).obj.X n) i).hom).trans
    ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))

private theorem pAug_zero {K : Type} [PartialOrder K] (E : EnvelopedSystem c K) :
    (E.augmentAll c).hom.f 0 =
      (E.spread c).map ((unit N).hom.f 0) := by
  have h := congrArg (fun g => g.f 0) (E.augmentAll_hom c)
  exact h.trans ((congrArg (· ≫ _)
    (siteSingleMapInv_f_zero (E.spread c) (AsSmall.down ⋙ N))).trans
    (Category.id_comp _))

private theorem pRestricted_pre (w : J ⥤ I) (E : EnvelopedSystem c I) :
    (E.reindex c w).restrictedAll c =
      (WR (PM w)).mapCochainComplexPlus.obj (E.restrictedAll c) :=
  rfl

private def pInner {K : Type} [PartialOrder K] (E : EnvelopedSystem c K) :
    Q.obj (collectQ.obj (E.sys.rings ⋙ qComplex b)) ⟶
      (positive (K ⥤ M)).obj (E.alternatingAll c) :=
  siteInner (E.augmentAll c) (E.augmentAll_quasiIso c) (pRaw c E)

private theorem pSite_inv {K : Type} [PartialOrder K] (E : EnvelopedSystem c K) :
    (E.alternatingSite c).inv =
      ((Functor.whiskeringRight K M Mw).obj (qLower b)).mapDerivedCategoryFactors.inv.app
          (collectQ.obj (E.sys.rings ⋙ qComplex b)) ≫
        ((Functor.whiskeringRight K M Mw).obj (qLower b)).mapDerivedCategory.map (pInner c E) :=
  (E.alternatingSite_inv c).trans (E.siteToAlternating_eq c)

private theorem pExistsReplacement (E : EnvelopedSystem c I) :
    Nonempty (E.restrictedAll c).obj.InjectiveResolution := by
  have : (E.restrictedAll c).obj.IsStrictlyGE 0 :=
    (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn => (E.spread c).map_isZero
      ((CochainComplex.isStrictlyGE_iff _ _).mp (model_nonnegative N) n hn)
  obtain ⟨R, -, -⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE 0
    (E.restrictedAll c).obj
  exact ⟨R⟩

private def pReplacementAll (E : EnvelopedSystem c I) :
    (E.restrictedAll c).obj.InjectiveResolution :=
  (pExistsReplacement c E).some

private def pInjectiveAll (E : EnvelopedSystem c I) : CochainComplex.Plus (Δ₁ ⥤ I ⥤ M) :=
  ⟨(pReplacementAll c E).cocomplex, (pReplacementAll c E).boundedBelow⟩

private def pResolveAll (E : EnvelopedSystem c I) :
    E.restrictedAll c ⟶ pInjectiveAll c E :=
  ObjectProperty.homMk (pReplacementAll c E).ι

private theorem pInjectiveAll_injective (E : EnvelopedSystem c I) (n : ℤ) :
    Injective ((pInjectiveAll c E).obj.X n) :=
  (pReplacementAll c E).injective n

private theorem pResolveAll_quasiIso (E : EnvelopedSystem c I) : QuasiIso (pResolveAll c E).hom :=
  (pReplacementAll c E).quasiIso

private def pDerivedAll (E : EnvelopedSystem c I) :
    Q.obj ((lim.mapHomologicalComplex upZ).obj (pInjectiveAll c E).obj) ≅
      (positive (I ⥤ M)).obj ((alternatingCofaceMapComplex (I ⥤ M)).obj
        ((genericReadΔ (I ⥤ M)).obj (E.raisedNerves c))) := by
  haveI := unit_isIso_of_injective (lim (J := Δ₁) (C := I ⥤ M)) (pInjectiveAll c E)
    (pInjectiveAll_injective c E)
  haveI : IsIso (DerivedCategory.Plus.Q.map (pResolveAll c E)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ (pResolveAll_quasiIso c E)
  haveI : IsIso (DerivedCategory.Plus.Q.map (E.augmentAll c)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) _
      (E.augmentAll_quasiIso c)
  exact asIso (DerivedCategory.Plus.ι.map
      ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlusUnit.app (pInjectiveAll c E))) ≪≫
    (DerivedCategory.Plus.ι.mapIso ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.mapIso
      (asIso (DerivedCategory.Plus.Q.map (pResolveAll c E))))).symm ≪≫
    (DerivedCategory.Plus.ι.mapIso ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.mapIso
      (asIso (DerivedCategory.Plus.Q.map (E.augmentAll c))))).symm ≪≫
    (genericCompare (E.raisedNerves c)).symm

private theorem pDerivedAll_hom_fac (E : EnvelopedSystem c I) :
    (pDerivedAll c E).hom ≫ (genericCompare (E.raisedNerves c)).hom ≫
      DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (E.augmentAll c ≫ pResolveAll c E))) =
    DerivedCategory.Plus.ι.map
      ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlusUnit.app (pInjectiveAll c E)) := by
  have := unit_isIso_of_injective (lim (J := Δ₁) (C := I ⥤ M)) (pInjectiveAll c E)
    (pInjectiveAll_injective c E)
  have : IsIso (DerivedCategory.Plus.Q.map (pResolveAll c E)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ (pResolveAll_quasiIso c E)
  have : IsIso (DerivedCategory.Plus.Q.map (E.augmentAll c)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) _
      (E.augmentAll_quasiIso c)
  have h : (pDerivedAll c E).hom = DerivedCategory.Plus.ι.map
        ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlusUnit.app (pInjectiveAll c E)) ≫
      DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.map
        (inv (DerivedCategory.Plus.Q.map (pResolveAll c E)))) ≫
      DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.map
        (inv (DerivedCategory.Plus.Q.map (E.augmentAll c)))) ≫
      (genericCompare (E.raisedNerves c)).inv := by
    rfl
  have k : (lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.map
        (inv (DerivedCategory.Plus.Q.map (pResolveAll c E))) ≫
      (lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.map
        (inv (DerivedCategory.Plus.Q.map (E.augmentAll c))) ≫
      (lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (E.augmentAll c ≫ pResolveAll c E)) =
      𝟙 _ := by
    rw [← Functor.map_comp, ← Functor.map_comp, Functor.map_comp DerivedCategory.Plus.Q,
      IsIso.inv_hom_id_assoc, IsIso.inv_hom_id, CategoryTheory.Functor.map_id]
  rw [h]
  erw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, k, Category.comp_id]

private theorem pInner_pre (w : J ⥤ I) (E : EnvelopedSystem c I)
    [(WR (PM w)).PreservesInjectiveObjects] :
    (PM w).mapDerivedCategory.map (pInner c E) ≫
        (genericChangePos (PM w) (E.alternatingAll c)).hom ≫
          (positive (J ⥤ M)).map (changeAltRead (PM w) (E.raisedNerves c)).hom =
    (PM w).mapDerivedCategoryFactors.hom.app (collectQ.obj (E.sys.rings ⋙ qComplex b)) ≫
      pInner c (E.reindex c w) := by
  have : HasCoproducts.{0} M := hasCoproducts_shrink.{0, 1}
  have : AB4OfSize.{0} M := AB4OfSize_shrink.{0, 1} M
  refine siteInner_pre_of_components w (B := M) (K := E.restrictedAll c)
    (T := pInjectiveAll c E) (E.augmentAll c)
    (E.augmentAll_quasiIso c) (pRaw c E)
    (K' := (E.reindex c w).restrictedAll c) (pRestricted_pre c w E)
    ((E.reindex c w).augmentAll c)
    ((E.reindex c w).augmentAll_quasiIso c) (pRaw c (E.reindex c w))
    ?_ ?_ (pInjectiveAll_injective c E) (pResolveAll c E) (pResolveAll_quasiIso c E)
    (pDerivedAll c E) (pDerivedAll_hom_fac c E)
  · intro n j
    exact (heq_of_eq (pRaw_eval c E n (w.obj j))).trans
      (heq_of_eq (pRaw_eval c (E.reindex c w) n j).symm)
  · exact (heq_of_eq (congrArg (WR (PM w)).map (pAug_zero c E))).trans
      (heq_of_eq (pAug_zero c (E.reindex c w)).symm)

private theorem pSite_pre (w : J ⥤ I) (E : EnvelopedSystem c I)
    [(WR (PM w)).PreservesInjectiveObjects] :
    (PW w).mapDerivedCategory.map (E.alternatingSite c).inv ≫
        pSiteTransport c w E =
      (PW w).mapDerivedCategoryFactors.hom.app (collectQ.obj (E.sys.rings ⋙ qLowerComplex b)) ≫
        ((E.reindex c w).alternatingSite c).inv := by
  rw [pSite_inv, pSite_inv]
  exact lower_pre_derived w (qLower b) (pInner c E) (pInner c (E.reindex c w)) _
    (pInner_pre c w E)

private theorem enveloped_pre (w : J ⥤ I) (E : EnvelopedSystem c I)
    [(WR (PM w)).PreservesInjectiveObjects] :
    (PW w).mapDerivedCategory.map (E.canonicalPeriodSiteIso c).hom ≫
      (PW w).mapDerivedCategoryFactors.hom.app (collectQ.obj (E.sys.rings ⋙ qLowerComplex b)) =
    (PW w).mapDerivedCategoryFactors.hom.app (collectQ.obj (E.sys.normalized c ⋙ qLiftChains W)) ≫
      ((E.reindex c w).canonicalPeriodSiteIso c).hom := by
  rw [E.canonicalPeriodSiteIso_hom c, (E.reindex c w).canonicalPeriodSiteIso_hom c]
  exact paste_site (PW w).mapDerivedCategory _ _ (E.alternatingSite c) _ _
    ((E.reindex c w).alternatingSite c)
    (periodExact_reindex c w E) (pNorm_pre c w E) (pSite_pre c w E)

private theorem canonical_pre (w : J ⥤ I) (P : System I)
    [(WR (PM w)).PreservesInjectiveObjects] : CanonicalPeriodSiteReindex c w P := by
  unfold CanonicalPeriodSiteReindex
  rw [P.canonicalPeriodSiteIso_eq_unconditional c,
    (P.reindex w).canonicalPeriodSiteIso_eq_unconditional c,
    P.canonicalPeriodSiteIso_unconditional_eq_of_envelopes c (P.periodEnveloped c).env,
    (P.reindex w).canonicalPeriodSiteIso_unconditional_eq_of_envelopes c
      ((P.periodEnveloped c).reindex c w).env]
  exact enveloped_pre c w (P.periodEnveloped c)

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104, with BS Remark 16.16.
The canonical comparison commutes with every reindexing of a labelled presentation. -/
theorem System.canonicalPeriodSiteIso_reindex (u : J ⥤ I) (P : System I) :
    CanonicalPeriodSiteReindex c u P := by
  let E := P.reindex (ArrowPoset.projI u)
  have := ArrowPoset.whiskerPreI_preservesInjectiveObjects u Δ₁ M
  have := ArrowPoset.whiskerPreJ_preservesInjectiveObjects u Δ₁ M
  exact pre_reindex_of_arrow_inclusions u (V := Mw)
    (A := collectQ.obj (P.normalized c ⋙ qLiftChains W))
    (B := collectQ.obj (P.rings ⋙ qLowerComplex b))
    (P.canonicalPeriodSiteIso c).hom ((P.reindex u).canonicalPeriodSiteIso c).hom
    (E.canonicalPeriodSiteIso c).hom (canonical_pre c (ArrowPoset.ιI u) E)
      (canonical_pre c (ArrowPoset.ιJ u) E)

end SiteReindexPeriod
end PeriodLabels
end Masullo.Foundations.PrismaticSite
