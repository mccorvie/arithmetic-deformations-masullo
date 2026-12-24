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


variable {I J : Type} [PartialOrder I] [PartialOrder J]

private def normMap (P : System I) :
    collectQ.obj (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙
      qLiftChains W) ⟶ ((Lw).mapHomologicalComplex upZ).obj ((P.alternatingAll c).extend emb) :=
  collectQ.map (P.toExtendedExposed c) ≫
    (collectExtendIso (((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c))).inv ≫
    ((Lw).mapExtendIso (P.alternatingAll c) emb).inv

private theorem normMap_fac (P : System I) :
    (P.normalizedAlternatingExposed c).hom =
      Q.map (normMap c P) ≫ ((Lw).mapDerivedCategoryFactors.app
        ((P.alternatingAll c).extend emb)).inv := by
  rw [P.normalizedAlternatingExposed_hom, normMap, Q.map_comp, Q.map_comp, Category.assoc,
    Category.assoc]

private theorem normMap_component (P : System I) (i : I) (n : ℕ) :
    ((normMap c P).f ((emb).f n)).app i ≫
        (qLower b).map (((P.alternatingAll c).extendXIso emb (i := n) rfl).hom.app i) =
      (U₁).map ((((Hab.PeriodNormalization.moduleNormalization W).obj
        ((P.nerveModules c).obj i)).extendXIso emb (i := n) rfl).hom) ≫
        (U₁).map ((System.normalizedInclusion ((P.nerveModules c).obj i)).f n) := by
  refine (Category.assoc (((P.toExtendedExposed c).app i).f ((emb).f n)) _ _).trans ?_
  refine (congrArg (_ ≫ ·) (lower_extend_component (qLower b) (P.alternatingAll c) i n)).trans ?_
  erw [P.toExtendedExposed_app, comp_f, Category.assoc, extendMap_f_comp_extendXIso,
    ← Category.assoc, Functor.mapExtendIso_hom_f_comp_extendXIso, P.toAlternatingExposed_app_f]
  rfl

local notation "PW" => Functor.obj (Functor.whiskeringLeft J I Mw)
local notation "PM" => Functor.obj (Functor.whiskeringLeft J I M)

private theorem normMap_pre (w : J ⥤ I) (P : System I) :
    ((PW w).mapHomologicalComplex upZ).map (normMap c P) ≫
      ((Lw).mapHomologicalComplex upZ).map
        (extendPreMap w (changeAltRead (PM w) (P.raisedNerves c)).hom) =
      normMap c (P.reindex w) := by
  ext m : 1
  by_cases hm : ∃ n, (emb).f n = m
  · obtain ⟨n, rfl⟩ := hm
    apply NatTrans.ext
    funext j
    let e := ((P.reindex w).alternatingAll c).extendXIso emb (i := n) rfl
    apply (cancel_mono ((qLower b).map (e.hom.app j))).mp
    have h := extendPreMap_f w (changeAltRead (PM w) (P.raisedNerves c)).hom n
    erw [changeAltRead, genericChangeAlt_hom_f, Category.comp_id] at h
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (((qLower b).map_comp _ _).symm.trans
      (congrArg (qLower b).map (NatTrans.congr_app h j)))).trans ?_
    exact (normMap_component c P (w.obj j) n).trans (normMap_component c (P.reindex w) j n).symm
  · exact ((Functor.obj (Functor.whiskeringRight J M Mw) (qLower b)).map_isZero
      (isZero_extend_X ((P.reindex w).alternatingAll c) emb m
        (fun k hk => hm ⟨k, hk⟩))).eq_of_tgt _ _

private def siteTransport (w : J ⥤ I) (P : System I) :
    (PW w).mapDerivedCategory.obj
      ((Lw).mapDerivedCategory.obj ((positive (I ⥤ M)).obj (P.alternatingAll c))) ⟶
    (Lw).mapDerivedCategory.obj ((positive (J ⥤ M)).obj ((P.reindex w).alternatingAll c)) :=
  (whiskerRightPreIso w (qLower b)).hom.app ((positive (I ⥤ M)).obj (P.alternatingAll c)) ≫
    (Lw).mapDerivedCategory.map
      ((genericChangePos (PM w) (P.alternatingAll c)).hom ≫
        (positive (J ⥤ M)).map (changeAltRead (PM w) (P.raisedNerves c)).hom)

private theorem norm_pre (w : J ⥤ I) (P : System I) :
    (PW w).mapDerivedCategory.map (P.normalizedAlternatingExposed c).hom ≫
      siteTransport c w P =
    (PW w).mapDerivedCategoryFactors.hom.app
        (collectQ.obj (P.nerveModules c ⋙
          Hab.PeriodNormalization.moduleNormalization W ⋙ qLiftChains W)) ≫
      ((P.reindex w).normalizedAlternatingExposed c).hom := by
  rw [normMap_fac, normMap_fac]
  have h := lower_pre_chain w (qLower b) (normMap c P) (normMap c (P.reindex w))
    (extendPreMap w (changeAltRead (PM w) (P.raisedNerves c)).hom) (normMap_pre c w P)
  unfold siteTransport
  erw [genericChangePos, Iso.trans_hom, Category.assoc]
  unfold extendPreMap at h
  erw [Q.map_comp _ (extendMap _ emb)] at h
  exact h

private def raw (P : System I) :
    collectQ.obj (P.rings ⋙ qComplex b) ⟶
      (lim.mapHomologicalComplex upZ).obj (P.restrictedAll c).obj :=
  collectQ.map (Functor.whiskerRight (P.restrictMap c) (CochainComplex.Plus.ι M)) ≫
    (P.limRestrictedIso c).inv

private theorem raw_eval (P : System I) (n : ℤ) (i : I) :
    ((raw c P).f n).app i ≫
      (limitObjIsoLimitCompEvaluation ((P.restrictedAll c).obj.X n) i).hom =
    ((P.restrictMap c).app i).hom.f n :=
  (Category.assoc (((P.restrictMap c).app i).hom.f n)
    (limitObjIsoLimitCompEvaluation ((P.restrictedAll c).obj.X n) i).inv
    (limitObjIsoLimitCompEvaluation ((P.restrictedAll c).obj.X n) i).hom).trans
    ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))

local notation "N" => QTest.forget b ⋙ testModules (QBase.P b)
local notation "WR" => Functor.obj (Functor.whiskeringRight Δ₁ (I ⥤ M) (J ⥤ M))


attribute [local instance] System.spreadAdditive

private theorem aug_zero (P : System I) :
    (P.augmentAll c).hom.f 0 = (P.spread c).map ((unit N).hom.f 0) := by
  have h := congrArg (fun g => g.f 0) (P.augmentAll_hom c)
  exact h.trans ((congrArg (· ≫ _) (siteSingleMapInv_f_zero (P.spread c) (AsSmall.down ⋙ N))).trans
    (Category.id_comp _))

private theorem restricted_pre (w : J ⥤ I) (P : System I) :
    (P.reindex w).restrictedAll c = (WR (PM w)).mapCochainComplexPlus.obj (P.restrictedAll c) :=
  rfl

private def inner (P : System I) :
    Q.obj (collectQ.obj (P.rings ⋙ qComplex b)) ⟶
      (positive (I ⥤ M)).obj (P.alternatingAll c) :=
  siteInner (P.augmentAll c) (P.augmentAll_quasiIso c) (raw c P)

private theorem site_inv (P : System I) :
    (P.alternatingSiteExposed c).inv =
      (Lw).mapDerivedCategoryFactors.inv.app (collectQ.obj (P.rings ⋙ qComplex b)) ≫
        (Lw).mapDerivedCategory.map (inner c P) :=
  P.alternatingSiteExposed_inv c

private theorem inner_pre (w : J ⥤ I) (P : System I)
    [(WR (PM w)).PreservesInjectiveObjects] :
    (PM w).mapDerivedCategory.map (inner c P) ≫
        (genericChangePos (PM w) (P.alternatingAll c)).hom ≫
          (positive (J ⥤ M)).map (changeAltRead (PM w) (P.raisedNerves c)).hom =
    (PM w).mapDerivedCategoryFactors.hom.app (collectQ.obj (P.rings ⋙ qComplex b)) ≫
      inner c (P.reindex w) := by
  have : HasCoproducts.{0} M := hasCoproducts_shrink.{0, 1}
  have : AB4OfSize.{0} M := AB4OfSize_shrink.{0, 1} M
  refine siteInner_pre_of_components w (B := M) (K := P.restrictedAll c) (T := P.injectiveAll c)
    (P.augmentAll c) (P.augmentAll_quasiIso c) (raw c P)
    (K' := (P.reindex w).restrictedAll c) (restricted_pre c w P)
    ((P.reindex w).augmentAll c) ((P.reindex w).augmentAll_quasiIso c) (raw c (P.reindex w))
    ?_ ?_ (P.injectiveAll_injective c) (P.resolveAll c) (P.resolveAll_quasiIso c)
    (P.derivedAll c) (P.derivedAll_hom_fac c)
  · intro n j
    exact (heq_of_eq (raw_eval c P n (w.obj j))).trans
      (heq_of_eq (raw_eval c (P.reindex w) n j).symm)
  · exact (heq_of_eq (congrArg (WR (PM w)).map (aug_zero c P))).trans
      (heq_of_eq (aug_zero c (P.reindex w)).symm)

private theorem site_pre (w : J ⥤ I) (P : System I)
    [(WR (PM w)).PreservesInjectiveObjects] :
    (PW w).mapDerivedCategory.map (P.alternatingSiteExposed c).inv ≫ siteTransport c w P =
      (PW w).mapDerivedCategoryFactors.hom.app (collectQ.obj (P.rings ⋙ qLowerComplex b)) ≫
        ((P.reindex w).alternatingSiteExposed c).inv := by
  rw [site_inv, site_inv]
  exact lower_pre_derived w (qLower b) (inner c P) (inner c (P.reindex w)) _
    (inner_pre c w P)

private theorem canonical_pre (w : J ⥤ I) (P : System I)
    [(WR (PM w)).PreservesInjectiveObjects] : CanonicalPeriodSiteReindex c w P := by
  unfold CanonicalPeriodSiteReindex
  rw [P.canonicalPeriodSiteIso_hom, (P.reindex w).canonicalPeriodSiteIso_hom]
  exact paste_site (PW w).mapDerivedCategory _ _ (P.alternatingSiteExposed c) _ _
    ((P.reindex w).alternatingSiteExposed c)
    (P.periodExactRealizationIso_reindex c w) (norm_pre c w P) (site_pre c w P)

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

end SiteReindexDefs
end PeriodLabels
end Masullo.Foundations.PrismaticSite
