module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Fill

/-!
# The two structural maps on the geometric algebra

Paper: Complete I.3.5.3.1, pp. 102–103. The descent of the augmented
Čech map gives a common algebra model of the two extensions after
completion. Its two markings are specified by the structural maps.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits Masullo.ADII Masullo.ADII.Scholze
open Masullo.ADII.Affine Hab Hab.TaylorNatural Hab.PeriodNormalization Hab.TaylorBaseChange
open ToricNerve RelativeTotal CochainComplex.DerivedExtensionScalars DerivedCompletion
open scoped Simplicial TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "J" => ![(p.val : W), xi p.val c.C c.ε c.roots]

open BlockEvaluation Principal Principal.Tuple Masullo.Foundations.ChartSite
open Masullo.Complete.EInfinity Masullo.ADII.Higher Masullo.ADIV.PrimeComparison
attribute [local instance] blockEvalNonunit blockEvalComplete SplitEnvelope.frameEnvelopes

local notation "RW" => CommRingCat.of (Ainf c)

local notation "L" => Functor.mapDerivedCategory (ModuleCat.uliftFunctor W : (ModuleCat W : Type 1) ⥤ (ModuleCat W : Type 2))

open SSet SSet.HomotopyCategory OperatorSingleton OperatorDescent.Strings AlgebraRoof.Family
local notation "D₀" => TotalLoc.derivedAlgebras RW
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "T" => (ULiftHom.down ⋙ taylorOverPeriod c)
local notation "readM" => Marked.readModules c

local notation "H" => (ULiftHom.down ⋙ habiroOverPeriod c)
local notation "α" => Functor.whiskerLeft ULiftHom.down (Iso.hom (firstComparison c))

theorem OnUnit.completes {Z : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    {y : T ≅ read Z ⋙ readM} {u : Edge pt(ordinarySmooth c) pt(Z)}
    (h : OnUnit c y u) : Completes J u := by
  intro i
  have w : Presents J (((flatSmall c).hom ≫ CechLimit.Rows.readOver u).app i) := by
    refine presents_up J (y.app i) ?_
    have hw : unitOver c ≫ y.hom =
        Functor.whiskerRight ((flatSmall c).hom ≫ CechLimit.Rows.readOver u) (L) :=
      (Eq.symm h).trans (Functor.whiskerRight_comp (flatSmall c).hom (CechLimit.Rows.readOver u) (L)).symm
    exact NatTrans.congr_app hw i
  exact w.change ((flatSmall c).symm.app i) (Iso.refl _) (by
    erw [Iso.refl_hom, Category.comp_id, NatTrans.comp_app,
      Iso.app_hom, Iso.symm_hom, Iso.inv_hom_id_app_assoc]
    rfl)

theorem common_markings
    {U V Z : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    (x : H ≅ read U ⋙ readM) (y : T ≅ read V ⋙ readM)
    (i : Edge pt(U) pt(V)) (l : Edge pt(Z) pt(U)) (k : Edge pt(Z) pt(V))
    (a : Edge pt(ordinarySmooth c) pt(V)) (u : Edge pt(ordinarySmooth c) pt(Z))
    (hl : l.IsEquivalence) (hk : k.IsEquivalence)
    (hw : homMk l ≫ homMk i = homMk k) (hu : homMk u ≫ homMk k = homMk a)
    (ha : OnUnit c y a) (hx : x.hom ≫ periodModules c i = α ≫ y.hom) :
    ∃ (x₀ : H ≅ read Z ⋙ readM) (y₀ : T ≅ read Z ⋙ readM),
      OnHabiro c x₀ u ∧ OnUnit c y₀ u ∧
      x₀.hom ≫ periodModules c l = x.hom ∧ y₀.hom ≫ periodModules c k = y.hom ∧
      x₀.hom = α ≫ y₀.hom := by
  have := periodModules_iso c k hk
  have := periodModules_iso c l hl
  let x₀ := x ≪≫ (asIso (periodModules c l)).symm
  let y₀ := y ≪≫ (asIso (periodModules c k)).symm
  have ex : x₀.hom ≫ periodModules c l = x.hom := by
    erw [Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have ey : y₀.hom ≫ periodModules c k = y.hom := by
    erw [Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have ek : x₀.hom ≫ periodModules c k = α ≫ y.hom := by
    erw [← period_triangle c l i k hw, ← Category.assoc, ex, hx]
  refine ⟨x₀, y₀, habiro_mark c x₀ y k hk a u ha hu ek, ?_, ex, ey, ?_⟩
  · unfold OnUnit
    apply (cancel_mono (periodModules c k)).mp
    erw [Category.assoc, period_triangle c u k a hu, Category.assoc, ey]
    exact ha
  · apply (cancel_mono (periodModules c k)).mp
    erw [ek, Category.assoc, ey]
    rfl

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
