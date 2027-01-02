module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_AlgebraUnits
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Unique
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_First

/-!
# The ordinary Taylor algebra and recognition on its unit

Paper: Complete I.3.5.3.1, pp. 102–103. The input is the ordinary flat
extension. On smooth rings the completion unit determines any subsequent
map to the prescribed Taylor vertex, without an invertibility hypothesis
on that map.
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
local notation "η" => derivedCompletionUnit W J

open SSet SSet.HomotopyCategory OperatorSingleton OperatorDescent.Strings AlgebraRoof.Family
local notation "D₀" => TotalLoc.derivedAlgebras RW
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "Raw" => (ULiftHom.down ⋙ taylorCochains ⋙ extension c)
local notation "T" => (ULiftHom.down ⋙ taylorOverPeriod c)
local notation "readM" => Marked.readModules c
local notation "Al" => OperatorRealization.algebras RW

/-- Actual flat extension of the absolute algebra in the smooth universe. -/
@[expose] def ordinarySmooth : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj :=
  nerveMap (ULiftHom.down ⋙ ordinary c) ≫ Al

@[expose] def flatMark : (Raw) ⋙ L ≅ read (ordinarySmooth c) ⋙ (readM) :=
  Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft (ULiftHom.down ⋙ Affine.commonFunctor) (ordinaryMark c) ≪≫
      (realizationMark (ULiftHom.down ⋙ ordinary c)).symm) (L)

@[expose] def unitOver : (Raw) ⋙ L ⟶ T :=
  Functor.whiskerRight (Functor.whiskerLeft (Raw) (η)) (L)

theorem unitOver_cancel {Z : (ULiftHom.{1} smoothZ.FullSubcategory) ⥤ DerivedCategory (ModuleCat.{1} (Ainf c))}
    (u : T ≅ Z) (v : T ⟶ Z) (h : unitOver c ≫ u.hom = unitOver c ≫ v) :
    u.hom = v :=
  NatTrans.ext (funext fun i => completion_cancel W J ((Raw).obj i) _ _
    (u.app i).isIso_hom (NatTrans.congr_app h i))

/-- Marking on a completion arrow, specified on the raw algebra. -/
@[expose] def OnUnit {Y : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj} (y : T ≅ read Y ⋙ (readM))
    (e : Edge pt(ordinarySmooth c) pt(Y)) : Prop :=
  (flatMark c).hom ≫ periodModules c e = unitOver c ≫ y.hom

theorem recognize_unit {Y Z : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    (y : T ≅ read Y ⋙ (readM)) (z : T ≅ read Z ⋙ (readM))
    (e : Edge pt(ordinarySmooth c) pt(Y)) (f : Edge pt(Y) pt(Z))
    (g : Edge pt(ordinarySmooth c) pt(Z))
    (he : OnUnit c y e) (hg : OnUnit c z g)
    (v : homMk e ≫ homMk f = homMk g) :
    f.IsEquivalence ∧ y.hom ≫ periodModules c f = z.hom := by
  have := (D₀).property
  have h : periodModules c e ≫ periodModules c f = periodModules c g := by
    exact (Functor.whiskerRight_comp _ _ (readM)).symm.trans
      (congrArg (Functor.whiskerRight · (readM)) (CechLimit.Rows.read_triangle e f g v))
  have h₀ : unitOver c ≫ z.hom = unitOver c ≫ y.hom ≫ periodModules c f := by
    erw [← Category.assoc, ← show _ = unitOver c ≫ y.hom from he, Category.assoc, h]
    exact Eq.symm hg
  have h₁ := (unitOver_cancel c z _ h₀).symm
  have h₂ : IsIso (y.hom ≫ periodModules c f) := by erw [h₁]; exact z.isIso_hom
  exact ⟨detect_modules c f (IsIso.of_isIso_comp_left y.hom (periodModules c f)), h₁⟩

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
