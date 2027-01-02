module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Smooth

/-!
# Arity one of the descended geometric unit

Paper: Complete I.3.5.3.1, pp. 102–103. First mark the completed
algebra using its own structural unit. This also fixes the comparison
of the two atlas arrows at the Taylor endpoint.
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
local notation "Forget" => AlgebraRoof.forget RW

local notation "L" => Functor.mapDerivedCategory (ModuleCat.uliftFunctor W : (ModuleCat W : Type 1) ⥤ (ModuleCat W : Type 2))
local notation "C₀" => derivedCompletionFunctor W J
local notation "η" => derivedCompletionUnit W J

open SSet SSet.HomotopyCategory OperatorSingleton OperatorDescent.Strings AlgebraRoof.Family
local notation "D₀" => TotalLoc.derivedAlgebras RW
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "Raw" => (ULiftHom.down ⋙ taylorCochains ⋙ extension c)
local notation "T" => (ULiftHom.down ⋙ taylorOverPeriod c)
local notation "readM" => Marked.readModules c

@[expose] def flatSmall : Raw ≅ read (ordinarySmooth c) ⋙ Forget :=
  Functor.isoWhiskerLeft (ULiftHom.down ⋙ Affine.commonFunctor) (ordinaryMark c) ≪≫
    (realizationMark (ULiftHom.down ⋙ ordinary c)).symm

private theorem mark_comp {A D : Type*} [Category* A] [Category* D]
    {X Y Z : A ⥤ D} {F : D ⥤ D} (u : 𝟭 D ⟶ F)
    (i : X ≅ Y) (j : Y ⋙ F ≅ Z) :
    i.hom ≫ Functor.whiskerLeft Y u ≫ j.hom =
      Functor.whiskerLeft X u ≫ (Functor.isoWhiskerRight i F ≪≫ j).hom := by
  rw [Iso.trans_hom, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ j.hom) (NatTrans.ext (funext fun a => u.naturality (i.hom.app a)))

theorem small_mark {Y : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    {g : Edge pt(ordinarySmooth c) pt(Y)} (h : Completes J g) :
    ∃ y : (Raw) ⋙ C₀ ≅ read Y ⋙ Forget,
      (flatSmall c).hom ≫ CechLimit.Rows.readOver g =
        Functor.whiskerLeft (Raw) (η) ≫ y.hom := by
  obtain ⟨m, hm⟩ := Completes.mark h
  refine ⟨Functor.isoWhiskerRight (flatSmall c) (C₀) ≪≫ m, ?_⟩
  erw [← hm]
  exact mark_comp (η) (flatSmall c) m

theorem unit_mark {Y : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    {g : Edge pt(ordinarySmooth c) pt(Y)} (h : Completes J g) :
    ∃ y : T ≅ read Y ⋙ readM, OnUnit c y g := by
  obtain ⟨m, hm⟩ := small_mark c h
  refine ⟨Functor.isoWhiskerRight m (L), ?_⟩
  exact (Functor.whiskerRight_comp _ _ (L)).symm.trans
    ((congrArg (Functor.whiskerRight · (L)) hm).trans (Functor.whiskerRight_comp _ _ (L)))

theorem Augmented.marked {t : CechLimit.Rows.Realization Atlas.projection (toEnvelope c) (toWitt c)}
    (h : Augmented c t) :
    ∃ (g : Edge pt(ordinarySmooth c) pt(t.descent.source))
      (y : T ≅ read t.descent.source ⋙ readM),
      Geometric c t g ∧ Completes J g ∧ OnUnit c y g := by
  obtain ⟨g, hg, hu⟩ := h.unit c
  obtain ⟨y, hy⟩ := unit_mark c hu
  exact ⟨g, y, hg, hu, hy⟩

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
