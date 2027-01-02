module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Scalar
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Universal

/-!
# Applying ordinary scalar extension to a completion

Paper: Complete I.3.5.3.1, pp. 102–103. An ordinary algebra edge induced
from the strict Taylor expansion factors through the Habiro completion.
Its image is determined by the adjunction and the two completion units.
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

open SSet SSet.HomotopyCategory OperatorSingleton OperatorDescent.Strings AlgebraRoof.Family
local notation "D₀" => TotalLoc.derivedAlgebras RW
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "T" => (ULiftHom.down ⋙ taylorOverPeriod c)
local notation "readM" => Marked.readModules c

local notation "H" => (ULiftHom.down ⋙ habiroOverPeriod c)
local notation "α" => Functor.whiskerLeft ULiftHom.down (Iso.hom (firstComparison c))
local notation "U₀" => habiroRaw c

@[expose] def OverHabiroUnit
    {A X : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    (m : U₀ ≅ read A ⋙ Forget) (x : H ≅ read X ⋙ readM)
    (e : Edge pt(A) pt(X)) : Prop :=
  (Functor.isoWhiskerRight m (L)).hom ≫ periodModules c e =
    habiroCompletionUnit c ≫ x.hom

theorem completed_habiro_mark
    {A X : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    (m : U₀ ≅ read A ⋙ Forget) (e : Edge pt(A) pt(X))
    (h : Completes J e) : ∃ x : H ≅ read X ⋙ readM, OverHabiroUnit c m x e := by
  have hu (i) : Presents J ((m.hom ≫ CechLimit.Rows.readOver e).app i) := by
    apply (h i).change (m.app i) (Iso.refl _)
    exact Category.comp_id _
  obtain ⟨u, w⟩ := natural_completion J _ hu
  refine ⟨Functor.isoWhiskerRight u (L), ?_⟩
  exact (Functor.whiskerRight_comp _ _ (L)).symm.trans
    ((congrArg (Functor.whiskerRight · (L)) w.symm).trans (Functor.whiskerRight_comp _ _ (L)))

private theorem habiro_cancel {Y : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    (y : T ≅ read Y ⋙ readM) (v : H ⟶ read Y ⋙ readM)
    (h : habiroCompletionUnit c ≫ α ≫ y.hom = habiroCompletionUnit c ≫ v) :
    v = α ≫ y.hom := by
  let u := Functor.isoWhiskerLeft ULiftHom.down (firstComparison c) ≪≫ y
  exact NatTrans.ext (funext fun i => (completion_cancel W J ((U₀).obj i) _ _
    (u.app i).isIso_hom (NatTrans.congr_app h i)).symm)

theorem induced_expansion
    {A X Y : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    (m : U₀ ≅ read A ⋙ Forget) (x : H ≅ read X ⋙ readM) (y : T ≅ read Y ⋙ readM)
    (d : Edge pt(A) pt(ordinarySmooth c))
    (e : Edge pt(A) pt(X)) (a : Edge pt(ordinarySmooth c) pt(Y)) (f : Edge pt(X) pt(Y))
    (hd : m.hom ≫ CechLimit.Rows.readOver d = expanded c ≫ (flatSmall c).hom)
    (he : OverHabiroUnit c m x e) (ha : OnUnit c y a)
    (h : homMk e ≫ homMk f = homMk d ≫ homMk a) : OverExpansion c x y f := by
  have := (D₀).property
  have hv : periodModules c e ≫ periodModules c f = periodModules c d ≫ periodModules c a := by
    let u := d.comp a
    have hu := homMk_comp_homMk (d.compStruct a)
    exact (period_triangle c e f u (h.trans hu)).trans (period_triangle c d a u hu).symm
  have h₁ : (Functor.isoWhiskerRight m (L)).hom ≫ periodModules c d =
      Functor.whiskerRight (expanded c) (L) ≫ (flatMark c).hom :=
    (Functor.whiskerRight_comp _ _ (L)).symm.trans
      ((congrArg (Functor.whiskerRight · (L)) hd).trans (Functor.whiskerRight_comp _ _ (L)))
  refine ⟨transpose, expands_transpose, ?_⟩
  rw [Expands.period c expands_transpose]
  apply habiro_cancel c y
  unfold OverHabiroUnit at he
  unfold OnUnit at ha
  erw [← Category.assoc, expansion_square, Category.assoc,
    ← Category.assoc (habiroCompletionUnit c), ← he, Category.assoc, hv,
    ← Category.assoc _ (periodModules c d), h₁, Category.assoc, ha]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
