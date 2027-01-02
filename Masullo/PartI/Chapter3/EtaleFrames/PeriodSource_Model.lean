module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Common

/-!
# A common model for the two completed changes of coefficients

Paper: Complete I.3.5.3.1, pp. 102–103. Keep the actual target of
the descended Čech map before identifying it with the envelope vertex.
The units on the two original algebras induce the two different
arity-one completion maps to this same model. Its comparison edges
to the given vertices are equivalences in the algebra functor category.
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

open SSet SSet.HomotopyCategory OperatorSingleton OperatorDescent.Strings AlgebraRoof.Family
local notation "D₀" => TotalLoc.derivedAlgebras RW
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "T" => (ULiftHom.down ⋙ taylorOverPeriod c)
local notation "readM" => Marked.readModules c

local notation "H" => (ULiftHom.down ⋙ habiroOverPeriod c)
local notation "α" => Functor.whiskerLeft ULiftHom.down (Iso.hom (firstComparison c))

local notation "Ex" => CechLimit.Rows.Realization Atlas.projection (toEnvelope c) (toWitt c)

/-- The geometric model, including the descent data for the unit, the
two completion tests and the two compatible algebra equivalences. -/
@[expose] def CommonModel (t : Ex)
    {U : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    (x : H ≅ read U ⋙ readM) (y : T ≅ read t.descent.source ⋙ readM)
    (i : Edge pt(U) pt(t.descent.source))
    (a : Edge pt(ordinarySmooth c) pt(t.descent.source))
    (b : Edge pt(ordinarySmooth c) pt(U)) : Prop :=
  ∃ (F Z : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj)
      (z : Edge pt(F) pt(Z)) (d : Edge pt(ordinarySmooth c) pt(F))
      (u : Edge pt(ordinarySmooth c) pt(Z))
      (l : Edge pt(Z) pt(U)) (k : Edge pt(Z) pt(t.descent.source))
      (x₀ : H ≅ read Z ⋙ readM) (y₀ : T ≅ read Z ⋙ readM),
    ThroughAtlas c t z ∧ d.IsEquivalence ∧ Nonempty (d.CompStruct z u) ∧
    OnHabiro c x₀ u ∧ OnUnit c y₀ u ∧
    (∀ A, Presents J ((habiroMate c u).app A)) ∧ Completes J u ∧
    l.IsEquivalence ∧ k.IsEquivalence ∧
    Nonempty (u.CompStruct l b) ∧ Nonempty (u.CompStruct k a) ∧ Nonempty (l.CompStruct i k) ∧
    x₀.hom ≫ periodModules c l = x.hom ∧ y₀.hom ≫ periodModules c k = y.hom ∧
    x₀.hom = α ≫ y₀.hom

theorem geometric_model (t : Ex)
    {U : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    (x : H ≅ read U ⋙ readM) (y : T ≅ read t.descent.source ⋙ readM)
    (i : Edge pt(U) pt(t.descent.source)) (hi : i.IsEquivalence)
    (a : Edge pt(ordinarySmooth c) pt(t.descent.source))
    (b : Edge pt(ordinarySmooth c) pt(U))
    (h : Geometric c t a) (ha : OnUnit c y a)
    (hx : x.hom ≫ periodModules c i = α ≫ y.hom)
    (hb : Nonempty (b.CompStruct i a)) :
    CommonModel c t x y i a b := by
  have := (D₀).property
  obtain ⟨F, Z, z, d, k, hz, hd, hk, hdk⟩ := h
  let u := d.comp z
  have hu : homMk u ≫ homMk k = homMk a := by
    rw [← homMk_comp_homMk (d.compStruct z), Category.assoc, hdk]
  have := hi.isIso_homotopyCategoryHomMk
  have := hk.isIso_homotopyCategoryHomMk
  obtain ⟨l, hl⟩ := homMk_surjective
    (X := (ihom (nerve (ULiftHom.{1} smoothZ.FullSubcategory))).obj (D₀).obj)
    (x := pt(Z)) (y := pt(U)) (homMk k ≫ inv (homMk i))
  have hl₀ : l.IsEquivalence := by
    rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk, hl]
    infer_instance
  have w : homMk l ≫ homMk i = homMk k := by
    rw [hl, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have v : homMk u ≫ homMk l = homMk b := by
    apply (cancel_mono (homMk i)).mp
    rw [Category.assoc, w, hu, homMk_comp_homMk hb.some]
  obtain ⟨x₀, y₀, ex, ey, h₁, h₂, h₃⟩ :=
    common_markings c x y i l k a u hl₀ hk w hu ha hx
  exact ⟨F, Z, z, d, u, l, k, x₀, y₀, hz, hd, ⟨d.compStruct z⟩, ex, ey,
    OnHabiro.presents c ex, OnUnit.completes c ey, hl₀, hk, filler _ _ _ v, filler _ _ _ hu,
    filler _ _ _ w, h₁, h₂, h₃⟩

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
