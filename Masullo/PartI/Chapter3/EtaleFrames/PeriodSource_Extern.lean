module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Apply
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Tie

/-!
# Comparison with independently supplied scalar extensions

Paper: Complete I.3.5.3.1, pp. 102–103. First extend the semilinear
Taylor expansion, then factor through the two universal completion
arrows. No geometric comparison is an input from scalar extension.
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

open SSet SSet.HomotopyCategory OperatorSingleton OperatorDescent.Strings AlgebraRoof.Family
local notation "D₀" => TotalLoc.derivedAlgebras RW
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "T" => (ULiftHom.down ⋙ taylorOverPeriod c)
local notation "readM" => Marked.readModules c

local notation "H" => (ULiftHom.down ⋙ habiroOverPeriod c)
local notation "α" => Functor.whiskerLeft ULiftHom.down (Iso.hom (firstComparison c))
local notation "U₀" => habiroRaw c

/-- The edge between the two independently completed sources and the
ordinary edge of which it is the completion. -/
theorem lift_expansion
    {A X Y : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    (m : U₀ ≅ read A ⋙ Forget) (hm : ScalarMaps c habiroMark m)
    (e : Edge pt(A) pt(X)) (he : Completes J e) (le : Factors J e)
    (a : Edge pt(ordinarySmooth c) pt(Y)) (ha : Completes J a) :
    ∃ (x : H ≅ read X ⋙ readM) (y : T ≅ read Y ⋙ readM)
      (d : Edge pt(A) pt(ordinarySmooth c)) (f : Edge pt(X) pt(Y)),
      OverHabiroUnit c m x e ∧ OnUnit c y a ∧
      m.hom ≫ CechLimit.Rows.readOver d = expanded c ≫ (flatSmall c).hom ∧
      homMk e ≫ homMk f = homMk d ≫ homMk a ∧ OverExpansion c x y f := by
  have := (D₀).property
  obtain ⟨d, hd⟩ := ScalarMaps.expansion c hm
  obtain ⟨x, hx⟩ := completed_habiro_mark c m e he
  obtain ⟨y, hy⟩ := unit_mark c ha
  obtain ⟨f, ⟨hf⟩⟩ := le Y (Completes.complete ha) (d.comp a)
  have v := (homMk_comp_homMk hf).trans (homMk_comp_homMk (d.compStruct a)).symm
  exact ⟨x, y, d, f, hx, hy, hd, v, induced_expansion c m x y d e a f hd hx hy v⟩

/-- Extension property required for comparison to any independent
construction. The maps of ordinary algebras and both completion units
are retained in the conclusion. -/
@[expose] def Compares
    {U V : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    (u : H ≅ read U ⋙ readM) (v : T ≅ read V ⋙ readM)
    (i : Edge pt(U) pt(V)) (r : Edge pt(ordinarySmooth c) pt(V)) : Prop :=
  ∀ {A X Y : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    (m : U₀ ≅ read A ⋙ Forget), ScalarMaps c habiroMark m →
    ∀ (e : Edge pt(A) pt(X)), Completes J e → Factors J e →
    ∀ (a : Edge pt(ordinarySmooth c) pt(Y)), Completes J a → Factors J a →
    ∃ (x : H ≅ read X ⋙ readM) (y : T ≅ read Y ⋙ readM)
      (d : Edge pt(A) pt(ordinarySmooth c)) (f : Edge pt(X) pt(Y))
      (k : Edge pt(X) pt(U)) (g : Edge pt(Y) pt(V)) (s : Edge pt(X) pt(V)),
      OverHabiroUnit c m x e ∧ OnUnit c y a ∧
      m.hom ≫ CechLimit.Rows.readOver d = expanded c ≫ (flatSmall c).hom ∧
      homMk e ≫ homMk f = homMk d ≫ homMk a ∧
      Nonempty (a.CompStruct g r) ∧ Nonempty (f.CompStruct g s) ∧
      Nonempty (k.CompStruct i s) ∧
      k.IsEquivalence ∧ g.IsEquivalence ∧ f.IsEquivalence ∧
      x.hom ≫ periodModules c k = u.hom ∧ y.hom ≫ periodModules c g = v.hom ∧
      x.hom ≫ periodModules c f = α ≫ y.hom

theorem comparison
    {U V : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    (u : H ≅ read U ⋙ readM) (v : T ≅ read V ⋙ readM)
    (i : Edge pt(U) pt(V)) (r : Edge pt(ordinarySmooth c) pt(V))
    (hi : i.IsEquivalence) (hr : Completes J r) (hv : OnUnit c v r)
    (hu : u.hom ≫ periodModules c i = α ≫ v.hom) :
    Compares c u v i r := by
  have := (D₀).property
  intro A X Y m hm e he le a ha la
  obtain ⟨x, y, d, f, hx, hy, hd, h, hf⟩ := lift_expansion c m hm e he le a ha
  obtain ⟨g, ⟨w⟩⟩ := la V (Completes.complete hr) r
  obtain ⟨hg, hw⟩ := recognize_unit c y v a g r hy hv (homMk_comp_homMk w)
  obtain ⟨k, hk, h₁, h₂, h₃, h₄⟩ := tie_habiro c x y u v i hi hu f hf g hw
  have t := f.compStruct g
  exact ⟨x, y, d, f, k, g, f.comp g, hx, hy, hd, h, ⟨w⟩, ⟨t⟩,
    filler k i _ (h₂.trans (homMk_comp_homMk t)), hk, hg, h₁, h₃, hw, h₄⟩

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
