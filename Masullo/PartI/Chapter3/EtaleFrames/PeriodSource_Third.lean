module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Extern

/-!
# Pulling the joint comparison back to independent sources

Paper: Complete I.3.5.3.1, pp. 102–103. The target and its marking
are unchanged. There is a composition simplex with the three named
underlying comparisons, and a square of algebra equivalences identifying
its first edge with the original one.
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

local notation "Ex" => CechLimit.Rows.Realization Atlas.projection (toEnvelope c) (toWitt c)
local notation "Ω" => (ULiftHom.down ⋙ IntegralLift.formalFunctor c)
local notation "β" => Functor.whiskerLeft ULiftHom.down (Iso.hom (taylorToAOmega c))
local notation "γ" => Functor.whiskerLeft ULiftHom.down (Iso.hom (habiroToAOmega c))

section

variable {D : SSet.{1}} [Quasicategory D] {u v w : D _⦋0⦌}

private theorem comp_equivalence (i : Edge u v) (j : Edge v w)
    (hi : i.IsEquivalence) (hj : j.IsEquivalence) : (i.comp j).IsEquivalence := by
  have := hi.isIso_homotopyCategoryHomMk
  have := hj.isIso_homotopyCategoryHomMk
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk,
    ← homMk_comp_homMk (i.compStruct j)]
  infer_instance

end

/-- The two comparisons from the independent source diagrams are
specified by the units. The last two faces are the composites through
the original algebra triangle. -/
theorem Compares.triangle
    {U A X Y : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    (t : Ex) (i : Edge pt(U) pt(t.descent.source)) (j : Edge pt(U) pt(t.descent.target))
    (u : H ≅ read U ⋙ readM) (v : T ≅ read t.descent.source ⋙ readM)
    (z : read t.descent.target ⋙ readM ≅ Ω) (r : Edge pt(ordinarySmooth c) pt(t.descent.source))
    (h : Compares c u v i r) (hj : j.IsEquivalence)
    (ht : homMk i ≫ homMk t.descent.arrow = homMk j)
    (hv : v.hom ≫ smoothComparison c t ≫ z.hom = β)
    (hu : u.hom ≫ periodModules c j ≫ z.hom = γ)
    (m : U₀ ≅ read A ⋙ Forget) (hm : ScalarMaps c habiroMark m)
    (e : Edge pt(A) pt(X)) (he : Completes J e) (le : Factors J e)
    (a : Edge pt(ordinarySmooth c) pt(Y)) (ha : Completes J a) (la : Factors J a) :
    ∃ (x : H ≅ read X ⋙ readM) (y : T ≅ read Y ⋙ readM)
      (k : Edge pt(X) pt(U)) (g : Edge pt(Y) pt(t.descent.source))
      (f : Edge pt(X) pt(Y)) (l : Edge pt(Y) pt(t.descent.target))
      (n : Edge pt(X) pt(t.descent.target)),
      OverHabiroUnit c m x e ∧ OnUnit c y a ∧ Nonempty (a.CompStruct g r) ∧
      k.IsEquivalence ∧ g.IsEquivalence ∧ f.IsEquivalence ∧ l.IsEquivalence ∧ n.IsEquivalence ∧
      homMk k ≫ homMk i = homMk f ≫ homMk g ∧
      Nonempty (g.CompStruct t.descent.arrow l) ∧ Nonempty (k.CompStruct j n) ∧
      Nonempty (f.CompStruct l n) ∧
      x.hom ≫ periodModules c k = u.hom ∧ y.hom ≫ periodModules c g = v.hom ∧
      x.hom ≫ periodModules c f = α ≫ y.hom ∧
      y.hom ≫ periodModules c l ≫ z.hom = β ∧ x.hom ≫ periodModules c n ≫ z.hom = γ := by
  have := (D₀).property
  obtain ⟨x, y, d, f, k, g, s, hx, hy, _, _, w, ⟨a₀⟩, ⟨a₁⟩, hk, hg, hf, hxk, hyg, hxy⟩ :=
    h m hm e he le a ha la
  have sq := (homMk_comp_homMk a₁).trans (homMk_comp_homMk a₀).symm
  let p₁ := g.compStruct t.descent.arrow
  let p₂ := k.compStruct j
  refine ⟨x, y, k, g, f, g.comp t.descent.arrow, k.comp j, hx, hy, w, hk, hg, hf,
    comp_equivalence g _ hg t.descent.invertible, comp_equivalence k _ hk hj, sq,
    ⟨p₁⟩, ⟨p₂⟩, filler _ _ _ ?_, hxk, hyg, hxy, ?_, ?_⟩
  · rw [← homMk_comp_homMk p₁, ← homMk_comp_homMk p₂, ← Category.assoc, ← sq,
      Category.assoc, ht]
  · erw [← period_triangle c _ _ _ (homMk_comp_homMk p₁), Category.assoc, ← Category.assoc,
      hyg]
    exact hv
  · erw [← period_triangle c _ _ _ (homMk_comp_homMk p₂), Category.assoc, ← Category.assoc,
      hxk]
    exact hu

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
