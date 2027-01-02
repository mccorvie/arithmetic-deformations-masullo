module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_HabiroMark

/-!
# The structural triangle for the two sources

The unit of the Habiro object takes values in the preimage algebra.
Its composite with the first comparison is exhibited by an actual
two-simplex with the geometric unit as the remaining face.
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

section

variable {D : SSet.{1}} [Quasicategory D] {u v w : D _⦋0⦌}

theorem filler (i : Edge u v) (j : Edge v w) (k : Edge u w)
    (h : homMk i ≫ homMk j = homMk k) : Nonempty (i.CompStruct j k) := by
  obtain ⟨e⟩ := (homMk_eq_homMk_iff _ _).mp ((homMk_comp_homMk (i.compStruct j)).symm.trans h)
  have a := (i.compStruct j).toTruncated.homotopyCategory₂_fac
  have z := a.trans (Truncated.HomotopyCategory₂.homMk_eq_iff_homotopicR.mpr ⟨e.toTruncated⟩)
  exact ⟨.ofTruncated (.ofHomotopyCategory₂Fac z)⟩

end

theorem habiro_structure {X Y : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    (x : H ≅ read X ⋙ readM) (y : T ≅ read Y ⋙ readM)
    (i : Edge pt(X) pt(Y)) (hi : i.IsEquivalence)
    (a : Edge pt(ordinarySmooth c) pt(Y))
    (ha : OnUnit c y a) (hx : x.hom ≫ periodModules c i = α ≫ y.hom) :
    ∃ b : Edge pt(ordinarySmooth c) pt(X),
      Nonempty (b.CompStruct i a) ∧ OnHabiro c x b ∧
      ∀ A, Presents J ((habiroMate c b).app A) := by
  have := (D₀).property
  have := hi.isIso_homotopyCategoryHomMk
  obtain ⟨b, hb⟩ := homMk_surjective
    (X := (ihom (nerve (ULiftHom.{1} smoothZ.FullSubcategory))).obj (D₀).obj)
    (x := pt(ordinarySmooth c)) (y := pt(X)) (homMk a ≫ inv (homMk i))
  have h : homMk b ≫ homMk i = homMk a := by
    rw [hb, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hm := habiro_mark c x y i hi a b ha h hx
  exact ⟨b, filler b i a h, hm, OnHabiro.presents c hm⟩

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
