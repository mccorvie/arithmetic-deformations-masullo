module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Linear
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_HabiroMark

/-!
# Scalar extension interface before completion

For any pair of diagrams over the two coefficient rings the required
operation takes a semilinear map to an algebra edge after extension.
Its underlying map is the ordinary derived transpose extended along the
second coefficient homomorphism. There is no completion or geometric
hypothesis here.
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

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "B" => periodBase p.val c.C c.ε c.roots

open BlockEvaluation Principal Principal.Tuple Masullo.Foundations.ChartSite
open Masullo.Complete.EInfinity Masullo.ADII.Higher Masullo.ADIV.PrimeComparison
attribute [local instance] blockEvalNonunit blockEvalComplete SplitEnvelope.frameEnvelopes

local notation "Sm" => smoothZ.FullSubcategory
local notation "RW" => CommRingCat.of (Ainf c)
local notation "Rel" => RelativeAlgebra.functor (Ainf c)
local notation "K" => tensorNerve B
local notation "Forget" => AlgebraRoof.forget RW

local notation "Qh" => (ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat (ModuleCat Sh) ⋙ DerivedCategory.Q)
local notation "Ext" => extension c

open SSet SSet.HomotopyCategory OperatorSingleton OperatorDescent.Strings AlgebraRoof.Family
local notation "D₀" => TotalLoc.derivedAlgebras RW
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

local notation "U₀" => habiroRaw c

local notation "HN" => (SimplexCategory ⥤ (CommAlgCat Habiro : Type 1))
local notation "SN" => (SimplexCategory ⥤ (CommAlgCat Sh : Type 1))
local notation "AltH" => (affineCochains Habiro ⋙
  ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1) ⋙ DerivedCategory.Q)
local notation "NT" => (Affine.normalization ⋙ Qh)
local notation "res" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (restrictAlgebras taylor)
local notation "AlW" => OperatorRealization.algebras RW
local notation "SB" => Affine.commonFunctor

variable (F : Sm ⥤ SN)

/-- Ordinary extension along the flat leg. -/
@[expose] def scalarTarget : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj :=
  nerveMap (ULiftHom.down ⋙ F ⋙ K ⋙ Rel) ≫ AlW

@[expose] def scalarTargetMark :
    (ULiftHom.down ⋙ F ⋙ NT ⋙ Ext) ≅ read (scalarTarget c F) ⋙ Forget :=
  Functor.isoWhiskerLeft (ULiftHom.down ⋙ F) (ordinaryMark c) ≪≫
    (realizationMark (ULiftHom.down ⋙ F ⋙ K ⋙ Rel)).symm

variable {F} {D : Sm ⥤ DerivedCategory (ModuleCat.{0} Habiro)}

@[expose] def scalarMate
    (v : D ⋙ (totalDerivedExtensionScalars.{0,0,0} taylor).functor ⟶ F ⋙ NT) :
    ULiftHom.down ⋙ D ⋙ (totalDerivedExtensionScalars.{0,0,0} ((B).comp taylor)).functor ⟶
      ULiftHom.down ⋙ F ⋙ NT ⋙ Ext :=
  Functor.whiskerLeft ULiftHom.down
    (Functor.whiskerLeft D (totalDerivedExtensionScalarsComp.{0,0} taylor B).inv ≫
      Functor.whiskerRight v (totalDerivedExtensionScalars.{0,0,0} B).functor)

/-- Compatibility of ordinary derived extension of algebras with maps
out of one fixed diagram. No invertibility of the induced edges is assumed. -/
@[expose] def ScalarMaps {A : Sm ⥤ HN} (d : A ⋙ AltH ≅ D)
    {X : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    (m : ULiftHom.down ⋙ D ⋙ (totalDerivedExtensionScalars.{0,0,0} ((B).comp taylor)).functor ≅
      read X ⋙ Forget) : Prop :=
  ∀ (G : Sm ⥤ SN) (u : A ⟶ G ⋙ res)
    (v : D ⋙ (totalDerivedExtensionScalars.{0,0,0} taylor).functor ⟶ G ⋙ NT),
    Linearizes d u v →
    ∃ f : Edge pt(X) pt(scalarTarget c G),
      m.hom ≫ CechLimit.Rows.readOver f = scalarMate c v ≫ (scalarTargetMark c G).hom

theorem ScalarMaps.expansion
    {X : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    {m : U₀ ≅ read X ⋙ Forget} (h : ScalarMaps c habiroMark m) :
    ∃ f : Edge pt(X) pt(ordinarySmooth c),
      m.hom ≫ CechLimit.Rows.readOver f = expanded c ≫ (flatSmall c).hom :=
  h (SB) expand transpose linearizes_expand

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
