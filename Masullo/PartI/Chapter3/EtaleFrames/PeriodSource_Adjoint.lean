module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Flat
import StacksFrontier.Homology.HomComplex.RHom.ChangeOfRingsTransposeLocalization

/-!
# The adjoint of the ordinary tensor unit

Paper: Complete I.3.5.3.1, p. 102. Identify the adjoint after
localization by applying the chain adjunction to the very same map
on tensor products of normalized cochains.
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
local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "B" => periodBase p.val c.C c.ε c.roots

open BlockEvaluation Principal Principal.Tuple Masullo.Foundations.ChartSite
open Masullo.Complete.EInfinity Masullo.ADII.Higher Masullo.ADIV.PrimeComparison
attribute [local instance] blockEvalNonunit blockEvalComplete SplitEnvelope.frameEnvelopes

local notation "K" => tensorNerve B

local notation "N(" X ")" => Affine.normalize X

local notation "emb" => ComplexShape.embeddingUpNat
local notation "Q" => DerivedCategory.Q
open scoped ChangeOfRings

variable (X : SimplexCategory ⥤ CommAlgCat.{0} Sh)

local notation "adj" => ModuleCat.extendRestrictScalarsAdj B
local notation "em(" D ")" => ComplexShape.Embedding.extendFunctor emb (ModuleCat D)
local notation "Z" => ComplexShape.up ℤ
local notation "F" => Functor.mapHomologicalComplex (ModuleCat.extendScalars B) Z
local notation "Y" => Functor.obj (affineCochains W) (Functor.obj K X)

@[expose] def extendedInclusion :
    (F).obj ((em(Sh)).obj N(X)) ⟶ (em(W)).obj (Y) :=
  (HomologicalComplex.mapHomologicalComplexExtendIso (ModuleCat.extendScalars B) N(X) emb).inv ≫
    (em(W)).map ((tensorInclusion B).app X)

theorem flat_comparison :
    (ordinaryIso c).hom.app X =
      (totalDerivedExtensionScalars.{0,0,0} B).comparison.app ((em(Sh)).obj N(X)) ≫
        DerivedCategory.Q.map (extendedInclusion c X) := by
  erw [ordinaryIso_hom, nonnegativeExtensionIso_hom_app, extendedInclusion,
    DerivedCategory.Q.map_comp, Category.assoc]
  rfl

theorem flat_adjoint :
    ((totalDerivedExtensionScalars.{0,0,0} B).adjunction.homEquiv _ _)
      ((ordinaryIso c).hom.app X) =
      DerivedCategory.Q.map (((adj).mapHomologicalComplex Z).homEquiv _ _ (extendedInclusion c X)) ≫
        (ModuleCat.restrictScalars B).mapDerivedCategoryFactors.inv.app _ := by
  rw [flat_comparison]
  let d := totalDerivedExtensionScalars.{0,0,0} B
  exact @derivedExtensionScalarsAdjunction_homEquiv_Q_map.{0,0,0} Sh W _ _ B _ _
    d.functor d.comparison d.isLeftDerived _ _ (extendedInclusion c X)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
