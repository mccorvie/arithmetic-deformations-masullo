module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Units
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Complete

/-!
# The named completed comparison on the atlas

Paper: Complete I.3.5.3.1, p. 102. Restrict the global Taylor comparison
to the regular presentation and then project. The result after the
finite-stage inclusion is the specific extension of the algebra unit.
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
local notation "J" => ![(p.val : W), xi p.val c.C c.ε c.roots]

open DirectComparison.Starred.Frame
open scoped Classical
variable {A A₂ : smoothZ.FullSubcategory} (F : VerySmallFrame A.obj) (G : VerySmallFrame A₂.obj)
local notation "φ(" A ")" => JacksonLog.fibre A
local notation "q(" F ")" => Stabilized.q (padded F)
local notation "T(" F ")" => Stabilized.T (padded F)
local notation "V(" F ")" => generators F

open Masullo.Foundations.ChartSite NormalizedLimit PeriodChart Opposite TauCeti
open BlockEvaluation Principal
attribute [local instance] blockEvalNonunit blockEvalComplete
  SplitEnvelope.frameEnvelopes periodEnvelopes

local notation "Qh" => (ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat (ModuleCat Sh) ⋙ DerivedCategory.Q)
local notation "L" => Functor.mapDerivedCategory (ModuleCat.uliftFunctor W : (ModuleCat W : Type 1) ⥤ (ModuleCat W : Type 2))
local notation "Ext" => extension c
local notation "C₀" => derivedCompletionFunctor W J
local notation "T₀" => (Qh ⋙ Ext ⋙ C₀ ⋙ L)

local notation "ι(" F "," A ")" => colimit.ι (Affine.stages A) (generators F)
local notation "E₁" => (Ext ⋙ C₀ ⋙ L)
local notation "f₀(" F ")" => CategoryTheory.Functor.map L (Iso.hom (finitePeriodComparison p c.C c.ε q(F) c.roots))

theorem stage_factor :
    ι(F,A) = enlarge F ≫ Affine.liftMap T(F) A φ(A) := by
  have e := TaylorNatural.liftMap_naturality (𝟙 A) (stage A V(F)) T(F)
    (fiberEquiv A) φ(A) (embedSlot F) (embed_eval F)
  erw [liftMap_stage A V(F), Affine.commonMap_id A, Category.comp_id] at e
  exact e

theorem stage_lift :
    (Qh).map (normalizeMap ι(F,A)) =
      (Qh).map (normalizeMap (enlarge F)) ≫ (liftIso T(F) A φ(A)).hom := by
  erw [stage_factor F, normalizeMap_comp, Functor.map_comp, liftIso_hom]
  rfl

theorem labelled_factor :
    (T₀).map (normalizeMap ι(F,A)) ≫ (labelledComparison c q(F) A φ(A)).hom =
      (T₀).map (normalizeMap (enlarge F)) ≫ f₀(F) := by
  change (E₁).map ((Qh).map (normalizeMap ι(F,A))) ≫
    (L).map (commonPeriodComparison p c.C c.ε q(F) c.roots A φ(A)).hom = _
  erw [stage_lift F, commonPeriodComparison_hom, (L).map_comp, (E₁).map_comp,
    Category.assoc]
  exact congrArg (fun k => (T₀).map (normalizeMap (enlarge F)) ≫ k)
    (Iso.hom_inv_id_assoc ((E₁).mapIso (liftIso T(F) A φ(A))) _)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
