module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsEta_Identification
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsGeometric_Augmentation

/-!
# Raising the cochains on a live marking

Paper: Complete I.3.5.3.1, pp. 102–103. The degreewise coefficient lift
agrees with the coefficient comparison used in the integral chart.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open scoped NormedField Valued nonZeroDivisors Classical

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

open Masullo.Foundations.ChartSite

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

open Masullo.ADII.Scholze Masullo.ADII.Higher Masullo.Complete.EInfinity
open Masullo.ADI.Scholze
open scoped Simplicial
attribute [local instance] SplitEnvelope.frameEnvelopes

namespace Marked

attribute [local instance] good modelNonunit

open BEDecalage.Residue HomologicalComplex Masullo.ADI.Scholze BEPeriods
open DirectComparison DirectComparison.Refinement OperatorEmpty.Boundary
open Limits WithTerminal

local notation "W" => Ainf c
local notation "M" => (ModuleCat (Ainf c) : Type 1)
local notation "e" => ComplexShape.embeddingUpNat

open GlobalComparison DerivedCategory
local notation "L" => (ModuleCat (LargeRing (Ainf c)) : Type 2)
local notation "Lg" => largeMod (Ainf c)

open FixedCech ConstantsArrow ConstantsAssembly DirectComparison.BasePowers
open Analytification AnalyticEtale
open BEDecalage PullbackClosure NormalizedLimit
attribute [local instance] analyticPowerLimits analyticPowerPreserves fibreTarget
attribute [local instance 2000] frameSheafify frameGrothendieck
local notation "N" => (ModuleCat (Ainf c) : Type 2)
local notation "Lower" => (ModuleCat.restrictScalars (largeUp W) : L ⥤ N)
local notation "D" F:max => CategoryTheory.Functor.mapDerivedCategory F

local notation "low" => D (Lower)

theorem lift_raised (K : CochainComplex M ℕ) :
    (PeriodCech.liftCochains W K).hom =
      (PointwiseEta.raised (K.extend e)).hom ≫
        (low).map (Q.map (mapHomologicalComplexExtendIso (Lg) K e).inv) := by
  erw [PointwiseEta.raised, cancelLift_eq, PeriodCech.liftCochains,
    Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Iso.trans_hom,
    Functor.map_comp, Category.assoc]
  rfl

theorem raised_geometric (h : ∀ X, CoverCriterion c X) (X : Marked c) :
    (PointwiseEta.raised ((edgePlain c).obj X)).hom ≫
      (low).map (Q.map ((edgeEvaluationZ c h).hom.app X) ≫ geometricAugment c X) =
    periodCechToModel c X.frame X.units := by
  rw [byEvaluation, lift_raised, edgeEvaluationZ_apply]
  erw [Q.map_comp, (low).map_comp _ (geometricAugment c X), (low).map_comp (Q.map _),
    Category.assoc ((low).map _), Category.assoc (PointwiseEta.raised _).hom]
  rfl

end Marked
end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
