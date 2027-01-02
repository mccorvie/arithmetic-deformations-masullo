module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsGeometric_Degrees
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_PeriodChange

/-!
# Geometric augmentation of a marked Čech complex

Paper: Complete I.3.5.3.1, pp. 102–103. Retain the arrow over the enlarged coefficient ring. The construction and its base change square precede any assertion of acyclicity.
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
local notation "Qb" => QBase.period c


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
local notation "RW" => CommRingCat.of W
local notation "M" => (ModuleCat (Ainf c) : Type 1)
local notation "μ" => BEPeriods.parameter c
local notation "e" => ComplexShape.embeddingUpNat
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of W)
local notation "η₀" => etaComplex («R» := Ainf c) (BEPeriods.parameter c)
local notation "CC" X:max => continuousCochains c (EnlargedKummer.coeff c (Marked.frame X))
  (periodUnits c (Marked.frame X) (Marked.units X))

open GlobalComparison DerivedCategory
local notation "L" => (ModuleCat (LargeRing (Ainf c)) : Type 2)
local notation "Lg" => largeMod (Ainf c)
local notation "LR" => Functor.mapHomologicalComplex (Lg) (ComplexShape.up ℕ)
local notation "CW" X:max => PeriodCech.wittCech c (Marked.frame X) (Marked.units X)

open FixedCech ConstantsArrow ConstantsAssembly DirectComparison.BasePowers
open Analytification AnalyticEtale
open BEDecalage PullbackClosure NormalizedLimit
attribute [local instance] analyticPowerLimits analyticPowerPreserves fibreTarget
attribute [local instance 2000] frameSheafify frameGrothendieck
local notation "N" => (ModuleCat (Ainf c) : Type 2)
local notation "Lower" => (ModuleCat.restrictScalars (largeUp W) : L ⥤ N)
local notation "Rbig" => (ULift (Ainf c) : Type 1)
local notation "Jbig" X:max => ProEtale.analyticTopology (affineGeneric c (Marked.base X))
  (affineGeneric_isLocallyNoetherianAnalytic c (Marked.base X))
local notation "modBig" X:max => analyticPeriodModule c
  (affineGenericScalars c (Marked.base X)) (affineGeneric_isLocallyNoetherianAnalytic c (Marked.base X))
local notation "proTop" X:max => ProEtale.analyticTopology
  (ModelCover.rigid (smoothModel c (Marked.base X))) (rigid_analytic (smoothModel c (Marked.base X)))
local notation "D" F:max => CategoryTheory.Functor.mapDerivedCategory F

/-- Pro-étale cohomology at the formal model, before restriction of scalars. -/
@[expose] def proSections (X : Marked c) : DerivedCategory L :=
  (RΓ (proTop X) Rbig).obj (formalPeriodComplex c (smoothModel c X.base))

/-- The integer-indexed complex of Witt sections at a marked chart. -/
@[expose] def geometricZAt (X : Marked c) : CochainComplex L ℤ :=
  (PeriodCech.wittCech c X.frame X.units).extend ComplexShape.embeddingUpNat

/-- Geometric augmentation followed by the canonical map to the completed complex. -/
@[expose] def geometricAugment (X : Marked c) :
    DerivedCategory.Q.obj (geometricZAt c X) ⟶ proSections c X :=
  PeriodCech.cechToSections c X.frame X.units Rbig (modBig X) ≫ completeToModel c X.base

theorem geometricAugment_change {X Y : Marked c} (f : X ⟶ Y) :
    Q.map (extendMap (wittChangeAt c f) e) ≫ geometricAugment c Y =
      geometricAugment c X ≫ modelPeriodChange c f.ring := by
  unfold geometricAugment wittChangeAt
  erw [← Category.assoc, cechToSections_change, Category.assoc, completeToModel_change,
    Category.assoc]
  rfl

theorem lower_geometricAugment (X : Marked c) :
    (D (Lower)).map (geometricAugment c X) = PeriodCech.wittCechToModel c X.frame X.units :=
  (PeriodCech.wittCechToModel_eq c X.frame X.units).symm

theorem byEvaluation (X : Marked c) :
    periodCechToModel c X.frame X.units =
      (PeriodCech.liftCochains W ((edgeCochains c).obj X)).hom ≫
        (D (Lower)).map (Q.map (extendMap (wittEvaluationAt c X) e)) ≫
        (D (Lower)).map (geometricAugment c X) := by
  erw [periodCechToModel_eq, periodCechToModelOfIntegral_eq,
    PeriodCech.periodCechToModelOfConstants_eq, lower_geometricAugment c X]
  rfl

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
