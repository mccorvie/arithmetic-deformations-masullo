module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsGeometric_Detection

/-!
# Naturality of the geometric arrow on marked intersections

Paper: Complete I.3.5.3.1, pp. 102–103. Trace the map from the Witt Čech complex to the sections of the actual sheafified décalage under an arbitrary allowed change of coordinates.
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

open FormalLeg.PushComposition ProperPullback PullbackFinal InvertMu
open AlgebraicGeometry (Scheme Spec)
open Masullo.Complete.BettiLattices
attribute [local instance 10000] directSheafify
local notation "ShiftEta" => moduleLEta (periodMu c)
local notation "ηL" => largeModuleLEta (Ainf c) (ULift.down (periodMu c))
local notation "Dlow" => CategoryTheory.Functor.mapDerivedCategory (Lower)

/-- Geometric pullback in the presentation after sheaf décalage. -/
@[expose] def geometricTransfer {X Y : Marked c} (f : X ⟶ Y) :
    ProperPullback.etaSections c (smoothModel c X.base) ⟶
      ProperPullback.etaSections c (smoothModel c Y.base) :=
  etaTransfer c (smoothModel c Y.base) (smoothModel c X.base)
    (smoothModelMap c f.ring) (smoothModelMap_over c f.ring)

theorem geometricFormal_change {X Y : Marked c} (f : X ⟶ Y) :
    (ShiftEta).map (modelPeriodChange c f.ring) ≫ geometricFormal c Y =
      geometricFormal c X ≫ geometricTransfer c f :=
  liftedComparison_change c (smoothModel c Y.base) (smoothModel c X.base)
    (smoothModelMap c f.ring) (smoothModelMap_over c f.ring)
    (formalTop c (smoothModel c X.base)) (formalTop c (smoothModel c Y.base))

/-- The geometric composite in the period coefficient category. -/
@[expose] def geometricRow (X : Marked c) :
    (ShiftEta).obj (Q.obj (geometricZAt c X)) ⟶
      ProperPullback.etaSections c (smoothModel c X.base) :=
  (ShiftEta).map (geometricAugment c X) ≫ geometricFormal c X

private theorem change_composite {A B : Type*} [Category* A] [Category* B]
    (F : A ⥤ B) {U V X Y : A} {P Q' : B}
    (i : U ⟶ V) (j : X ⟶ Y) (k : P ⟶ Q') (a : U ⟶ X) (b : V ⟶ Y)
    (d : F.obj X ⟶ P) (z : F.obj Y ⟶ Q') (h : i ≫ b = a ≫ j)
    (t : F.map j ≫ z = d ≫ k) :
    F.map i ≫ F.map b ≫ z = (F.map a ≫ d) ≫ k := by
  rw [← Category.assoc, ← F.map_comp, h, F.map_comp, Category.assoc, t, Category.assoc]

theorem geometricRow_change {X Y : Marked c} (f : X ⟶ Y) :
    (ShiftEta).map (Q.map (extendMap (wittChangeAt c f) e)) ≫ geometricRow c Y =
      geometricRow c X ≫ geometricTransfer c f :=
  change_composite (ShiftEta) (Q.map (extendMap (wittChangeAt c f) e))
    (modelPeriodChange c f.ring) (geometricTransfer c f) (geometricAugment c X)
    (geometricAugment c Y) (geometricFormal c X) (geometricFormal c Y)
    (geometricAugment_change c f) (geometricFormal_change c f)

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
