module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFramedRestriction_Test

/-!
# Restriction from the q-site as an actual cochain map

Paper: Complete I.3.5.3.1, pp. 102–103. Use the simultaneous
resolution of sections on the q-site. Its ordinary restriction is natural
for every morphism of the framed diagram.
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

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
local notation "Qb" => QBase.period c


open Masullo.ADII.Scholze Masullo.ADII.Higher Masullo.Complete.EInfinity
open Masullo.ADI.Scholze
open scoped Simplicial
attribute [local instance] SplitEnvelope.frameEnvelopes

namespace Principal

namespace Frames

open DerivedCategory PointResolution Masullo.ADII ToricNerve

variable {I : Type} [SmallCategory I] (P : Frames I)
local notation "b" => QBase.period c
local notation "W" => QBase.ring (QBase.period c)
local notation "M" => (ModuleCat (ULift W : Type 1) : Type 2)
local notation "N" => QTest.forget b ⋙ testModules (QBase.P b)
local notation "F(" i ")" => CategoryTheory.Functor.obj (qPoints b)
  (op (CategoryTheory.Functor.obj (Frames.rings P) i))
local notation "Δ₁" => (AsSmall SimplexCategory : Type 1)

/-- Restrict the big injective resolution to the simultaneous family. -/
@[expose] def restricted : I ⥤ CochainComplex.Plus (AsSmall.{1} SimplexCategory ⥤ M) :=
  P.testFamily c ⋙ evaluateOn N

local instance frameLimAdditive :
    (lim : (AsSmall.{1} SimplexCategory ⥤ M) ⥤ M).Additive :=
  preservesFiniteLimits_le_additiveFunctor _ _ _ inferInstance

/-- Ordinary restriction over the full diagram of small envelopes. -/
@[expose] def restrictMap :
    P.rings ⋙ (qPoints b).rightOp ⋙ PointResolution.sections N ⟶
      P.restricted c ⋙ (lim (J := AsSmall.{1} SimplexCategory) (C := M)).mapCochainComplexPlus where
  app i := submap F(i) N (P.index c i)
  naturality _ _ f := submap_square N ((qPoints b).map (P.rings.map f).op) (P.indexMap c f)


end Frames

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
