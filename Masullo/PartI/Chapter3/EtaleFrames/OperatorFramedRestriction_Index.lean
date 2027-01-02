module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUncollapsed_Total
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Small

/-!
# Restriction to the q-PD tests of the actual frames

Paper: Complete I.3.5.3.1, pp. 102–103. Use the q-PD tests on the entire
given framed diagram. The construction follows the small restriction for
labelled systems and allows any small indexing category, including the
operators repeating entries in a Čech tuple.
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

/-- The indexing functor used in the original restriction to small envelopes. -/
@[expose] def index (i : I) : AsSmall.{1} SimplexCategory ⥤ (QSite b (P.rings.obj i))ᵒᵖ :=
  AsSmall.down ⋙ SmallEnvelopes.tests b (P.rings.obj i) (framePolynomial b (P.frame i)) ⋙ AsSmall.up ⋙
    (opOpEquivalence (AsSmall.{1} F(i).Elements)).inverse

/-- Substitution of labels in the category of pointed tests. -/
@[expose] def indexMap {i j : I} (f : i ⟶ j) :
    P.index c i ⟶ P.index c j ⋙ (onPoints ((qPoints b).map (P.rings.map f).op)).op :=
  Functor.whiskerLeft AsSmall.down
    (Functor.whiskerRight
      (slotTests c (P.rings.map f) (P.frame i) (P.frame j) (P.images f))
      (AsSmall.up ⋙ (opOpEquivalence _).inverse))

end Frames

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
