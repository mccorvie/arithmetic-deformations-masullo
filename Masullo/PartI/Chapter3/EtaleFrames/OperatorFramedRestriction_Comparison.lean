module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFramedRestriction_AtTest

/-!
# Restriction in the derived category of diagrams

Paper: Complete I.3.5.3.1, pp. 102–103. Detect a quasi-isomorphism by evaluating
the single map on the full family of tests.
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


open AlgebraicTopology ChartSite.NormalizedLimit
open Masullo.Foundations.PrismaticSite.CoherentLimit

local notation "Mw" => (ModuleCat W : Type 2)
local notation "emb" => ComplexShape.embeddingUpNat
local notation "upN" => ComplexShape.up ℕ
local notation "upZ" => ComplexShape.up ℤ

attribute [local instance] limAllAdditive limTestAdditive

/-- Paper: BS Remark 16.16, p. 113. After lowering scalars, restriction to all the
small nerves is a quasi-isomorphism of complexes of diagrams. -/
theorem restrictAll_quasiIso :
    QuasiIso ((((Functor.whiskeringRight I M Mw).obj (qLower b)).mapHomologicalComplex upZ).map
      (P.restrictAll c)) := by
  rw [HomologicalComplex.quasiIso_iff_evaluation]
  intro i
  have h := P.restrict_quasiIso c i
  have key : QuasiIso (((qLower b).mapHomologicalComplex upZ).map
      ((((CategoryTheory.evaluation I M).obj i).mapHomologicalComplex upZ).map (P.restrictAll c))) := by
    rw [P.restrictAll_eval c i]
    erw [Functor.map_comp]
    exact (quasiIso_iff_comp_right _ _).mpr h
  exact key


end Frames

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
