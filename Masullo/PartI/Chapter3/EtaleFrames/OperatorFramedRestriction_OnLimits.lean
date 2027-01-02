module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFramedRestriction_Simultaneous

/-!
# Restriction on diagrams of coefficients

Paper: Complete I.3.5.3.1, pp. 102–103. Compare the actual q-site complex to
limits of the simultaneously replaced family.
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

theorem limAllAdditive : (lim : (Δ₁ ⥤ I ⥤ M) ⥤ (I ⥤ M)).Additive :=
  preservesFiniteLimits_le_additiveFunctor _ _ _ inferInstance

theorem limTestAdditive : (lim : (Δ₁ ⥤ M) ⥤ M).Additive :=
  preservesFiniteLimits_le_additiveFunctor _ _ _ inferInstance

attribute [local instance] limAllAdditive limTestAdditive

/-- Limits over Δ₁ of the restricted resolution, computed index by index. -/
@[expose] def limRestricted : (lim.mapHomologicalComplex upZ).obj (P.restrictedAll c).obj ≅
    collectQ.obj (P.restricted c ⋙ lim.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι M) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => NatIso.ofComponents
      (fun i => limitObjIsoLimitCompEvaluation ((P.restrictedAll c).obj.X n) i)
      (fun f => limit_map_limitObjIsoLimitCompEvaluation_hom ((P.restrictedAll c).obj.X n) f))
    (fun n m _ => NatTrans.ext (funext fun i =>
      (limit_eval_natural ((P.restrictedAll c).obj.d n m) i).symm))

/-- Paper: BS Remark 16.16, p. 113. Restriction from the q-crystalline site to
every small nerve, followed by the simultaneous replacement. -/
@[expose] def restrictAll : collectQ.obj (P.rings ⋙ qComplex b) ⟶
    (lim.mapHomologicalComplex upZ).obj (P.injectiveAll c).obj :=
  collectQ.map (Functor.whiskerRight (P.restrictMap c) (CochainComplex.Plus.ι M)) ≫
    (P.limRestricted c).inv ≫ (lim.mapHomologicalComplex upZ).map (P.resolveAll c).hom


end Frames

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
