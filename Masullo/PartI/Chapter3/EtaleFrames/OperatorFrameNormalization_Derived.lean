module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFrameNormalization_Coefficients

/-!
# Derived restriction of alternating cochains

Paper: Complete I.3.5.3.1, pp. 102–103. Compare the algebraic complex of
envelopes to q-crystalline cohomology as a single derived diagram.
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


open Masullo.ADIV.PrimeComparison
attribute [local instance] lowerAllLimits lowerAllColimits
local notation "Lw" => CategoryTheory.Functor.obj (Functor.whiskeringRight I M Mw) (qLower b)
local notation "U₁" => (ModuleCat.uliftFunctor W : (ModuleCat W : Type 1) ⥤ (ModuleCat W : Type 2))

/-- The alternating complexes after lifting and collection. -/
def alternatingIso :
    Q.obj (collectQ.obj (P.alternating c ⋙ (U₁).mapHomologicalComplex upZ)) ≅
      Q.obj (collectQ.obj (P.rings ⋙ qLowerComplex b)) :=
  Q.mapIso (collectQ.mapIso (P.extendRaised c)) ≪≫
    Q.mapIso (collectExtendIso (P.loweredAlternating c)).symm ≪≫
    Q.mapIso ((Lw).mapExtendIso (P.alternatingAll c) emb).symm ≪≫
    ((Lw).mapDerivedCategoryFactors.app ((P.alternatingAll c).extend emb)).symm ≪≫
    P.alternatingSite c


end Frames

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
