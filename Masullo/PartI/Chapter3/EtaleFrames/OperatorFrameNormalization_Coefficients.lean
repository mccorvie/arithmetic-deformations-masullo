module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFrameNormalization_Evaluation

/-!
# Alternating cochains and scalar extension

Paper: Complete I.3.5.3.1, pp. 102–103. Compare the termwise and simultaneous
alternating cochain complexes on the incidence diagram.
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

/-- The componentwise identifications respect all arrows, even those
changing the choice of chart and the simplex at the same time. -/
@[expose] def alternatingFamily :
    P.nerves c ⋙ affineCochains W ⋙ (U₁).mapHomologicalComplex upN ≅
      (P.loweredAlternating c).asFunctor :=
  NatIso.ofComponents (P.alternatingAt c) (by
    intro i j f
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

/-- Extend by zero after lifting to the coefficient universe. -/
def extendRaised :
    P.alternating c ⋙ (U₁).mapHomologicalComplex upZ ≅
      (P.loweredAlternating c).asFunctor ⋙ (emb).extendFunctor Mw :=
  Functor.isoWhiskerLeft (P.nerves c ⋙ affineCochains W)
    (NatIso.ofComponents (fun K => (U₁).mapExtendIso K emb)
      (fun f => (U₁).mapExtendIso_hom_naturality f emb) :
      (emb).extendFunctor _ ⋙ (U₁).mapHomologicalComplex upZ ≅
        (U₁).mapHomologicalComplex upN ⋙ (emb).extendFunctor Mw) ≪≫
    Functor.isoWhiskerRight (P.alternatingFamily c) ((emb).extendFunctor Mw)


end Frames

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
