module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFramedRestriction_Site
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUncollapsed_Alternating

/-!
# Alternating cochains after lowering scalars

Paper: Complete I.3.5.3.1, pp. 102–103. At each index the underlying
cosimplicial module is the lift of the original framed nerve.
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

/-- The underlying cosimplicial modules. -/
@[expose] def nerveModules : I ⥤ CosimplicialObject (ModuleCat.{0} W) :=
  P.nerves c ⋙ (Functor.whiskeringRight _ _ _).obj (modules W)

/-- Alternating cochains on the whole family, in the scalar universe. -/
@[expose] def loweredAlternating : CochainComplex (I ⥤ Mw) ℕ :=
  ((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c)

theorem lowered_eval (i : I) :
    (genericReadΔ (I ⥤ M)).obj (P.raisedNerves c) ⋙ ((CategoryTheory.evaluation I M).obj i ⋙ qLower b) =
      (P.nerveModules c).obj i ⋙ U₁ := rfl

/-- Evaluation commutes with the alternating complex. -/
@[expose] def alternatingAt (i : I) :
    ((U₁).mapHomologicalComplex upN).obj
      ((alternatingCofaceMapComplex _).obj ((P.nerveModules c).obj i)) ≅
      (P.loweredAlternating c).asFunctor.obj i :=
  changeAltIso (U₁) ((P.nerveModules c).obj i) ≪≫
    eqToIso (congrArg (alternatingCofaceMapComplex Mw).obj (P.lowered_eval c i).symm) ≪≫
    (changeAltIso ((CategoryTheory.evaluation I M).obj i ⋙ qLower b)
      ((genericReadΔ (I ⥤ M)).obj (P.raisedNerves c))).symm


end Frames

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
