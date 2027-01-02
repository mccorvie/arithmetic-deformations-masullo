module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUncollapsed_Boundary

/-!
# The alternating complex on every frame

Paper: Complete I.3.5.3.1, pp. 102–103. The singleton comparison can be
made before any localization. The terms and the maps of the alternating complex
are those of the original envelopes.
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

local notation "RW" => CommRingCat.of (Ainf c)
local notation "Rel" => RelativeAlgebra.functor (Ainf c)
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of (Ainf c))

universe v u
namespace Frames

variable {J : Type u} [Category.{v} J] (P : Frames J)
open Masullo.ADIV.PrimeComparison HomologicalComplex BEPeriods NormalizedLimit
local notation "W" => Ainf c
local notation "M" => (ModuleCat (Ainf c) : Type 1)
local notation "e" => ComplexShape.embeddingUpNat

/-- Alternating cochains on the q-PD envelopes. -/
@[expose] def alternating : J ⥤ CochainComplex (ModuleCat.{0} W) ℤ :=
  P.nerves c ⋙ affineCochains W ⋙ (e).extendFunctor M

/-- The arity-one comparison at the level of actual diagrams. -/
@[expose] def toAlternating : P.complexes c ⟶ P.alternating c :=
  Functor.whiskerLeft (P.nerves c) (RelativeAlgebra.toAlternating W)

theorem toAlternating_quasiIso (j : J) : QuasiIso ((P.toAlternating c).app j) :=
  RelativeAlgebra.quasiIso_toAlternating_app W _

end Frames

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
