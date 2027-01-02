module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorBoundary_Arrows

/-!
# The underlying modules at the adjoined chart vanish

Paper: Complete I.3.5.3.1, pp. 102–103. All levels of the source are zero. The same applies to the
subcomplexes defining the target, independently of the comparison.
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

namespace Marked

open Masullo.ADII.Scholze Masullo.ADII.Higher Masullo.Complete.EInfinity
open SSet SSet.HomotopyCategory AlgebraRoof.Family
open scoped Simplicial

attribute [local instance] good modelNonunit SplitEnvelope.frameEnvelopes
local notation "RW" => CommRingCat.of (Ainf c)
local notation "Rel" => RelativeAlgebra.functor (Ainf c)
local notation "μ" => BEPeriods.parameter c
local notation "ok" => allowed («R» := RW) μ

open AlgebraRoof OperatorSingleton
open Masullo.ADI.Scholze BEDecalage.Residue
open CategoryTheory.MonoidalClosed
open NormalizedLimit

local notation "Rf" => OperatorSingleton.realize (CommRingCat.of (Ainf c))
local notation "Ug" => AlgebraRoof.forget (CommRingCat.of (Ainf c))
local notation "L" => CategoryTheory.Functor.mapDerivedCategory (ModuleCat.uliftFunctor (Ainf c) :
  (ModuleCat (Ainf c) : Type 1) ⥤ (ModuleCat (Ainf c) : Type 2))
local notation "Base" => (forgetLists c ⋙ Unmarked.baseFunctor c)
local notation "Q₀" => DerivedCategory.Q

open OperatorDescent

namespace Boundary
local notation "pr" => WithTerminal.map (forgetLists c)
local notation "D₀" => TotalLoc.derivedAlgebras RW
local notation "Al" => OperatorRealization.algebras RW
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "Mk" => WithTerminal (Marked c)
local notation "Um" => WithTerminal (Unmarked c)
local notation "ι" => WithTerminal.incl

theorem modules_zero (A : ChainAlgebra RW)
    (h : IsZero ((ChainAlgebra.evaluation RW).obj A)) :
    IsZero ((readModules c).obj ((Rf).obj A)) :=
  (L).map_isZero (((Q₀).map_isZero h).of_iso ((OperatorSingleton.forgetIso RW).app A))

theorem source_zero : IsZero ((sourceModules c).obj .star) :=
  modules_zero c ((source c).obj .star) (OperatorEmpty.blank_zero RW)

theorem target_zero : IsZero ((targetModules c).obj .star) :=
  modules_zero c ((target c).obj .star) (OperatorEmpty.sublevel_zero RW
    (Levels.family (R := RW) μ (OperatorEmpty.terminal RW)) (FintypeCat.of (Fin 1)))

end Boundary

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
