module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorBoundary_Vanishing
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorBoundary_Extended

/-!
# Prescribed identifications on the extended marked diagrams

Paper: Complete I.3.5.3.1, pp. 102–103. Extend both ordinary endpoint identifications across the empty
chart. These are constructed from vanishing and the original maps alone.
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

open OperatorEmpty.Boundary

/-- q-crystalline sections extended by zero. -/
@[expose] def qFamily := padded (Unmarked.baseFunctor c ⋙ qSections Qb)

/-- Formal sections extended by zero. -/
@[expose] def formalFamily := padded (Unmarked.baseFunctor c ⋙ IntegralLift.formalFunctor c)

/-- The integral comparison with its unique value at the empty chart. -/
@[expose] def sectionMap : qFamily c ⟶ formalFamily c :=
  pad (unmarkedComparison c)

theorem q_at_star : IsZero (((pr) ⋙ qFamily c).obj .star) :=
  padded_zero (Unmarked.baseFunctor c ⋙ qSections Qb)

theorem formal_at_star : IsZero (((pr) ⋙ formalFamily c).obj .star) :=
  padded_zero (Unmarked.baseFunctor c ⋙ IntegralLift.formalFunctor c)

/-- The source marking uses only the envelope augmentation. -/
@[expose] def sourceMap : (pr) ⋙ qFamily c ⟶ sourceModules c :=
  fill (source_zero c) (sourceComparison c).hom

/-- The target marking comes from the Witt-to-formal map. -/
@[expose] def targetMap : targetModules c ⟶ (pr) ⋙ formalFamily c :=
  fill (formal_at_star c) (targetComparison c)

theorem source_isIso : IsIso (sourceMap c) :=
  @fill_isIso _ _ _ _ _ _ (source_zero c) (q_at_star c) (sourceComparison c).hom
    (sourceComparison c).isIso_hom

theorem target_isIso (h : IsIso (targetComparison c)) : IsIso (targetMap c) :=
  @fill_isIso _ _ _ _ _ _ (formal_at_star c) (target_zero c) (targetComparison c) h

end Boundary

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
