module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorWittRows_Bound

/-!
# Extension of the Witt comparison over empty intersections

Paper: Complete I.3.5.3.1, pp. 102–103. Both legs remain quasi-isomorphisms when the empty chart is included. The zero object at the added point is checked before passage to the derived category.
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

namespace Marked

attribute [local instance] good modelNonunit

open BEDecalage.Residue HomologicalComplex Masullo.ADI.Scholze BEPeriods
open DirectComparison DirectComparison.Refinement OperatorEmpty.Boundary
open Limits WithTerminal

local notation "W" => Ainf c
local notation "RW" => CommRingCat.of W
local notation "M" => (ModuleCat (Ainf c) : Type 1)
local notation "μ" => BEPeriods.parameter c
local notation "e" => ComplexShape.embeddingUpNat
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of W)
local notation "η₀" => etaComplex («R» := Ainf c) (BEPeriods.parameter c)
local notation "CC" X:max => continuousCochains c (EnlargedKummer.coeff c (Marked.frame X))
  (periodUnits c (Marked.frame X) (Marked.units X))

/-- Singleton of the divided Witt algebra, with its actual extra point. -/
@[expose] def allDivided : WithTerminal (Marked c) ⥤ CochainComplex M ℤ :=
  Boundary.target c ⋙ (Ev)

/-- Compare the actual divided algebra on all intersections to the zero-padded bar. -/
@[expose] def allToBar : allDivided c ⟶ padded (edgeDividedBar c) :=
  fill (padded_zero (edgeDividedBar c)) (dividedToBar c)

theorem allToBar_quasi (X : WithTerminal (Marked c)) : QuasiIso ((allToBar c).app X) := by
  cases X with
  | of x => exact dividedToBar_quasi c x
  | star =>
    have h : IsZero ((allDivided c).obj .star) :=
      OperatorEmpty.sublevel_zero RW
        (Levels.family (R := RW) μ (OperatorEmpty.terminal RW)) (FintypeCat.of (Fin 1))
    have : IsIso ((allToBar c).app .star) :=
      h.isIso (padded_zero (edgeDividedBar c)) _
    infer_instance

theorem allPairs_quasi (X : WithTerminal (Marked c)) :
    QuasiIso ((pad (pairsToBar c)).app X) := by
  cases X with
  | of x => exact pairsToBar_quasi c x
  | star =>
    have : IsIso ((pad (pairsToBar c)).app .star) :=
      (padded_zero (edgePairs c)).isIso (padded_zero (edgeDividedBar c)) _
    infer_instance

theorem allPairs_bound (X : WithTerminal (Marked c)) :
    ((padded (edgePairs c)).obj X).IsStrictlyGE 0 := by
  cases X with
  | of x => exact edgePairs_bound c x
  | star =>
    exact (CochainComplex.isStrictlyGE_iff _ _).mpr fun i _ =>
      (HomologicalComplex.eval M _ i).map_isZero (padded_zero (edgePairs c))

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
