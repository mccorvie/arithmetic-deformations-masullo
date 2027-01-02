module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorWittRows_Coefficients

/-!
# The two natural maps to the divided bar

Paper: Complete I.3.5.3.1, pp. 102–103. The zigzag is on chain complexes, so it can be used before taking products and derived sections.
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

/-- Change of complexes from continuous cochains to the Witt bar. -/
@[expose] def edgeToBar : edgePlain c ⟶ edgeBar c where
  app X := powerPath c X.frame X.units
  naturality {X Y} f :=
    (powerPath_change c f.ring X.frame Y.frame X.units Y.units f.completed).symm

/-- The divided cochains of a marked Kummer chart. -/
@[expose] def edgePairs : Marked c ⥤ CochainComplex M ℤ := edgePlain c ⋙ (η₀)

/-- The common endpoint of the two maps. -/
@[expose] def edgeDividedBar : Marked c ⥤ CochainComplex M ℤ := edgeBar c ⋙ (η₀)

/-- The leg from the divided cochains of the tower. -/
@[expose] def pairsToBar : edgePairs c ⟶ edgeDividedBar c :=
  Functor.whiskerRight (edgeToBar c) (η₀)

theorem pairsToBar_quasi (X : Marked c) : QuasiIso ((pairsToBar c).app X) :=
  powerPath_eta_quasiIso c X.frame X.units

/-- The leg from the singleton evaluation of the divided positive algebra. -/
@[expose] def dividedToBar : dividedPowers c ⋙ (Ev) ⟶ edgeDividedBar c where
  app X := Levels.dividedPath c X.frame X.units
  naturality {X Y} f :=
    dividedPath_change c f.ring X.frame Y.frame X.units Y.units f.completed

theorem dividedToBar_quasi (X : Marked c) : QuasiIso ((dividedToBar c).app X) :=
  Levels.dividedPath_quasiIso c X.frame X.units

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
