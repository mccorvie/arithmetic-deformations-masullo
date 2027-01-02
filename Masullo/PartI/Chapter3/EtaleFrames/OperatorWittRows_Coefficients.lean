module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsMark_Lift

/-!
# Strict diagrams of Kummer cochains and Witt coefficients

Paper: Complete I.3.5.3.1, pp. 102–103. The changes of marked charts act on actual complexes. The diagram laws use the specified restriction maps on units and on all powers of the nerve.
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

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [pp : PeriodPair c]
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

/-- Continuous cochains of the actual tower, before the shift to integer degrees. -/
@[expose] def edgeCochains : Marked c ⥤ CochainComplex M ℕ where
  obj X := CC X
  map {X Y} f := chartCochains c f.ring X.frame Y.frame X.units Y.units f.completed
  map_id X := chartCochains_id c X.frame X.units
  map_comp {X Y Z} f g :=
    (chartCochains_comp c f.ring g.ring X.frame Y.frame Z.frame X.units Y.units Z.units
      f.completed g.completed).symm

/-- All Witt power tests with their actual maps. -/
@[expose] def edgeNerves : Marked c ⥤ SimplexCategory ⥤ CommAlgCat.{0} (Ainf c) where
  obj X := @IntegralQPeriod.coefficients p _ c pp X.base (tests c X.frame X.units)
  map {X Y} f := nerveChange c f.ring X.frame Y.frame X.units Y.units f.completed
  map_id X := nerveChange_id c X.frame X.units
  map_comp {X Y Z} f g :=
    (nerveChange_comp c f.ring g.ring X.frame Y.frame Z.frame X.units Y.units Z.units
      f.completed g.completed).symm

/-- The cochains indexed by integer degrees on which to compute décalage. -/
@[expose] def edgePlain : Marked c ⥤ CochainComplex M ℤ :=
  edgeCochains c ⋙ ComplexShape.embeddingUpNat.extendFunctor M

/-- Complexes of the Witt power nerves, using the injection bar. -/
@[expose] def edgeBar : Marked c ⥤ CochainComplex M ℤ :=
  edgeNerves c ⋙ cochainsBE W ⋙ BEAlgebra.forget (CommRingCat.of W)

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
