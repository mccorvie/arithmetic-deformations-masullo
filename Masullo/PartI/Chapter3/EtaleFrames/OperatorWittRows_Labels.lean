module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorWittRows_Empty

/-!
# Divided Witt complexes on intersections of framed opens

Paper: Complete I.3.5.3.1, pp. 102–103. Take the singleton projections of the divided Witt algebras and compare to the corresponding Kummer cochains for each tuple of the cover.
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

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
local notation "Qb" => QBase.period c


open Masullo.ADII.Scholze Masullo.ADII.Higher Masullo.Complete.EInfinity
open Masullo.ADI.Scholze
open scoped Simplicial
attribute [local instance] SplitEnvelope.frameEnvelopes

namespace Principal


namespace Tuple

open CechLimit CechLimit.Labelled DerivedCategory Holim

variable {S : Type} [SmallCategory S] (s : S ⥤ Atlas)

local notation "Δ" => SimplexCategory
local notation "W" => Ainf c
local notation "M" => (ModuleCat (Ainf c) : Type 1)
local notation "N" => (ModuleCat (Ainf c) : Type 2)
local notation "U" => (ModuleCat.uliftFunctor W : M ⥤ N)
local notation "Z" => ComplexShape.up ℤ
local notation "RW" => CommRingCat.of W
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of W)
local notation "Tgt" => Factor.charts c ⋙ Marked.Boundary.target c
open OperatorEmpty.Boundary
local notation "OnLabels" => incidence s ⋙ Factor.charts c
local notation "Shift" => CategoryTheory.Functor.mapHomologicalComplex (U) (ComplexShape.up ℤ)

local notation "Cury" => CategoryTheory.Functor.curry
local notation "ReadRows" => Holim.totalFunctor W SimplexCategory ⋙
  Q ⋙ CategoryTheory.Functor.mapDerivedCategory (U)


/-- The individual complexes of factors in the target. -/
@[expose] def dividedPieces : (labels s).Elementsᵒᵖ ⥤ CochainComplex M ℤ :=
  incidence s ⋙ (Tgt) ⋙ (Ev)

/-- The family of algebras at the target of the roof, read at a singleton. -/
@[expose] def dividedTerms : S × Δ ⥤ CochainComplex M ℤ :=
  indices s ⋙ dividedWitt c ⋙ (Ev)

/-- The given projections exhibit the categorical product at every tuple degree. -/
@[expose] def realizeDivided : Presentation (labels s) (dividedPieces c s) (dividedTerms c s) where
  π i x := (Ev).map (project (Tgt) ((indices s).obj i) x)
  limit i := ChainAlgebra.productLevelIsLimit (factor (Tgt) ((indices s).obj i))
    (FintypeCat.of (Fin 1))
  comm _ _ := rfl

/-- The diagram of continuous cochains of all marked intersections, with décalage. -/
@[expose] def pairPieces : (labels s).Elementsᵒᵖ ⥤ CochainComplex M ℤ :=
  (OnLabels) ⋙ padded (Marked.edgePairs c)

/-- An intermediate diagram using the injection bar on Witt coefficients. -/
@[expose] def barPieces : (labels s).Elementsᵒᵖ ⥤ CochainComplex M ℤ :=
  (OnLabels) ⋙ padded (Marked.edgeDividedBar c)

/-- The projection to the divided injection bar. -/
@[expose] def dividedLeg : dividedPieces c s ⟶ barPieces c s :=
  Functor.whiskerLeft (OnLabels) (Marked.allToBar c)

/-- The leg from the continuous cochains, applying décalage before the map of diagrams. -/
@[expose] def pairLeg : pairPieces c s ⟶ barPieces c s :=
  Functor.whiskerLeft (OnLabels) (pad (Marked.pairsToBar c))

end Tuple

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
