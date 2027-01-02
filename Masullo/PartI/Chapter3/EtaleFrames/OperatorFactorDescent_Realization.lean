module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFactorDescent_Incidence

/-!
# The actual arity-one products

Paper: Complete I.3.5.3.1, pp. 102–103. These are the products occurring in
the Čech family of envelopes, including the collapsed factors of empty intersections.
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
local notation "Src" => Factor.charts c ⋙ Marked.Boundary.source c

/-- Individual factors selected from the incidence diagram. -/
@[expose] def pieces : (labels s).Elementsᵒᵖ ⥤ CochainComplex M ℤ :=
  incidence s ⋙ (Src) ⋙ (Ev)

/-- The original family of products before totalization. -/
@[expose] def familyTerms : S × Δ ⥤ CochainComplex M ℤ :=
  indices s ⋙ envelopes c ⋙ (Ev)

/-- The singleton projections of the actual algebras are a product presentation. -/
@[expose] def realizeFamily : Presentation (labels s) (pieces c s) (familyTerms c s) where
  π i x := (Ev).map (project (Src) ((indices s).obj i) x)
  limit i := ChainAlgebra.productLevelIsLimit (factor (Src) ((indices s).obj i))
    (FintypeCat.of (Fin 1))
  comm _ _ := rfl

end Tuple

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
