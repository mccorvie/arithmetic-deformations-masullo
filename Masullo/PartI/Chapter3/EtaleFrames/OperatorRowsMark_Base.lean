module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsMark_Source

/-!
# The principal Čech marking

Paper: Complete I.3.5.3.1, pp. 102–103. The base enters by its own localization maps on the principal charts. The invertibility theorem uses the actual coherent q-site cover comparison.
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

local notation "Cury" => CategoryTheory.Functor.curry
local notation "ReadRows" => Holim.totalFunctor W SimplexCategory ⋙
  Q ⋙ CategoryTheory.Functor.mapDerivedCategory (U)

/-- The specified Čech augmentation is invertible over all parameters. -/
@[expose] def markByBase (e : CoverTaylorQData c) :
    ((Cury).obj (baseTerms c s) ⋙ compute c) ≅ ((Cury).obj (familyTerms c s) ⋙ ReadRows) := by
  let u := Functor.whiskerRight ((Cury).map (augment c s)) (compute c)
  have : ∀ i, IsIso (u.app i) := computes c s e
  have := NatIso.isIso_of_isIso_app u
  exact asIso u ≪≫ (markEnvelopes c s).symm

end Tuple

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
