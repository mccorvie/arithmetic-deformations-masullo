module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFactorDescent_Descent
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechInvariance_Criterion

/-!
# A single test for independent choice of cover

Paper: Complete I.3.5.3.1, pp. 102–103. The comparison on coherent
algebras only requires the geometric augmentation for an individual cover in a pair.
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

/-- It suffices to use a diagram of two covers at a time. -/
@[expose] def PrincipalDescent : Prop :=
  ∀ ⦃X Y : Atlas⦄ (f : X ⟶ Y), OperatorDescent.OverId Atlas.projection f →
    ComputesBase c (ComposableArrows.mk₁ f)

theorem refinement_of_descent (h : PrincipalDescent c) : RefinementTest c := by
  intro X Y f hf
  let u : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  exact pass_of_descent c (ComposableArrows.mk₁ f) (h f hf) u hf

end Tuple

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
