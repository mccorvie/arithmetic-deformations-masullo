module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFactorDescent_Alternating

/-!
# A refinement test on actual q-crystalline sections

Paper: Complete I.3.5.3.1, pp. 102–103. Replace the nonnegative alternating
cochains in a family of covers by a single q-site diagram before totalization.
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

/-- The individual q-site complexes for the entire incidence category. -/
@[expose] def qPieces : (labels s).Elementsᵒᵖ ⥤ CochainComplex N ℤ :=
  incidence s ⋙ Factor.rings ⋙ qLowerComplex Qb

/-- Degreewise products of the actual q-site complexes. -/
@[expose] def qTerms : S × Δ ⥤ CochainComplex N ℤ :=
  products (labels s) (qPieces c s)

/-- The derived limit functor for the Čech direction. -/
@[expose] def compute (c : Cyclo p) :
    (SimplexCategory ⥤ CochainComplex (ModuleCat.{1} (Ainf c)) ℤ) ⥤
      DerivedCategory (ModuleCat.{1} (Ainf c)) :=
  collectQ ⋙ Q ⋙ coverDerivedLimit SimplexCategory (Ainf c)

theorem pass_site {i j : S} (f : i ⟶ j) :
    Pass (familyTerms c s) f ↔
      IsIso ((compute c).map ((CategoryTheory.Functor.curry.obj (qTerms c s)).map f)) :=
  (pass_alternating c s f).trans
    (pass_products (labels s) (T := (selectedFrames s).alternating c) (V := qPieces c s)
      (labels_finite s) (alternating_bound c s) ((selectedFrames s).alternatingIso c) f)

end Tuple

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
