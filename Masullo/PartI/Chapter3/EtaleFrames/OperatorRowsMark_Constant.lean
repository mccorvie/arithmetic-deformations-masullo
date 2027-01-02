module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsMark_Terminal

/-!
# Recovering the complex of the base from the constant row

Paper: Complete I.3.5.3.1, pp. 102–103. The terminal ordinal contracts the constant Čech diagram. Evaluation at every parameter gives the usual identity on each term.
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

local notation "A" => Atlas.underlying ⋙ qLowerComplex Qb
local notation "Const" => (CategoryTheory.Functor.const Δ :
  CochainComplex N ℤ ⥤ Δ ⥤ CochainComplex N ℤ)

/-- The base diagram, naturally in the whole family. -/
@[expose] def repeatBase : (s ⋙ (A) ⋙ Const) ≅ (Cury).obj (baseTerms c s) :=
  NatIso.ofComponents (sourceIso c s) (by
    intro i j f
    ext1 n
    change (qLowerComplex Qb).map (Atlas.underlying.map (s.map f)) ≫ 𝟙 _ =
      𝟙 _ ≫ (qLowerComplex Qb).map (Atlas.underlying.map (s.map f))
    rw [Category.comp_id, Category.id_comp])

/-- The comparison from the actual q-sections to the constant Čech row. -/
@[expose] def markConstant :
    (s ⋙ Atlas.underlying ⋙ qSections Qb) ≅
      ((Cury).obj (baseTerms c s) ⋙ compute c) :=
  Functor.isoWhiskerLeft (s ⋙ Atlas.underlying) (qLowerComplexIso Qb).symm ≪≫
    Functor.isoWhiskerLeft (s ⋙ (A)) (Restriction.repeatIso W SimplexCategory.isTerminalZero) ≪≫
    Functor.isoWhiskerRight (repeatBase c s) (compute c)

end Tuple

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
