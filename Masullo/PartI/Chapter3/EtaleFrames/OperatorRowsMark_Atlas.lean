module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsMark_Index

/-!
# The source marking on the entire atlas

Paper: Complete I.3.5.3.1, pp. 102–103. Use a small model to make one simultaneous comparison for all covers. Full faithfulness guarantees uniqueness with these components.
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

attribute [local instance] Atlas.essentiallySmall

/-- The independent q-site marking of the source of the total roof. -/
@[expose] def sourceMarking (e : CoverTaylorQData c) :
    (Atlas.underlying ⋙ qSections Qb : Atlas ⥤ DerivedCategory N) ≅ sourceTotal c :=
  Atlas.extendIso (sourceOn c Atlas.models e)

theorem sourceMarking_restrict (e : CoverTaylorQData c) :
    Functor.whiskerLeft Atlas.models (sourceMarking c e).hom =
      (sourceOn c Atlas.models e).hom :=
  Atlas.restrict_extendIso _

end Tuple

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
