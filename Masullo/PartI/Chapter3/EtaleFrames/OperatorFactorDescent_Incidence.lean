module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFactorDescent_Transfer

/-!
# Small families of covers and ordinal changes

Paper: Complete I.3.5.3.1, pp. 102–103. A small family of covers selects a
small incidence diagram of actual Čech factors.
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

/-- The pair of a cover and an ordinal, for a small parameter family. -/
@[expose] def indices : S × Δ ⥤ Atlas × Δ := s.prod (𝟭 _)

/-- The contravariant finite sets of ordered tuples. -/
@[expose] def labels : (S × Δ)ᵒᵖ ⥤ Type where
  obj j := Label ((indices s).obj j.unop)
  map f := ↾(pull ((indices s).map f.unop))
  map_id j := by
    apply ConcreteCategory.hom_ext
    intro x
    change pull ((indices s).map (𝟙 j.unop)) x = x
    rw [(indices s).map_id]
    exact pull_id _
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    change pull ((indices s).map (g.unop ≫ f.unop)) x =
      pull ((indices s).map g.unop) (pull ((indices s).map f.unop) x)
    rw [(indices s).map_comp]
    exact pull_comp _ _ _

theorem labels_finite (i : S × Δ) : Finite ((labels s).obj (op i)) :=
  inferInstanceAs (Finite (Label ((indices s).obj i)))

/-- Projection of the small diagram to the full category of labelled intersections. -/
@[expose] def incidence : (labels s).Elementsᵒᵖ ⥤ Factor where
  obj x := ⟨(indices s).obj x.unop.obj.unop, x.unop.val⟩
  map f := ⟨(indices s).map f.unop.hom.unop, f.unop.map_val⟩
  map_id x := Factor.Change.ext ((indices s).map_id x.unop.obj.unop)
  map_comp f g := Factor.Change.ext ((indices s).map_comp f.unop.hom.unop g.unop.hom.unop)

end Tuple

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
