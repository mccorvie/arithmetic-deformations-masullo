module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFactorDescent_Sites

/-!
# Augmenting the whole diagram by the base rings

Paper: Complete I.3.5.3.1, pp. 102–103. The q-site arrow used on each
label is restriction along the actual map to the principal localization.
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

/-- The base complex repeated in each degree. -/
@[expose] def baseTerms : S × Δ ⥤ CochainComplex N ℤ :=
  CategoryTheory.Prod.fst _ _ ⋙ s ⋙ Atlas.underlying ⋙ qLowerComplex Qb

/-- The projection of the augmentation to one factor. -/
@[expose] def entry (i : S × Δ) (x : (labels s).obj (op i)) :
    (baseTerms c s).obj i ⟶ (qPieces c s).obj (node (labels s) i x) :=
  (qLowerComplex Qb).map (Factor.baseMap.app ((incidence s).obj (node (labels s) i x)))

theorem entry_square {i j : S × Δ} (f : i ⟶ j) (y : (labels s).obj (op j)) :
    (baseTerms c s).map f ≫ entry c s j y =
      entry c s i ((labels s).map f.op y) ≫
        (qPieces c s).map (Labelled.edge (labels s) f (y := y) rfl) := by
  let u := (incidence s).map (Labelled.edge (labels s) f (y := y) rfl)
  let G := qLowerComplex Qb
  exact (G.map_comp _ _).symm.trans
    ((congrArg G.map (Factor.baseMap.naturality u)).trans (G.map_comp _ _))

end Tuple

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
