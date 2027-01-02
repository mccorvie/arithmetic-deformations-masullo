module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFactorDescent_Base

/-!
# Augmentation by q-crystalline sections

Paper: Complete I.3.5.3.1, pp. 102–103. The augmentation commutes with all
arrows of the parameter and all ordinal operators.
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

/-- Component of the augmentation at one ordinal and one cover. -/
@[expose] def start (i : S × Δ) : (baseTerms c s).obj i ⟶ (qTerms c s).obj i :=
  Pi.lift (entry c s i)

theorem start_proj (i : S × Δ) (x : (labels s).obj (op i)) :
    start c s i ≫ proj (labels s) (qPieces c s) i x = entry c s i x :=
  Pi.lift_comp_π _ _

/-- A map of strict product diagrams. -/
@[expose] def augment : baseTerms c s ⟶ qTerms c s where
  app := start c s
  naturality i j f := by
    change (baseTerms c s).map f ≫ start c s j =
      start c s i ≫ along (labels s) (qPieces c s) f
    apply Labelled.ext (labels s) (qPieces c s)
    intro y
    erw [Category.assoc, Category.assoc, start_proj c s j y,
      along_proj (labels s) (qPieces c s) f _ y rfl, ← Category.assoc,
      start_proj c s i ((labels s).map f.op y)]
    exact entry_square c s f y

end Tuple

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
