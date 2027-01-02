module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFactorDescent_Realization

/-!
# The test on alternating cochains

Paper: Complete I.3.5.3.1, pp. 102–103. Pass to uncollapsed alternating
cochains using the two strict maps out of the same family of framed complexes.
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

/-- Every actual tuple, prior to the convention on empty intersections. -/
@[expose] def selectedFrames : Frames (labels s).Elementsᵒᵖ :=
  Frames.selected (incidence s)

theorem pass_alternating {i j : S} (f : i ⟶ j) :
    Pass (familyTerms c s) f ↔ Pass (products (labels s) ((selectedFrames s).alternating c)) f := by
  let P := labels s
  let A := selectedFrames s
  have hm := products_quasi P (Frames.toSelected c (incidence s))
    (fun x => Factor.toFactors_quasiIso c ((incidence s).obj x))
  have hn := products_quasi P (A.toAlternating c) (A.toAlternating_quasiIso c)
  exact (pass_presentation P (realizeFamily c s) f).trans
    ((pass_iff _ hm f).symm.trans (pass_iff _ hn f))

theorem alternating_bound (i : (labels s).Elementsᵒᵖ) :
    (((selectedFrames s).alternating c).obj i).IsStrictlyGE 0 := by
  change CochainComplex.IsStrictlyGE
    (((Masullo.ADIV.PrimeComparison.affineCochains W).obj
      (((selectedFrames s).nerves c).obj i)).extend ComplexShape.embeddingUpNat) 0
  infer_instance

end Tuple

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
