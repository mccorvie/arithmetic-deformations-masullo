module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsMark_Products
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTupleDescent_Descent

/-!
# Marking the envelope diagrams before the augmentation

Paper: Complete I.3.5.3.1, pp. 102–103. At each intersection use the actual collapse to the chosen factor and the map to alternating cochains. This retains the Čech and atlas maps at once.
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

/-- The envelope totalization compared with the derived limit of the actual q-site terms. -/
@[expose] def markEnvelopes :
    ((Cury).obj (familyTerms c s) ⋙ ReadRows) ≅ ((Cury).obj (qTerms c s) ⋙ compute c) := by
  let P := labels s
  let A := selectedFrames s
  let m := Frames.toSelected c (incidence s)
  have hm := products_quasi P m (fun x => Factor.toFactors_quasiIso c ((incidence s).obj x))
  have hn := products_quasi P (A.toAlternating c) (A.toAlternating_quasiIso c)
  exact stable (realizeFamily c s).iso.hom (fun _ => inferInstance) ≪≫
    (stable (productMap P m) hm).symm ≪≫ stable (productMap P (A.toAlternating c)) hn ≪≫
    markProducts P (T := A.alternating c) (V := qPieces c s) (labels_finite s)
      (alternating_bound c s) (A.alternatingIso c)

end Tuple

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
