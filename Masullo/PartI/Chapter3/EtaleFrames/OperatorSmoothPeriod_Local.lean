module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSmoothPeriod_Values

/-!
# Local smallness of all maps of principal covers

Paper: Complete I.3.5.3.1, pp. 102–103. The large type of covers contains labels in an arbitrary small type. The morphisms between two given covers are selected by a ring map and a function on labels.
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


open Masullo.Complete.EInfinity

namespace Principal.Tuple

open Masullo.ADII.Higher SSet AlgebraRoof.Family
open scoped Simplicial

local notation "RW" => CommRingCat.of (Ainf c)
local notation "D₀" => TotalLoc.derivedAlgebras RW
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
open CechLimit OperatorDescent



theorem small_changes : LocallySmall.{0} Atlas where
  hom_small X Y := by
    let g : (X ⟶ Y) → (X.base ⟶ Y.base) × (Y.cover.ι → X.cover.ι) :=
      fun f => (f.ring, f.pick)
    refine small_of_injective (f := g) ?_
    intro f h e
    exact Atlas.ext (congrArg Prod.fst e) (congrFun (congrArg Prod.snd e))

end Principal.Tuple

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
