module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTotalRoof_Span

/-!
# The strict span before taking the Čech limit

Paper: Complete I.3.5.3.1, pp. 102–103. The middle diagram is the product of inverse images of the divided subalgebras in every degree. Both maps are natural for all changes of labels and all simplicial operators.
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



namespace ProductComparison

variable (R : CommRingCat.{0}) (μ : R) (U : Factor ⥤ (allowed μ).FullSubcategory)
local notation "v" => Functor.whiskerLeft U (universal μ)
local notation "q" => fun X => ready μ (U.obj X)
local notation "pos" => fun X => positive μ (U.obj X)

/-- The strict inverse image at all terms. -/
@[expose] def middle : Atlas × SimplexCategory ⥤ ChainAlgebra R :=
  terms (AlgebraRoof.Family.preimage μ (v) (pos))

/-- The first leg includes the preimage of the divided objects. -/
@[expose] def toSource : middle R μ U ⟶ terms (U ⋙ sources μ) :=
  Tuple.transform (AlgebraRoof.Family.left μ (v) (pos))

/-- The second leg evaluates integrally on the divided Witt objects. -/
@[expose] def toTarget : middle R μ U ⟶ terms (OperatorEmpty.target R μ U) :=
  Tuple.transform (AlgebraRoof.Family.right μ (v) (pos) (q))

theorem source_good : Rows.Good (toSource R μ U) :=
  transform_quasiIso (AlgebraRoof.Family.left μ (v) (pos))
    (fun X => AlgebraRoof.Family.weak μ (U.obj X))

theorem target_good (h : ∀ X, OperatorEmpty.works R μ (U.obj X)) :
    Rows.Good (toTarget R μ U) :=
  transform_quasiIso (AlgebraRoof.Family.right μ (v) (pos) (q)) h

end ProductComparison

end Principal.Tuple

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
