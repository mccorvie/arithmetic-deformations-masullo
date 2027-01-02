module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTotalRoof_Square

/-!
# Identifying the underlying arrow after the change of universe

Paper: Complete I.3.5.3.1, pp. 102–103. Both endpoint identifications act on the explicit integral fraction. The comparison commutes with pullback on all principal covers.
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



local notation "μ" => BEPeriods.parameter c
local notation "U" => Factor.evaluations c
local notation "Ind" => Atlas × SimplexCategory
local notation "δ" => Rows.derived RW Atlas SimplexCategory

local notation "L" => CategoryTheory.Functor.mapDerivedCategory (ModuleCat.uliftFunctor (Ainf c) :
  (ModuleCat (Ainf c) : Type 1) ⥤ (ModuleCat (Ainf c) : Type 2))
local notation "Big" => DerivedCategory (ModuleCat (Ainf c) : Type 2)
local notation "Sm" => ULiftHom smoothZ.FullSubcategory
local notation "P" => Atlas.projection
local notation "Ex" => Rows.Realization Atlas.projection (toEnvelope c) (toWitt c)

/-- The envelope complexes over the category of all covers. -/
@[expose] def sourceTotal : Atlas ⥤ Big :=
  (δ).obj (envelopes c) ⋙ (L)

/-- The divided Witt complexes over the category of all covers. -/
@[expose] def targetTotal : Atlas ⥤ Big :=
  (δ).obj (dividedWitt c) ⋙ (L)

/-- Apply the same change of universe to the actual fraction. -/
@[expose] def strictComparison : sourceTotal c ⟶ targetTotal c :=
  Functor.whiskerRight (totalComparison c) (L)

variable (t : Rows.Realization Atlas.projection (toEnvelope c) (toWitt c))

/-- The ordinary derived arrow underlying the coherent comparison on smooth rings. -/
@[expose] def smoothComparison :
    OperatorSingleton.read t.descent.source ⋙ AlgebraRoof.forget RW ⋙ (L) ⟶
      OperatorSingleton.read t.descent.target ⋙ AlgebraRoof.forget RW ⋙ (L) :=
  Functor.whiskerRight (Rows.readOver t.descent.arrow) (L)

theorem smooth_square :
    Nonempty (Arrow.mk (strictComparison c) ≅ Arrow.mk
      (Functor.whiskerLeft Atlas.projection (smoothComparison c t))) :=
  Rows.under Atlas.projection (toEnvelope c) (toWitt c) t (good_envelope c) (L)

end Principal.Tuple

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
