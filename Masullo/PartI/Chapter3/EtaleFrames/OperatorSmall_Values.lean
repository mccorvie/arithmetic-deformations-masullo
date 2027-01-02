module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSmall_Functor
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorBoundary_Extended

/-!
# Values on actual charts under the collapse

Paper: Complete I.3.5.3.1, pp. 102–103. Any diagram that vanishes on empty completions agrees
objectwise with its extension from the nonempty part.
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

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
local notation "Qb" => QBase.period c


open Masullo.Complete.EInfinity

namespace SmallCharts

variable {J : Type 1} [SmallCategory J] (V : J ⥤ smoothZ.FullSubcategory)
  (H : ∀ j, VerySmallFrame (V.obj j).obj)
local notation "Um" => WithTerminal (Unmarked c)
local notation "inc" => WithTerminal.incl

open OperatorEmpty.Boundary

variable {E : Type*} [Category* E] [HasZeroObject E] (F : smoothZ.FullSubcategory ⥤ E)
local notation "Pad" => padded (Unmarked.baseFunctor c ⋙ F)

/-- The precise vanishing condition on the geometric diagram. -/
@[expose] def Vanishes : Prop :=
  ∀ A : smoothZ.FullSubcategory, Subsingleton ((qTarget Qb).obj A) → IsZero (F.obj A)

theorem pad_vanishes (x : J) (h : ¬Nontrivial ((qTarget Qb).obj (V.obj x))) :
    IsZero ((Pad).obj (node c V H x)) := by
  rw [node_empty c V H x h]
  exact padded_zero _

/-- At a nonempty chart this is the original value. At an empty chart use
the unique isomorphism between zero objects. -/
@[expose] def value (k : Vanishes c F) (x : J) :
    F.obj (V.obj x) ≅ (Pad).obj (node c V H x) :=
  if h : Nontrivial ((qTarget Qb).obj (V.obj x)) then
    (Pad).mapIso (eqToIso (node_of c V H x h).symm)
  else (k (V.obj x) (not_nontrivial_iff_subsingleton.mp h)).iso (pad_vanishes c V H F x h)

theorem value_live (k : Vanishes c F) (x : J)
    (h : Nontrivial ((qTarget Qb).obj (V.obj x))) :
    (value c V H F k x).hom = (Pad).map (eqToHom (node_of c V H x h).symm) := by
  erw [value, dite_eq_left h]
  rfl

end SmallCharts

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
