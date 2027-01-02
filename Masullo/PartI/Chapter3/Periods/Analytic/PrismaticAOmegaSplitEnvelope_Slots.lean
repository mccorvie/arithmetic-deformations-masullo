module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaSplitEnvelope_Envelope
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredPeriodLabels
public import Masullo.PartI.Chapter3.Periods.Analytic.CompletedUnitsLaurentPresentation_Algebra

/-!
# Removing exactly the padded slots from a regular chart

Paper: Complete I.3.5.3.1–2, pp. 102–104. Use the original copy of each unit as its designated slot, repeat the labels of the étale coordinates, and fill the stabilizing slots with one.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.SplitEnvelope

open Masullo.ADII Masullo.ADII.Scholze
open scoped Classical

open CategoryTheory Opposite TauCeti TauCeti.Perfectoid
open scoped TensorProduct NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
local notation "B" => QBase.period c

open DirectComparison.Starred.Frame
variable {E : smoothZ.FullSubcategory} {F : VerySmallFrame E.obj} (D : Stabilized F)
local notation "r" => VerySmallFrame.d F + Finset.card (VerySmallFrame.units F)
local notation "P" => framePolynomial B F
local notation "Q" => present c D.q E (JacksonLog.fibre E)

/-- Every label before stabilization has a specified slot among the units. -/
def location (F : VerySmallFrame E.obj) (i : Fin (F.d + F.units.card)) : Fin F.units.card :=
  F.units.equivFin ⟨labels F i, labels_mem F i⟩

theorem location_right (F : VerySmallFrame E.obj) (j : Fin F.units.card) :
    location F (Fin.natAdd F.d j) = j := by
  apply F.units.equivFin.symm.injective
  apply Subtype.ext
  rw [location, Equiv.symm_apply_apply]
  exact labels_right F j

theorem location_coord (i : Fin (r)) :
    (Q).coord B E (Fin.castAdd D.e i) = (P).coord B E (location F i) := by
  rw [present_coord, D.label_left, framePolynomial_coord, location, Equiv.symm_apply_apply]
  rfl

theorem unit_coord (j : Fin D.e) :
    (Q).coord B E (Fin.natAdd (r) j) = 1 := by
  rw [present_coord, D.label_right]
  exact map_one (integralInput B E)

/-- The designated inclusion is split before passing to any test. -/
def stabilizedPadding : Padding (P) (Q) where
  slot j := Fin.castAdd D.e (Fin.natAdd F.d j)
  fromSlot := Fin.addCases (fun i => some (location F i)) (fun _ => none)
  left j := by erw [Fin.addCases_left, location_right F j]
  coord j := by
    induction j using Fin.addCases with
    | left i =>
      rw [Fin.addCases_left]
      exact location_coord c D i
    | right k =>
      rw [Fin.addCases_right]
      exact unit_coord c D k

end Masullo.Foundations.PrismaticSite.AOmega.SplitEnvelope
