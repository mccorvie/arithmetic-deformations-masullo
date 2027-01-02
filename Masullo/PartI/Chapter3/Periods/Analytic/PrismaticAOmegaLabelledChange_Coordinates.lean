module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaLabelledChange_Slots
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredFrameLarger
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaSplitEnvelope_Slots

/-!
# From the frame list to a stabilized list

Paper: Complete I.3.5.3.1, pp. 102–103. Select one copy of each original unit. The selected roots become precisely the completed unit slots, even if some images coincide.
-/

public section
noncomputable section


namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame

open CategoryTheory Masullo.ADII Masullo.ADII.Affine MvPolynomial
open scoped TensorProduct

local notation "S" => Polynomial ℤ
open TauCeti TauCeti.Perfectoid KummerTorus EtaleKummerTower EnlargedKummer
open scoped NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
local notation "d" => VerySmallFrame.d F
local notation "m" => Finset.card (VerySmallFrame.units F)
local notation "l"  => p.val
local notation "O" => 𝒪[Cyclo.C c]
local notation "b" => coeff c F
local notation "V" => units c F
local notation "U" => frameUnits c F
local notation "T" => Completed c b V
local notation "B" => Completed c b U
local notation "W" => WittVector l (PreTilt T l)
local notation "W₀" => WittVector l (PreTilt O l)
open TopRep PeriodChart Masullo.ADII.ToricPresentation
attribute [local instance] affineTensorSigns scalarTopology scalarDiscrete wNerve rNerve towerAlgebra
variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (units c F))]
attribute [local instance] coordinateNonunit integralPerfectoid
local notation "G₁" => gamma l d O
local notation "G₂" => gamma l (d+m) O

open GlobalComparison
variable (s : Set.Ici (F.completedUnits (.period c)))
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
local notation "Z" => periodUnits c F s
local notation "G₃" => gamma l s.val.card O
local notation "K₃" => kummerRepresentation c b Z
local notation "W₃" => WittVector l (PreTilt (Completed c b Z) l)
local notation "τ" => project c (location c F s)
open IntegralQPeriod
local notation "Qb" => QBase.period c

theorem location_right (i : Fin F.units.card) :
    location c F s (Fin.natAdd F.d i) = integralSlot Qb F s i := by
  apply s.val.equivFin.symm.injective
  apply Subtype.ext
  apply Units.ext
  exact (location_right_val c F s i).trans
    ((framePolynomial_coord Qb F i).symm.trans (integralSlot_val Qb F s i).symm)

theorem largerWitt_teich (i : Fin (d+m)) :
    largerWitt c F s (towerTeich c b V i) =
      normalizedTeich c b Z (location c F s i) := by
  have he : toLarger c F s =
      EnlargedKummer.reindex c b V Z (location c F s) (location_val c F s) := by
    apply TowerMap.ext_roots
    intro n j
    rw [larger_root, reindex_root]
  rw [largerWitt_period, he, reindex_teich, towerTeich_ofRoots]
  rfl

open Masullo.ADII.Scholze
variable (D : Stabilized F)
local notation "P" => framePolynomial Qb F
local notation "Q" => present c D.q E (JacksonLog.fibre E)

/-- The marked inclusion of the generating list into the stabilized presentation. -/
@[expose] def positions : IntegralLift.Positions (P) (Q) where
  slot j := Fin.castAdd D.e (Fin.natAdd F.d j)
  coord j := (SplitEnvelope.location_coord c D (Fin.natAdd F.d j)).trans
    (congrArg ((P).coord Qb E) (SplitEnvelope.location_right F j))

theorem value_slot (j : Fin F.units.card) :
    largerWitt c F s (D.value c ((positions c F D).slot j)) =
      normalizedTeich c b Z (integralSlot Qb F s j) := by
  refine (congrArg (largerWitt c F s) (D.value_left c (Fin.natAdd F.d j))).trans ?_
  exact (largerWitt_teich c F s _).trans
    (congrArg (normalizedTeich c b Z) (location_right c F s j))

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame
