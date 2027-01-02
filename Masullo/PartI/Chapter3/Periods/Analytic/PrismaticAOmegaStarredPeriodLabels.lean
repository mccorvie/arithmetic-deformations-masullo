module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredRegularLift
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredVertexMap
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredLabels

/-!
# Teichmüller lifts of the stabilized labels

Paper: Complete, I.3.5.3.1, p. 102. Every old variable keeps its
specified Teichmüller lift. An added variable has the lift one.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Stabilized

open CategoryTheory TauCeti TauCeti.Perfectoid Masullo.ADII Masullo.ADII.Affine
open KummerTorus EtaleKummerTower EnlargedKummer MvPolynomial
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} {F : VerySmallFrame E.obj} (D : Stabilized F)
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (units c F))]
local notation "r" => VerySmallFrame.d F + Finset.card (VerySmallFrame.units F)
local notation "b" => coeff c F
local notation "V" => units c F
local notation "T" => Completed c b V
local notation "W" => WittVector p.val (PreTilt T p.val)
local notation "φ" => JacksonLog.fibre E
local notation "L" => periodLabel D.q E φ
attribute [local instance] integralPerfectoid

theorem label_residue (j : Fin ((r) + D.e)) : L j = residue F (D.T.ε (X j)) := by
  change (JacksonLog.fibre E) (Ideal.Quotient.mk _ (D.T.ε (X j))) = _
  induction D.T.ε (X j) using TensorProduct.inductionOn with
  | tmul s a => exact (JacksonLog.fibre_tmul s a).trans (residue_tmul F s a).symm
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem label_left (i : Fin (r)) : L (Fin.castAdd D.e i) = (labels F i).val := by
  rw [D.label_residue, D.left, presentation_X, residue_tmul, Polynomial.eval_one, one_smul]

theorem label_right (j : Fin D.e) : L (Fin.natAdd (r) j) = 1 := by
  rw [D.label_residue, D.right, map_one]

/-- The lift used in the comparison with the regular presentation. -/
def value : Fin ((r) + D.e) → W :=
  Fin.append (towerTeich c b V) (fun _ => 1)

theorem value_left (i : Fin (r)) :
    D.value c (Fin.castAdd D.e i) = towerTeich c b V i := Fin.append_left _ _ _

theorem value_right (j : Fin D.e) :
    D.value c (Fin.natAdd (r) j) = 1 := Fin.append_right _ _ _

theorem value_delta (i : Fin ((r)+D.e)) : DeltaRing.delta p.val (D.value c i) = 0 := by
  induction i using Fin.addCases with
  | left j => rw [D.value_left c j, towerTeich_delta]
  | right j => rw [D.value_right c j, DeltaRing.delta_one]

theorem value_reduce (i : Fin ((r)+D.e)) :
    WittVector.fontaineTheta T p.val (D.value c i) = baseValue c F (L i) := by
  rw [D.label_residue]
  induction i using Fin.addCases with
  | left j =>
    rw [D.value_left c j, towerTeich_theta, D.left, ← point_reduce]
    exact (Frame.point c F).variable_eq j
  | right j => rw [D.value_right c j, D.right, map_one, map_one, map_one]

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Stabilized
