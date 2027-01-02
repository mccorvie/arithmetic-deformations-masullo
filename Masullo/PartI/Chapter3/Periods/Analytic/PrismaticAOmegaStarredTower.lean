module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredContinuous
public import Masullo.PartI.Chapter3.Periods.Analytic.ContinuousKoszulComparison_Tower

/-!
# The starred Taylor comparison with Kummer cochains

Paper: Complete, I.3.5.3.1, p. 102.
The two edge formulas of the starred comparison on the actual integral
Koszul complex. The map of continuous cochains on the ordinary edge
is the one used to construct the period comparison.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred

open TauCeti TauCeti.Perfectoid KummerTorus EnlargedKummer Masullo.ADII MvPolynomial
open scoped nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "S" => Polynomial ℤ
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {A : Type} [CommRing A] [IsAdicComplete (Ideal.span {(p.val : A)}) A]
  (b : 𝒪[c.C] →+* A) {r : ℕ} (V : Fin r → Aˣ)
  [Fact ¬IsUnit (p.val : Completed c b V)]
  {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation r R)

local notation "l" => p.val
local notation "O" => 𝒪[Cyclo.C c]
local notation "T" => Completed c b V
local notation "W" => WittVector p.val (PreTilt T p.val)
local notation "G" => gamma p.val r O
local notation "θ" => WittVector.fontaineTheta T p.val
local notation "φ" => DeltaRing.frobenius p.val (WittVector p.val (PreTilt T p.val))
local notation "a₀" => towerBase c b V
local notation "γ" => EtaleKummerTower.direction c r

open CategoryTheory TopRep PeriodChart Masullo.ADII.ToricPresentation
attribute [local instance] affineTensorSigns scalarTopology scalarDiscrete wNerve rNerve
local notation "B" => WittVector l (PreTilt O l)
local notation "K" => kummerRepresentation c b V
local notation "H" => ModuleCat.restrictScalars (Starred.scalar c)
local notation "π" => ComplexShape.up ℕ
local instance towerAlgebra : Algebra B W := (towerScalars c b V).toAlgebra

namespace TowerPoint

variable [IsIntegralPerfectoid p.val (Completed c b V)]
variable {c b V U} (D : TowerPoint c b V U)

/-- Realization of the coordinate evaluations in the Kummer representation. -/
def realization : Coordinates.Realization K (Starred.scalar c) D.coordinates where
  e := LinearEquiv.refl B W
  cont_e := continuous_id
  act _ _ := by rfl
  scalar s := by
    change wittScalar c a₀ s = towerScalars c b V (Starred.scalar c s)
    rw [wittScalar_apply, towerScalars_eq]
  cont := D.continuous_value

theorem realization_apply (x : W) : D.realization.e x = x := by rfl

/-- Specialization of the signed total comparison to the normalized tower. -/
def total : U.affineTotal ⟶ ((H).mapHomologicalComplex π).obj
    (koszul (generatorDiff γ K) (generatorDiff_commute γ K)) :=
  D.realization.weighted.tuples.coefficients.evaluation.total

theorem total_iota (n : ℕ) (x : normalizedCoeff U.cech n) (f : C(Fin n → G, W))
    (hf : ∀ t : Fin n → G, f t = D.coordinates.val n (Fin.partialProd t) x.val) :
    (U.iota ≫ D.total).f n x =
      (continuousKoszulMap γ K (jointAction c b V)).f n f := by
  have h := D.realization.total_iota (jointAction c b V) n x f
    (fun t => (hf t).trans (D.realization_apply _).symm)
  exact h

theorem total_eta (n : ℕ) (x : U.K.X n) (I : Fin n ↪o Fin r) :
    (U.eta ≫ D.total).f n x I =
      (∏ j, wittScalar c a₀ h * towerTeich c b V (I j)) *
        D.coordinates.atStar 0 1 (U.includeStar (x I)) := by
  exact (D.realization.total_eta n x I).trans (D.realization_apply _)

/-- The Kummer comparison retains the chart realization in every degree. -/
theorem total_eq_realization :
    D.total = D.realization.weighted.tuples.coefficients.evaluation.total := by rfl

end TowerPoint
end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred
