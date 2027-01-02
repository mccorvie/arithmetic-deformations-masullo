module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredWitt
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredCoordinates
public import Masullo.PartI.Chapter3.Periods.Analytic.CompletedUnitsLaurentPresentation_Tower

/-!
# Evaluation on the Kummer tower with independent labels

Paper: Complete, I.3.5.3.1, p. 102.
Choose a toric presentation compatible with the labelled units. The
coordinates on every power are the translates of the Teichmüller
lifts. No global regular sequence is required.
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


/-- Specialization of the presentation at q = 1 on the normalized tower. -/
structure TowerPoint where
  reduce : R →+* T
  scalar (s : S) : reduce (algebraMap S R s) = a₀ (s.eval 1 : ℤ)
  fixed (g : G) (x : R) : completedAction c b V g (reduce x) = reduce x
  variable_eq (i : Fin r) : towerRoot c b V i 0 = reduce (U.ε (X i))

namespace TowerPoint

theorem translate_frobenius (g : G) (i : Fin r) :
    φ (wittAction c b V g (towerTeich c b V i)) = wittAction c b V g (towerTeich c b V i) ^ l := by
  rw [wittAction_period, towerTeich_ofRoots, EtaleKummerTower.periodMap_teich,
    frobenius_wittVector, WittVector.frobenius_teichmuller]

variable [IsIntegralPerfectoid p.val (Completed c b V)]
variable {c b V U} (D : TowerPoint c b V U)

include D in
theorem translate_reduce (g : G) (i : Fin r) :
    θ (wittAction c b V g (towerTeich c b V i)) = D.reduce (U.ε (X i)) := by
  rw [wittAction_period, periodMap_theta, towerTeich_theta, D.variable_eq]
  exact D.fixed g _

include D in
/-- Evaluation at one homogeneous tuple. -/
theorem exists_value (n : ℕ) (t : Fin (n+1) → G) :
    ∃ f : (U.blocks n).coeff →+* W,
      (∀ s, f ((U.blocks n).polynomial (C s)) = wittScalar c a₀ s) ∧
      ∀ (j : Fin (n+1)) (i : Fin r), f ((U.blocks n).polynomial (X (finProdFinEquiv (j,i)))) =
        wittAction c b V (t j) (towerTeich c b V i) := by
  let u : Fin ((n+1)*r) → W := fun d => wittAction c b V
    (t (finProdFinEquiv.symm d).1) (towerTeich c b V (finProdFinEquiv.symm d).2)
  have hX (d : Fin ((n+1)*r)) : θ (u d) = D.reduce ((U.blocks n).ε (X d)) := by
    rw [ToricPresentation.blocks_eval, ToricPresentation.blockEval, MvPolynomial.aeval_X]
    exact D.translate_reduce _ _
  obtain ⟨f, hf, h⟩ := (witt_evaluation c a₀ (U.blocks n) (completedRegular c b V)
    D.reduce D.scalar u (fun _ => translate_frobenius c b V _ _) hX).exists
  refine ⟨f, hf, fun j i => ?_⟩
  rw [h]
  simp only [u, Equiv.symm_apply_apply]

/-- The simultaneous evaluation on all powers of the given tower. -/
@[expose] def coordinates : Coordinates p U γ W where
  sc := wittScalar c a₀
  ideal := joint c a₀
  sep := (complete_joint c a₀).toIsHausdorff
  prime := joint_prime c a₀
  parameter := joint_h c a₀ _ (wittScalar_X c a₀)
  regular _ hs := regular c a₀ _ (wittScalar_X c a₀) (completedRegular c b V) _ hs
  act := wittAction c b V
  act_one x := by rw [wittAction_one]; rfl
  act_mul v w x := by rw [wittAction_mul]; rfl
  fixed v s := by
    rw [wittScalar_apply, ← towerScalars_eq, towerScalars_fixed]
  u := towerTeich c b V
  action i j := by rw [towerTeich_action, wittScalar_X, towerScalars_eq]; rfl
  val n t := (D.exists_value n t).choose
  val_C n t := (D.exists_value n t).choose_spec.1
  val_X n t := (D.exists_value n t).choose_spec.2

end TowerPoint
end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred
