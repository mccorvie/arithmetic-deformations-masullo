module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredSelection
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredContinuous

/-!
# All simplex operators on the labelled Kummer tower

Paper: Complete, I.3.5.3.1, p. 102. Pull back functions by a selection
of vertices and change the origin by the initial deck transformation.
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


local notation "l" => p.val
local notation "O" => 𝒪[Cyclo.C c]
local notation "T" => Completed c b V
local notation "W" => WittVector p.val (PreTilt T p.val)
local notation "G" => gamma p.val r O
local notation "θ" => WittVector.fontaineTheta T p.val
local notation "φ" => DeltaRing.frobenius p.val (WittVector p.val (PreTilt T p.val))
local notation "a₀" => towerBase c b V
local notation "γ" => EtaleKummerTower.direction c r

open EtaleKummerTower
local notation "P" => plus c b V
local notation "L" => GenericLimit c b V
local notation "H" k:max => (Fin k → G)
local notation "LC" k:max => LocallyConstant (H k) ↥P
local notation "N" k:max => PComp(l, LC k)
attribute [local instance] wNerve rNerve
attribute [local instance] nComplete nerve_nonunit
local notation "𝕐" k:max => WittVector l (PreTilt (N k) l)


open Selection
variable {k n m : ℕ}

/-- Pullback of integral functions along any selection, extended by completion. -/
@[expose] def operator (σ : Fin (k+1) → Fin (n+1)) : N k →+* N n :=
  completedReparam c b V (start σ) (edges σ)

theorem point_periodMap (σ : Fin (k+1) → Fin (n+1)) (x : 𝕐 k) (g : H n) :
    periodMap l (point c b V g) (periodMap l (operator c b V σ) x) =
      AOmega.wittAction c b V (start σ g) (periodMap l (point c b V (edges σ g)) x) := by
  rw [← point_witt, ← point_witt, periodMap_eq_map (operator c b V σ)]
  exact wittReparam_apply c b V (start σ) (edges σ) x g

variable [IsIntegralPerfectoid p.val (Completed c b V)]
attribute [local instance] perfectoid_nerve

theorem point_operator (σ : Fin (k+1) → Fin (n+1)) (x : N k) (g : H n) :
    point c b V g (operator c b V σ x) =
      completedAction c b V (start σ g) (point c b V (edges σ g) x) := by
  obtain ⟨y, rfl⟩ := (IsIntegralPerfectoid.surjective_fontaineTheta (p := l)) x
  rw [← periodMap_theta, ← periodMap_theta, point_periodMap, wittAction_period, periodMap_theta,
    periodMap_theta]
  rfl

theorem operator_id (x : N k) : operator c b V (k := k) id x = x := by
  apply point_ext c b V
  intro g
  rw [point_operator, start_id, edges_id, map_one]
  rfl

theorem operator_comp (σ : Fin (k+1) → Fin (n+1)) (τ : Fin (n+1) → Fin (m+1)) (x : N k) :
    operator c b V τ (operator c b V σ x) = operator c b V (τ ∘ σ) x := by
  apply point_ext c b V
  intro g
  rw [point_operator, point_operator, point_operator, start_comp, edges_comp, map_mul]
  rfl

theorem operator_fixed (σ : Fin (k+1) → Fin (n+1)) (x : T)
    (hx : ∀ g : G, completedAction c b V g x = x) :
    operator c b V σ (diagonal c b V k x) = diagonal c b V n x := by
  apply point_ext c b V
  intro g
  rw [point_operator, point_diagonal, hx, point_diagonal]

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred
