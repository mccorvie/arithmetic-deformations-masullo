module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDividedStar_Weights
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredEdges

/-!
# Integral factors on the Kummer tower

Paper: Complete I.3.5.3.1, pp. 102–103. Specialize the total degree calculation to the Kummer representation. The scalar of the starred comparison is μ. Its image acts regularly on the coefficient ring.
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
attribute [local instance] affineTensorSigns scalarTopology scalarDiscrete wNerve rNerve towerAlgebra
local notation "B" => WittVector l (PreTilt O l)
local notation "K" => kummerRepresentation c b V
local notation "H" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars (Starred.scalar c)) (ComplexShape.up ℕ)
local notation "μ" => WittVector.teichmuller l (Cyclo.ε c) - 1

namespace TowerPoint

variable [IsIntegralPerfectoid p.val (Completed c b V)]
variable {c b V U} (D : TowerPoint c b V U)

theorem regular_star : IsLeftRegular (D.coordinates.sc h) := by
  rw [D.realization.scalar]
  have hs : Starred.scalar c h = (μ) := by
    rw [Masullo.ADII.h, map_sub, map_one, scalar_X]
    rfl
  rw [hs]
  exact (isRegular_iff_mem_nonZeroDivisors.mpr (towerMu_regular c b V)).left

/-- The actual Kummer tower map on the entire starred total, before base change. -/
theorem towerTotal_power (n : ℕ) (x : U.affineTotal.X n) :
    ∃ y : (towerKoszul c b V).X n,
      (show (towerKoszul c b V).X n from D.towerTotal.f n x) = (μ) ^ n • y := by
  have hs : Starred.scalar c h = (μ) := by
    rw [Masullo.ADII.h, map_sub, map_one, scalar_X]
    rfl
  have hp := D.realization.total_power D.regular_star n x
  rw [← D.total_eq_realization, hs] at hp
  obtain ⟨y,hy⟩ := hp
  exact ⟨y, (D.towerTotal_f n x).trans hy⟩

end TowerPoint
end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred
