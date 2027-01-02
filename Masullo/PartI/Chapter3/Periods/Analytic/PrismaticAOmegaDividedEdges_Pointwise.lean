module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredNerve
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralPower_Division

/-!
# Division on a labelled Kummer power

Paper: Complete I.3.5.3.1, pp. 102–103. A family of pointwise μ-divisions on the geometric power lifts to one quotient in the Witt ring of the nerve.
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
attribute [local instance] wNerve rNerve nerve_nonunit
local notation "𝕐" k:max => WittVector l (PreTilt (N k) l)
local notation "μ" => WittVector.teichmuller l (Cyclo.ε c) - 1
local notation "d" => towerScalars c b V (μ)

/-- The quotient in the weak Witt topology is again continuous. -/
theorem nerve_divisible (k : ℕ) (u x : 𝕐 k)
    (hu : ∀ g : H k, periodMap l (point c b V g) u = d)
    (hx : ∀ g : H k, d ∣ periodMap l (point c b V g) x) :
    u ∣ x := by
  obtain ⟨f,hf⟩ := QInterval.continuous_division c b V (nerveWittEquiv c b V k x) 1
    (fun g => by rw [pow_one, point_witt]; exact hx g)
  obtain ⟨y,hy⟩ := (nerveWittEquiv c b V k).surjective f
  refine ⟨y, (nerveWittEquiv c b V k).injective ?_⟩
  apply ContinuousMap.ext
  intro g
  rw [hf, pow_one, ← hy, point_witt, point_witt, map_mul, hu]

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred
