module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralPower_Actions

/-!
# The two presentations of the tower coordinate

Paper: Complete I.3.5.3.1, pp. 102–103. The roots in the normalized tower and the tower logarithmic presentation are chosen compatibly, including for repeated labels.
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
local notation "μ" => (WittVector.teichmuller l (Cyclo.ε c) - 1)

theorem action_of_label (g h : G) (x : W) (hx : x = 1 ∨ ∃ i, x = towerTeich c b V i) :
    towerScalars c b V μ ∣ AOmega.wittAction c b V g x - AOmega.wittAction c b V h x := by
  rcases hx with rfl | ⟨i,rfl⟩
  · rw [map_one (AOmega.wittAction c b V g), map_one (AOmega.wittAction c b V h), sub_self]
    exact dvd_zero _
  rw [towerTeich_ofRoots]
  exact QInterval.action_congruent c b V g h i

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred
