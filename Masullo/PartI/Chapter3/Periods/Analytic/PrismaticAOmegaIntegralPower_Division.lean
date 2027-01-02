module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralPower_Weak

/-!
# Passing from pointwise division to continuous functions

Paper: Complete I.3.5.3.1, p. 102 and BS Theorem 17.2, p. 119. The weak Witt topology allows
division by any power of μ in a continuous family whenever division is possible at each point.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.QInterval

open CategoryTheory Opposite Ideal KummerTorus EtaleKummerTower EnlargedKummer TauCeti
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)

open Filter Topology
variable {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
  (b : 𝒪[c.C] →+* A) {d : ℕ} (U : Fin d → Aˣ)
  [Fact ¬IsUnit (p.val : Completed c b U)]
local notation "T" => Completed c b U
local notation "G" => gamma q d O
local notation "W" => WittVector q (PreTilt T q)
local notation "ι" => towerScalars c b U
attribute [local instance] weak
local instance weakRing : IsTopologicalRing W := topologicalWitt c b U

variable {X : Type} [TopologicalSpace X]

theorem continuous_cancel (f : X → W) (h : Continuous (fun x => ι μ * f x)) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hv : Tendsto (fun y => ι μ * (f y - f x)) (𝓝 x) (𝓝 0) := by
    simp only [mul_sub]
    simpa only [sub_self] using
      ((h.continuousAt (x := x)).tendsto.sub
        (tendsto_const_nhds (x := ι μ * f x)))
  have h0 := tendsto_zero c b U (fun y => f y - f x) hv
  simpa only [ContinuousAt, sub_add_cancel, zero_add] using
    (h0.add (tendsto_const_nhds (x := f x)))

theorem continuous_cancel_pow (f : X → W) (k : ℕ)
    (h : Continuous (fun x => ι μ ^ k * f x)) : Continuous f := by
  induction k with
  | zero => simpa only [pow_zero, one_mul] using h
  | succ k ih =>
    apply ih
    apply continuous_cancel c b U
    simpa only [pow_succ', mul_assoc] using h

theorem continuous_division (f : C(X,W)) (k : ℕ) (h : ∀ x, ι μ ^ k ∣ f x) :
    ∃ g : C(X,W), ∀ x, f x = ι μ ^ k * g x := by
  choose g hg using h
  exact ⟨⟨g,continuous_cancel_pow c b U g k (by
    simp_rw [← hg]
    exact f.continuous)⟩,hg⟩

end Masullo.Foundations.PrismaticSite.AOmega.QInterval
