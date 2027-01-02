module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_IntegralGlue

/-!
# Descent of the universal property to normalized charts
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TensorProduct Algebra.TensorProduct

universe u
variable {R U B : Type u} [CommRing R] [CommRing U] [CommRing B]
    [Algebra R U] [Algebra R B]
variable {A V : Type u} [CommRing A] [CommRing V] [Algebra A V]
    [Algebra A R] [Algebra A B] [IsScalarTower A R B] [Algebra V U]
    [Algebra A U] [IsScalarTower A R U] [IsScalarTower A V U]
local notation "C₀" => (integralClosure A B)
local notation "E₀" => U ⊗[R] B
local notation "D₀" => (integralClosure V E₀)
open AdicConstants
variable (p : ℕ) [IsLocalization.Away (p : A) R] [IsLocalization.Away (p : V) U]
    [IsLocalization.Away (p : integralClosure A B) B]
    [IsLocalization.Away (p : integralClosure V (U ⊗[R] B)) (U ⊗[R] B)]

variable (R U) in
/-- When maps from A to the given target extend uniquely to V, maps
from the original chart also extend uniquely to the normalized base change. -/
theorem normalized_lift {T : Type u} [CommRing T] (ht : PlusRing p T) (g : C₀ →+* T)
    (hv : ∃! k : V →+* T, k.comp (algebraMap A V) = g.comp (algebraMap A C₀)) :
    ∃! f : D₀ →+* T, f.comp (integral_map (A := A) (B := B) R U V) = g := by
  obtain ⟨k, hk, huniq⟩ := hv
  obtain ⟨f, hf, hf'⟩ := integral_glue R U p ht k g hk
  refine ⟨f, hf', fun y hy => ?_⟩
  have : IsIntegrallyClosedIn T (Localization.Away (p : T)) := ht.2.2
  apply integral_ext (A := A) (R := R) (B := B) (V := V) (U := U) p
    (IsIntegralClosure.algebraMap_injective T T (Localization.Away (p : T)))
  · rw [hf]
    apply huniq
    rw [RingHom.comp_assoc, ← integral_map_base R U B V, ← RingHom.comp_assoc, hy]
  · exact hy.trans hf'.symm

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
