module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_GenericGlue

/-!
# The indicated integral chart map over the base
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

variable (R U V) in
/-- Base change on integral closures, obtained by restricting the right inclusion. -/
@[expose] def integral_map : C₀ →+* D₀ :=
  (includeRight.toRingHom.comp (algebraMap C₀ B)).codRestrict (integralClosure V E₀)
    (fun x => extend_integral (A := A) (V := V) (show IsIntegral A (x : B) from x.property))

variable (R U V) in
theorem integral_map_generic :
    (algebraMap D₀ E₀).comp (integral_map R U V) =
      includeRight.toRingHom.comp (algebraMap C₀ B) := rfl

variable (R U B V) in
theorem integral_map_base :
    (integral_map R U V).comp (algebraMap A C₀) =
      (algebraMap V D₀).comp (algebraMap A V) := by
  apply RingHom.ext
  intro a
  apply Subtype.ext
  change (includeRight : B →ₐ[R] E₀) (algebraMap A B a) = algebraMap V E₀ (algebraMap A V a)
  rw [← IsScalarTower.algebraMap_apply A V E₀, IsScalarTower.algebraMap_apply A R B,
    AlgHom.commutes, ← IsScalarTower.algebraMap_apply]

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
