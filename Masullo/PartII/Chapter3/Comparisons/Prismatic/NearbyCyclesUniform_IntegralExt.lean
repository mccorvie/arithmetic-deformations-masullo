module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_IntegralMap

/-!
# Extensionality of maps from a uniformized integral chart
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
variable (p : ℕ) [IsLocalization.Away (p : V) U] [IsLocalization.Away (p : integralClosure A B) B]
    [IsLocalization.Away (p : integralClosure V (U ⊗[R] B)) (U ⊗[R] B)]

include p in
/-- Values on both original integral elements and completed base elements
determine the map, as long as p-torsion cannot hide a discrepancy. -/
theorem integral_ext {T Ω : Type u} [CommRing T] [CommRing Ω] [Algebra T Ω]
    [IsLocalization.Away (p : T) Ω] (hinj : Function.Injective (algebraMap T Ω))
    {f g : D₀ →+* T}
    (hv : f.comp (algebraMap V D₀) = g.comp (algebraMap V D₀))
    (hc : f.comp (integral_map (A := A) (B := B) R U V) = g.comp (integral_map (A := A) (B := B) R U V)) : f = g := by
  obtain ⟨F, hF⟩ := invert_lift (B := E₀) (Ω := Ω) p f
  obtain ⟨G, hG⟩ := invert_lift (B := E₀) (Ω := Ω) p g
  have h : F = G := by
    apply Algebra.TensorProduct.ringHom_ext
    · apply IsLocalization.ringHom_ext (Submonoid.powers (p : V))
      change (F.comp (algebraMap D₀ E₀)).comp (algebraMap V D₀) =
        (G.comp (algebraMap D₀ E₀)).comp (algebraMap V D₀)
      rw [hF, hG, RingHom.comp_assoc, RingHom.comp_assoc, hv]
    · apply IsLocalization.ringHom_ext (Submonoid.powers (p : C₀))
      change (F.comp (algebraMap D₀ E₀)).comp (integral_map (A := A) (B := B) R U V) =
        (G.comp (algebraMap D₀ E₀)).comp (integral_map (A := A) (B := B) R U V)
      rw [hF, hG, RingHom.comp_assoc, RingHom.comp_assoc, hc]
  rw [h, hG] at hF
  exact RingHom.ext fun x => hinj (DFunLike.congr_fun hF.symm x)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
