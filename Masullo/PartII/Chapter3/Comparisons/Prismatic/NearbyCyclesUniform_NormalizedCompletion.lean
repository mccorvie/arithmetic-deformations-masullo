module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_NativeNormal

/-!
# Completion of the integral closure of a finite étale chart
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open AdicConstants TensorProduct

universe u
variable (p : ℕ) (A R B : Type u) [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B] [IsScalarTower A R B]
    [IsLocalization.Away (p : A) R] [Module.Finite R B]
local notation "C₀" => (integralClosure A B)
local notation "V₀" => AdicCompletion (Ideal.span {(p : A)}) A
local notation "U₀" => Localization.Away (p : V₀)
local notation "E₀" => U₀ ⊗[R] B
local notation "D₀" => (integralClosure V₀ E₀)
local notation "W₀" => AdicCompletion (Ideal.span {(p : C₀)}) C₀

/-- Completing the normalized chart gives exactly the normalization
over the completed base, with the indicated map on original elements.
The original plus ring need not be p-adically separated. -/
theorem normalized_completion [Algebra.Etale R B] [Algebra R U₀] [IsScalarTower A R U₀]
    (ha : IsRegular (p : A)) (hi : IsIntegrallyClosedIn A R) :
    ∃ e : W₀ ≃+* D₀, e.toRingHom.comp (algebraMap C₀ W₀) = integral_map R U₀ V₀ := by
  let l := IsLocalization.algEquiv (Submonoid.powers (p : A)) (Localization.Away (p : A)) R
  have hv : PlusRing p V₀ := plusRing_adicCompletion ha (l.isIntegrallyClosedIn.mpr hi)
  have hd : PlusRing p D₀ := plusRing_integralClosure p V₀ E₀ hv
  have := native_normal_generic p A R B
  have := isLocalizationAway_integralClosure p V₀ E₀
  refine completion_by_lifts p _ (native_normal_complete p A R B) hd ?_
  intro T _ ht g
  exact normalized_lift R U₀ p ht g (existsUnique_adicCompletion_lift ht _)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
