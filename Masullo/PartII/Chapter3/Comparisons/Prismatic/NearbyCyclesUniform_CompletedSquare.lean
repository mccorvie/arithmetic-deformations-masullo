module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_GenericSquare

/-!
# Both the original and base maps on the generic fibre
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

/-- The structural map of the completed integral chart gives the right
tensor base change on the generic fibre. The original chart itself maps
by the right tensor inclusion. -/
theorem completed_square [Algebra.Etale R B] [Algebra R U₀] [IsScalarTower A R U₀]
    (ha : IsRegular (p : A)) (hi : IsIntegrallyClosedIn A R) (f : V₀ →+* W₀)
    (hf : f.comp (algebraMap A V₀) = (algebraMap C₀ W₀).comp (algebraMap A C₀)) :
    f.IsIntegral ∧ ∃ e : Localization.Away (p : W₀) ≃+* E₀,
      e.toRingHom.comp (invertMap p f) = algebraMap U₀ E₀ ∧
      (e.toRingHom.comp (algebraMap W₀ _)).comp (algebraMap C₀ W₀) =
        Algebra.TensorProduct.includeRight.toRingHom.comp (algebraMap C₀ B) := by
  obtain ⟨w, hw⟩ := normalized_completion p A R B ha hi
  have h : w.toRingHom.comp f = algebraMap V₀ D₀ := by
    let l := IsLocalization.algEquiv (Submonoid.powers (p : A)) (Localization.Away (p : A)) R
    have hv : PlusRing p V₀ := plusRing_adicCompletion ha (l.isIntegrallyClosedIn.mpr hi)
    apply adicCompletion_ext (plusRing_integralClosure p V₀ E₀ hv)
    rw [RingHom.comp_assoc, hf, ← RingHom.comp_assoc, hw, integral_map_base]
  obtain ⟨e, he, he'⟩ := generic_of_square p f w h
  refine ⟨integral_of_equiv w h, e, he', ?_⟩
  rw [he, RingHom.comp_assoc, hw, integral_map_generic]

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
