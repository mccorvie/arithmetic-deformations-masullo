module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_CompletionByLifts
import TauCeti.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.Localization.Integral

/-!
# The completed integral chart is an object of the test category
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open AdicConstants

universe u
variable (p : ℕ) (A R B : Type u) [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B] [IsScalarTower A R B]
    [IsLocalization.Away (p : A) R] [Module.Finite R B]
local notation "C₀" => (integralClosure A B)

include R

/-- Localization after normalization for an arbitrary model of the
generic fibre of A. -/
theorem native_normal_generic : IsLocalization.Away (p : C₀) B := by
  have h := TauCeti.IsIntegralClosure.isLocalization_of_isIntegral
    (M := Submonoid.powers (p : A)) (S := C₀) (L := B) R
  rw [Algebra.algebraMapSubmonoid_powers, map_natCast] at h
  exact h

/-- No p-adic separatedness or boundedness is needed on the original integral chart. -/
theorem native_normal_complete : PlusRing p (AdicCompletion (Ideal.span {(p : C₀)}) C₀) := by
  have := native_normal_generic p A R B
  have hc : IsRegular (p : C₀) :=
    (IsLocalization.Away.injective_iff_isRegular (S := B) (p : C₀)).mp Subtype.val_injective
  let e := IsLocalization.algEquiv (Submonoid.powers (p : C₀)) (Localization.Away (p : C₀)) B
  exact plusRing_adicCompletion hc (e.isIntegrallyClosedIn.mpr inferInstance)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
