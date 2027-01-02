module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateSheafification_Exact

/-!
# Lower bounds for the derived inclusion

Paper: Complete Proposition II.3.8.3.2, p. 210. The right adjoint preserves lower cohomological bounds by orthogonality.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

open CategoryTheory CategoryTheory.Limits DerivedCategory
open Masullo.Foundations.PrismaticSite
attribute [local instance] HasDerivedCategory.standard

variable {B D : Type*} [Category* B] [Category* D] [Abelian B] [Abelian D]

theorem exact_map_ge (L : B ⥤ D) [L.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    (K : DerivedCategory B) (n : ℤ) (h : K.IsGE n) : (L.mapDerivedCategory.obj K).IsGE n := by
  apply (isGE_iff _ _).mpr
  intro i hi
  exact (L.map_isZero ((isGE_iff K n).mp h i hi)).of_iso
    ((L.mapDerivedCategoryHomologyIso i).app K)

theorem exact_map_le (L : B ⥤ D) [L.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    (K : DerivedCategory B) (n : ℤ) (h : K.IsLE n) : (L.mapDerivedCategory.obj K).IsLE n := by
  apply (isLE_iff _ _).mpr
  intro i hi
  exact (L.map_isZero ((isLE_iff K n).mp h i hi)).of_iso
    ((L.mapDerivedCategoryHomologyIso i).app K)

theorem reflection_ge {L : B ⥤ D} {U : D ⥤ B} [L.Additive] [U.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [TauCeti.HasKInjectiveResolutions D] (a : L ⊣ U)
    (K : DerivedCategory D) (n : ℤ) (h : K.IsGE n) :
    (U.rightDerivedFunctor.obj K).IsGE n := by
  let e := derivedReflection a
  apply (TStructure.t.isGE_iff_orthogonal (n-1) n (by omega) _).mpr
  intro Y f hY
  apply (e.homEquiv Y K).symm.injective
  have hz := (TStructure.t.isGE_iff_orthogonal (n-1) n (by omega) K).mp h
    _ ((e.homEquiv Y K).symm f) (exact_map_le L Y (n-1) hY)
  rw [hz, Adjunction.homEquiv_counit, Functor.map_zero, zero_comp]

end Masullo.ADIV.PrimeComparison.HodgeTateChart
