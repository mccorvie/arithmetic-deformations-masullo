module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_FrobeniusBound

/-!
# Finite dimension after localization

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
A single finite approximation suffices for the Lang argument in a given degree.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open Module

universe u v w z
variable {A : Type u} [CommRing A] {Y : Type w} [AddCommGroup Y] [Module A Y]
    {K : Type v} [Field K] {V : Type z} [AddCommGroup V] [Module K V]
    (π : A →+* K) (ρ : Y →+ V)

/-- Localizing a module admitting a finite approximation gives a finite
dimensional vector space, with the localization expressed by clearing
denominators on elements. -/
theorem finite_localized (t : A) (ht : π t ≠ 0)
    (hρ : ∀ a y, ρ (a • y) = π a • ρ y)
    (hV : ∀ v : V, ∃ (n : ℕ) (y : Y), ρ y = π t ^ n • v)
    (hf : finiteApproximation t Y) :
    FiniteDimensional K V := by
  obtain ⟨P,hP,m,hm⟩ := hf
  obtain ⟨s,hs,rfl⟩ := Submodule.fg_def.mp hP
  let W := Submodule.span K (ρ '' s)
  have hw (y : Y) (hy : y ∈ Submodule.span A s) : ρ y ∈ W := by
    refine Submodule.span_induction (p := fun z _ => ρ z ∈ W) ?_ ?_ ?_ ?_ hy
    · exact fun z hz => Submodule.subset_span ⟨z,hz,rfl⟩
    · rw [map_zero]
      exact W.zero_mem
    · intro x z _ _ hx hz
      rw [map_add]
      exact W.add_mem hx hz
    · intro a x _ hx
      rw [hρ]
      exact W.smul_mem _ hx
  have hW : W = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun v => ?_
    obtain ⟨n,y,hy⟩ := hV v
    have h := W.smul_mem ((π t ^ (m+n))⁻¹) (hw _ (hm y))
    rw [hρ, map_pow, hy, ← mul_smul (π t ^ m), ← pow_add,
      inv_smul_smul₀ (pow_ne_zero _ ht)] at h
    exact h
  apply Module.Finite.of_fg_top
  rw [← hW]
  exact Submodule.fg_span (hs.image ρ)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
