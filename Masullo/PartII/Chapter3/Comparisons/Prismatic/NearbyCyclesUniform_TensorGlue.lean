module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_TensorError

/-!
# Gluing compatible ring maps out of a generic tensor product
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TensorProduct Algebra.TensorProduct

universe u
variable {R U B Ω : Type u} [CommRing R] [CommRing U] [CommRing B] [CommRing Ω]
    [Algebra R U] [Algebra R B]

/-- Agreeing over the original Tate algebra suffices, even without
any chosen scalar action on the target. -/
theorem tensor_glue (l : U →+* Ω) (r : B →+* Ω)
    (h : l.comp (algebraMap R U) = r.comp (algebraMap R B)) :
    ∃ f : U ⊗[R] B →+* Ω, f.comp includeLeftRingHom = l ∧ f.comp includeRight.toRingHom = r := by
  let := (l.comp (algebraMap R U)).toAlgebra
  let L : U →ₐ[R] Ω := { l with commutes' := fun _ => rfl }
  let H : B →ₐ[R] Ω := { r with commutes' := fun x => DFunLike.congr_fun h.symm x }
  refine ⟨(productMap L H).toRingHom, RingHom.ext fun x => ?_, RingHom.ext fun x => ?_⟩
  · change L x * H 1 = L x
    rw [map_one, mul_one]
  · change L 1 * H x = H x
    rw [map_one, one_mul]

/-- Extend an integral map to the generic fibre. -/
theorem invert_lift {C T : Type u} [CommRing C] [CommRing T] [Algebra C B] [Algebra T Ω]
    (p : ℕ) [IsLocalization.Away (p : C) B] [IsLocalization.Away (p : T) Ω] (g : C →+* T) :
    ∃ f : B →+* Ω, f.comp (algebraMap C B) = (algebraMap T Ω).comp g := by
  have h : IsUnit (((algebraMap T Ω).comp g) (p : C)) := by
    rw [RingHom.comp_apply, map_natCast]
    exact IsLocalization.Away.algebraMap_isUnit _
  exact ⟨IsLocalization.Away.lift _ h, RingHom.ext (IsLocalization.Away.lift_eq _ h)⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
