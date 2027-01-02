module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_SectionDiagonal
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_Frame

/-!
# Descent of sections using graph idempotents
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TensorProduct Algebra.FormallyUnramified

variable {R B U : Type*} [CommRing R] [CommRing B] [Algebra R B] [CommRing U] [Algebra R U]

open Algebra.TensorProduct
variable [Algebra.FormallyUnramified R B] [Algebra.EssFiniteType R B]

/-- Lifting idempotents of this algebra suffices. -/
@[expose] def LiftsIdem (R U D : Type*) [CommRing R] [CommRing U] [CommRing D]
    [Algebra R U] [Algebra R D] : Prop :=
  ∀ y : U ⊗[R] D, IsIdempotentElem y →
    ∃ x : D, IsIdempotentElem x ∧ (1 : U) ⊗ₜ[R] x = y

theorem ReflectsUnitRow.eq_one (h : ReflectsUnitRow R U)
    {e : R} (he : IsIdempotentElem e) (hu : algebraMap R U e = 1) : e = 1 := by
  obtain ⟨a, ha⟩ := h (n := 1) (fun _ => e) (fun _ => 1) (by simp only [Fin.sum_univ_one, hu, one_mul])
  rw [Fin.sum_univ_one] at ha
  have hh := congrArg (· * a 0) he.eq
  rw [mul_assoc, ha, mul_one] at hh
  exact hh

theorem section_injective (h : ReflectsUnitRow R U) :
    Function.Injective (fun s : B →ₐ[R] R => (Algebra.ofId R U).comp s) := by
  intro f g he
  change (Algebra.ofId R U).comp f = (Algebra.ofId R U).comp g at he
  apply equalizerIdempotent_eq_one_iff.mp
  apply h.eq_one (isIdempotentElem_equalizerIdempotent f g)
  change (Algebra.ofId R U) _ = _
  rw [map_equalizerIdempotent, he, equalizerIdempotent_self]

/-- Sections of the finite étale algebra descend along a map reflecting
unimodular rows, lifting idempotents of the algebra and reflecting
idempotent equality on its square. -/
theorem section_bijective [Module.Finite R B] [Module.Projective R B]
    (hr : ReflectsUnitRow R U) (hl : LiftsIdem R U B)
    (hi : ReflectsIdem R U (B ⊗[R] B)) :
    Function.Bijective (fun s : B →ₐ[R] R => (Algebra.ofId R U).comp s) := by
  refine ⟨section_injective hr, fun f => ?_⟩
  obtain ⟨e, he, h⟩ := hl _ (sectionGraph_idem f)
  have h₁ := sectionGraph_one h
  obtain ⟨l, h₂⟩ := functional_of_section hr f h₁
  exact ⟨graphSection l h₂ (sectionGraph_diagonal hi he h), graphSection_apply l h₂ _ f h₁⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
