module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_TensorGlue

/-!
# Extending a compatible square of integral maps to the generic pushout
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TensorProduct Algebra.TensorProduct

universe u
variable {R U B Ω : Type u} [CommRing R] [CommRing U] [CommRing B] [CommRing Ω]
    [Algebra R U] [Algebra R B]
variable {A V C T : Type u} [CommRing A] [CommRing V] [CommRing C] [CommRing T]
    [Algebra A V] [Algebra A C] [Algebra A R]
    [Algebra V U] [Algebra A U] [IsScalarTower A V U] [IsScalarTower A R U]
    [Algebra C B] [Algebra A B] [IsScalarTower A C B] [IsScalarTower A R B] [Algebra T Ω]
variable (p : ℕ) [IsLocalization.Away (p : A) R] [IsLocalization.Away (p : V) U]
    [IsLocalization.Away (p : C) B] [IsLocalization.Away (p : T) Ω]

variable (R U B Ω) in
include p in
/-- The generic pushout has maps to targets obtained by inverting p.
Agreement on the common integral ring suffices. -/
theorem generic_glue (k : V →+* T) (g : C →+* T)
    (h : k.comp (algebraMap A V) = g.comp (algebraMap A C)) :
    ∃ f : U ⊗[R] B →+* Ω,
      (f.comp includeLeftRingHom).comp (algebraMap V U) = (algebraMap T Ω).comp k ∧
      (f.comp includeRight.toRingHom).comp (algebraMap C B) = (algebraMap T Ω).comp g := by
  obtain ⟨l, hl⟩ := invert_lift (B := U) (Ω := Ω) p k
  obtain ⟨r, hr⟩ := invert_lift (B := B) (Ω := Ω) p g
  have hh : l.comp (algebraMap R U) = r.comp (algebraMap R B) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : A))
    apply RingHom.ext
    intro a
    simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
    rw [IsScalarTower.algebraMap_apply A V U, IsScalarTower.algebraMap_apply A C B]
    exact (DFunLike.congr_fun hl _).trans ((congrArg (algebraMap T Ω) (DFunLike.congr_fun h a)).trans
      (DFunLike.congr_fun hr _).symm)
  obtain ⟨f, hf, hf'⟩ := tensor_glue l r hh
  exact ⟨f, by rw [hf, hl], by rw [hf', hr]⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
