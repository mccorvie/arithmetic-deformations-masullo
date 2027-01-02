module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_Graph

/-!
# Functoriality of the section idempotent
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TensorProduct Algebra.FormallyUnramified

variable {R B U : Type*} [CommRing R] [CommRing B] [Algebra R B] [CommRing U] [Algebra R U]

open Algebra.TensorProduct
variable [Algebra.FormallyUnramified R B] [Algebra.EssFiniteType R B]

/-- The graph of a section over U. -/
@[expose] def sectionGraph (f : B →ₐ[R] U) : U ⊗[R] B :=
  equalizerIdempotent includeRight (includeLeft.comp f)

theorem sectionGraph_idem (f : B →ₐ[R] U) : IsIdempotentElem (sectionGraph f) :=
  isIdempotentElem_equalizerIdempotent _ _

variable {f : B →ₐ[R] U} {e : B}

theorem sectionGraph_apply (he : (1 : U) ⊗ₜ[R] e = sectionGraph f)
    {C : Type*} [CommRing C] [Algebra R C] (g : U →ₐ[R] C) (h : B →ₐ[R] C) :
    h e = equalizerIdempotent h (g.comp f) := by
  have eq := congrArg (productMap g h) he
  rw [sectionGraph, map_equalizerIdempotent] at eq
  simpa only [productMap_apply_tmul, map_one, one_mul, productMap_right,
    ← AlgHom.comp_assoc, productMap_left] using eq

theorem sectionGraph_one (he : (1 : U) ⊗ₜ[R] e = sectionGraph f) : f e = 1 := by
  rw [sectionGraph_apply he (AlgHom.id R U) f, AlgHom.id_comp, equalizerIdempotent_self]

theorem sectionGraph_mul (he : (1 : U) ⊗ₜ[R] e = sectionGraph f)
    {C : Type*} [CommRing C] [Algebra R C] (g : U →ₐ[R] C) (h k : B →ₐ[R] C) (x : B) :
    h x * (h e * k e) = k x * (h e * k e) := by
  have hg : ∀ j : B →ₐ[R] C, j x * j e = g (f x) * j e := by
    intro j
    rw [sectionGraph_apply he g j]
    exact apply_mul_equalizerIdempotent j (g.comp f) x
  rw [← mul_assoc, hg, mul_assoc, mul_left_comm (k x), hg, mul_left_comm]

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
