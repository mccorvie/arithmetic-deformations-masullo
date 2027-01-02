module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_SectionGraph

/-!
# The diagonal identity descends along maps injective on idempotents
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TensorProduct Algebra.FormallyUnramified

variable {R B U : Type*} [CommRing R] [CommRing B] [Algebra R B] [CommRing U] [Algebra R U]

open Algebra.TensorProduct
variable [Algebra.FormallyUnramified R B] [Algebra.EssFiniteType R B]

/-- The injectivity assertion needed for descent only concerns
idempotents. No separatedness of the original plus ring is required. -/
@[expose] def ReflectsIdem (R U D : Type*) [CommRing R] [CommRing U] [CommRing D]
    [Algebra R U] [Algebra R D] : Prop :=
  ∀ x y : D, IsIdempotentElem x → IsIdempotentElem y →
    (1 : U) ⊗ₜ[R] x = (1 : U) ⊗ₜ[R] y → x = y

private theorem descend_diagonal {D : Type*} [CommRing D] [Algebra R D]
    (h : ReflectsIdem R U D) {f : B →ₐ[R] U} {e : B} (hi : IsIdempotentElem e)
    (he : (1 : U) ⊗ₜ[R] e = sectionGraph f) (a b : B →ₐ[R] D) :
    ∀ x : B, a x * (a e * b e) = b x * (a e * b e) := by
  apply equalizerIdempotent_mul_eq_iff.mp
  have h₁ := (hi.map a).mul (hi.map b)
  apply h _ _ ((isIdempotentElem_equalizerIdempotent a b).mul h₁) h₁
  let t : D →ₐ[R] U ⊗[R] D := includeRight
  change t _ = t _
  rw [map_mul, map_equalizerIdempotent, map_mul, equalizerIdempotent_mul_eq_iff]
  exact sectionGraph_mul he includeLeft (t.comp a) (t.comp b)

theorem sectionGraph_diagonal (h : ReflectsIdem R U (B ⊗[R] B))
    {f : B →ₐ[R] U} {e : B} (hi : IsIdempotentElem e)
    (he : (1 : U) ⊗ₜ[R] e = sectionGraph f) (x : B) :
    (x * e) ⊗ₜ[R] e = e ⊗ₜ[R] (x * e) := by
  have hd := descend_diagonal h hi he includeLeft includeRight x
  simpa only [includeLeft_apply, includeRight_apply, tmul_mul_tmul, mul_one, one_mul] using hd

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
