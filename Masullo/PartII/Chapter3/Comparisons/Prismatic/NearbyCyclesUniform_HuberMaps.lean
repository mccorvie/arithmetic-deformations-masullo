module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_PairLift
public import TauCeti.RingTheory.Huber.ModuleTopology.Pair

/-!
# Unique lifting of continuous maps into finite étale affinoids
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TensorProduct Algebra.FormallyUnramified

universe u
open TauCeti TauCeti.Huber

variable {R : Type u} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsHuberRing R]
variable (p : ℕ) (P : Huber.Pair R)

local notation "V" => AdicCompletion (Ideal.span {(p : P.plus)}) P.plus

/-- Across uniformization, any square of Huber pairs with a finite
étale leg and the completion leg admits a unique diagonal filler.
In particular the lifted generic map is continuous in the original
topology and carries the designated integral elements to integral elements. -/
theorem lift_finite_etale [CompleteSpace R] [T0Space R] (hp : IsPseudoUniformizer (p : R))
    {U : Type u} [CommRing U] [TopologicalSpace U] [IsTopologicalRing U] [IsHuberRing U]
    [Algebra (V) U] [IsLocalization.Away (p : V) U]
    {Q : Huber.Pair U} (j : P.Hom Q)
    (hj : ∀ x : P.plus, j.toRingHom x = algebraMap (V) U (algebraMap P.plus (V) x))
    {D B : Type u} [CommRing D] [TopologicalSpace D] [IsTopologicalRing D] [IsHuberRing D]
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
    {S : Huber.Pair D} {T : Huber.Pair B} {φ : S.Hom T} (hφ : φ.IsFiniteEtale)
    (f : S.Hom P) (g : T.Hom Q) (he : g.comp φ = j.comp f) :
    ∃! k : T.Hom P, k.comp φ = f ∧ j.comp k = g := by
  let := φ.toRingHom.toAlgebra
  have : Module.Finite D B := hφ.finite
  have : Algebra.Etale D B := hφ.etale
  have hρ : algebraMap D B = φ.toRingHom := RingHom.algebraMap_toAlgebra _
  have he' := congrArg Huber.Pair.Hom.toRingHom he
  simp only [Huber.Pair.Hom.toRingHom_comp] at he'
  obtain ⟨k, ⟨hk, heq⟩, hu⟩ := lift_chart_map p P hp j.toRingHom hj
    f.toRingHom g.toRingHom (by rw [hρ]; exact he')
  rw [hρ] at hk
  obtain ⟨s, hs⟩ := hφ.exists_hom f k hk
  subst k
  refine ⟨s, ⟨Huber.Pair.Hom.ext (by rw [Huber.Pair.Hom.toRingHom_comp, hk]),
    Huber.Pair.Hom.ext (by rw [Huber.Pair.Hom.toRingHom_comp, heq])⟩, ?_⟩
  rintro t ⟨ht, ht'⟩
  apply Huber.Pair.Hom.ext
  apply hu
  have h₁ := congrArg Huber.Pair.Hom.toRingHom ht
  have h₂ := congrArg Huber.Pair.Hom.toRingHom ht'
  simp only [Huber.Pair.Hom.toRingHom_comp] at h₁ h₂
  rw [hρ]
  exact ⟨h₁, h₂⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
