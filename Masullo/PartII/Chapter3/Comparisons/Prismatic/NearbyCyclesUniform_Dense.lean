module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_ExtendUniform
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_CompletePlus
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_GenericPrecision

/-!
# Density on the Tate rings after completing integral elements
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TauCeti TauCeti.Huber

universe u
open Pointwise

variable {R : Type u} [CommRing R] [UniformSpace R] [IsTopologicalRing R] [IsHuberRing R]
    {U : Type u} [CommRing U] [UniformSpace U] [IsTopologicalRing U] [IsHuberRing U]
    {P : Huber.Pair R} {Q : Huber.Pair U}
    (p : ℕ)
local notation "Cₚ(" A ")" => AdicCompletion (Ideal.span {(p : A)}) A

theorem dense_plus {A : Type u} [CommRing A] {B : Type u} [CommRing B]
    (e : Cₚ(A) ≃+* B) {j : A →+* B} (hj : j = e.toRingHom.comp (algebraMap A _))
    (n : ℕ) (x : B) : ∃ a : A, (p : B) ^ n ∣ x - j a := by
  obtain ⟨a, z, hz⟩ := completion_dense p A n (e.symm x)
  refine ⟨a, e z, ?_⟩
  rw [hj]
  have hx := congrArg e hz
  rw [map_sub, e.apply_symm_apply, map_mul, map_pow, map_natCast] at hx
  exact hx

/-- The completion map has dense image in the uniform target, even
if the original topology on the source is strictly finer. -/
theorem dense_generic (hp : IsPseudoUniformizer (p : R))
    (hu : IsPseudoUniformizer (p : U)) (e : Cₚ(P.plus) ≃+* Q.plus)
    (j : P.Hom Q) (hj : onPlus j = e.toRingHom.comp (algebraMap P.plus _))
    (hb : IsBounded (Q.plus : Set U)) : DenseRange j.toRingHom := by
  let : Algebra P.plus Q.plus := (onPlus j).toAlgebra
  let : Algebra R U := j.toRingHom.toAlgebra
  let : Algebra P.plus U := (j.toRingHom.comp P.plus.subtype).toAlgebra
  have : IsScalarTower P.plus R U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower P.plus Q.plus U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := plus_away p P hp
  have := plus_away p Q hu
  intro y
  apply mem_closure_iff_nhds_zero.mpr
  intro W hW
  obtain ⟨n, hn⟩ := hb.exists_pow_mul_subset hu.isTopologicallyNilpotent hW
  obtain ⟨x, a, ha⟩ := generic_dense (R := R) (U := U) p (dense_plus p e hj) n y
  refine ⟨j.toRingHom x, ⟨_, rfl⟩, ?_⟩
  change algebraMap R U x - y ∈ W
  rw [← neg_sub, ha, ← mul_neg]
  exact hn (Set.mul_mem_mul (Set.mem_singleton _) (Q.plus.neg_mem a.property))

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
