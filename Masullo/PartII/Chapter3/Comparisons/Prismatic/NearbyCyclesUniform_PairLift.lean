module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_CompletePlus

/-!
# Unique lifting of finite étale chart maps on complete Huber pairs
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

/-- Maps to an arbitrary finite étale chart over D descend across
the completion of the integral elements of a complete Huber pair.
The specified map j need only be the canonical one on integral elements. -/
theorem lift_chart_map [CompleteSpace R] [T0Space R] (hp : IsPseudoUniformizer (p : R))
    {U : Type u} [CommRing U] [Algebra (V) U] [IsLocalization.Away (p : V) U]
    (j : R →+* U) (hj : ∀ x : P.plus,
      j x = algebraMap (V) U (algebraMap P.plus (V) x))
    {D B : Type u} [CommRing D] [CommRing B] [Algebra D B] [Module.Finite D B]
    [Algebra.Etale D B] (f : D →+* R) (g : B →+* U)
    (he : g.comp (algebraMap D B) = j.comp f) :
    ∃! k : B →+* R, k.comp (algebraMap D B) = f ∧ j.comp k = g := by
  let : Algebra P.plus U := ((algebraMap (V) U).comp (algebraMap P.plus (V))).toAlgebra
  let : Algebra R U := j.toAlgebra
  let : Algebra D R := f.toAlgebra
  let : Algebra D U := (j.comp f).toAlgebra
  let : IsScalarTower P.plus (V) U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower P.plus R U := IsScalarTower.of_algebraMap_eq fun x => (hj x).symm
  let : IsScalarTower D R U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := plus_away p P hp
  have hb := chart_maps_completion (R := R) (U := U) p (plus_henselian p P hp)
    (plus_regular p P hp) D B
  let g' : B →ₐ[D] U := { g with commutes' := fun d => DFunLike.congr_fun he d }
  obtain ⟨k, hk⟩ := hb.2 g'
  refine ⟨k.toRingHom, ⟨RingHom.ext fun d => k.commutes d,
    RingHom.ext fun b => DFunLike.congr_fun hk b⟩, ?_⟩
  rintro z ⟨hz, hz'⟩
  let z' : B →ₐ[D] R := { z with commutes' := fun d => DFunLike.congr_fun hz d }
  have e : z' = k := hb.1 ((AlgHom.ext fun b => DFunLike.congr_fun hz' b).trans hk.symm)
  exact congrArg AlgHom.toRingHom e

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
