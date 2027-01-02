module

public import TauCeti.RingTheory.Huber.Pair
public import TauCeti.RingTheory.Huber.Uniform

/-!
# Continuity of integral maps into uniform Tate pairs
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TauCeti TauCeti.Huber

universe u
open Filter Pointwise Topology

variable {R : Type u} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [IsHuberRing R]
    {U : Type u} [CommRing U] [TopologicalSpace U] [IsTopologicalRing U] [IsHuberRing U]
    (p : ℕ) (P : Huber.Pair R) (Q : Huber.Pair U)

/-- A ring map preserving integral elements is continuous if the plus
ring of the target is bounded. The source need not be uniform. -/
theorem continuous_of_plus (hp : IsPseudoUniformizer (p : R))
    (hu : IsPseudoUniformizer (p : U)) (hb : IsBounded (Q.plus : Set U))
    (f : R →+* U) (hf : ∀ a ∈ P.plus, f a ∈ Q.plus) : Continuous f := by
  apply continuous_of_continuousAt_zero f
  rw [ContinuousAt, map_zero]
  refine tendsto_def.mpr fun W hW => ?_
  obtain ⟨n, hn⟩ := hb.exists_pow_mul_subset hu.isTopologicallyNilpotent hW
  have hset := (hp.isUnit.pow n).smul_mem_nhds_smul_iff
    (s := (P.plus : Set R)) (a := (0 : R))
  rw [smul_zero] at hset
  apply mem_of_superset (hset.mpr (P.isRingOfIntegralElements.isOpen.mem_nhds P.plus.zero_mem))
  rintro _ ⟨x, hx, rfl⟩
  change f ((p : R) ^ n * x) ∈ W
  rw [map_mul, map_pow, map_natCast]
  exact hn (Set.mul_mem_mul (Set.mem_singleton _) (hf x hx))

/-- In a uniform target the chosen plus ring is bounded. -/
theorem plus_bounded [IsUniform U] : IsBounded (Q.plus : Set U) :=
  IsUniform.isBounded_powerBoundedSubring.subset Q.isRingOfIntegralElements.le_powerBoundedSubring

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
