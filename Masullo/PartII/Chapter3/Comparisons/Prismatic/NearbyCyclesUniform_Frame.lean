module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_Graph
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.LinearAlgebra.StdBasis

/-!
# Recovering a functional from a section after scalar extension
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TensorProduct Algebra.FormallyUnramified

variable {R B U : Type*} [CommRing R] [CommRing B] [Algebra R B] [CommRing U] [Algebra R U]

/-- Finite projective coordinates. The vectors will subsequently be
rescaled so that they are integral for the chosen plus ring. -/
theorem exists_frame (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]
    [Module.Finite R B] [Module.Projective R B] :
    ∃ (n : ℕ) (v : Fin n → B) (l : Fin n → B →ₗ[R] R), ∀ x, ∑ i, l i x • v i = x := by
  obtain ⟨n, a, ha⟩ := Module.Finite.exists_fin' R B
  obtain ⟨b, hb⟩ := a.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ha)
  let w := Pi.basisFun R (Fin n)
  refine ⟨n, fun i => a (w i), fun i => (w.coord i).comp b, fun x => ?_⟩
  have h := congrArg a (w.sum_repr (b x))
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h.trans (LinearMap.congr_fun hb x)

/-- A change of ring reflecting unimodularity of each finite tuple. -/
@[expose] def ReflectsUnitRow (R U : Type*) [CommRing R] [CommRing U] [Algebra R U] : Prop :=
  ∀ {n : ℕ} (v : Fin n → R) (u : Fin n → U),
    ∑ i, algebraMap R U (v i) * u i = 1 → ∃ r : Fin n → R, ∑ i, v i * r i = 1

theorem functional_of_section [Module.Finite R B] [Module.Projective R B]
    (h : ReflectsUnitRow R U) (f : B →ₐ[R] U) {e : B} (he : f e = 1) :
    ∃ l : B →ₗ[R] R, l e = 1 := by
  obtain ⟨n, v, l, hv⟩ := exists_frame R B
  have hh := congrArg f (hv e)
  simp only [map_sum, Algebra.smul_def, map_mul, AlgHom.commutes, he] at hh
  obtain ⟨a, ha⟩ := h (fun i => l i e) (fun i => f (v i)) hh
  refine ⟨∑ i, a i • l i, ?_⟩
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans ha

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
