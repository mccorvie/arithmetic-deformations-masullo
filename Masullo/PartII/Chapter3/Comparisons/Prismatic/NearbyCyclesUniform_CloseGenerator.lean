module

public import Mathlib.RingTheory.Nakayama
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div

/-!
# Nakayama for a generator perturbed modulo p
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

universe u
open Polynomial

variable {V B D : Type u} [CommRing V] [CommRing B] [CommRing D] [Algebra V B] [Algebra V D]
variable (p : ℕ)

/-- A map onto one generator modulo p is surjective when the target
is a monogenic finite algebra and p is in the Jacobson radical. -/
theorem surjective_of_close_generator [Module.Finite V D] (hp : (p : V) ∈ Ring.jacobson V)
    (f : B →ₐ[V] D) (a : D) (ha : Function.Surjective (aeval (R := V) a))
    (b : B) (hb : (p : D) ∣ f b - a) : Function.Surjective f := by
  change Function.Surjective f.toLinearMap
  rw [← LinearMap.range_eq_top, eq_top_iff]
  have hi : Ideal.span {(p : V)} ≤ Ring.jacobson V :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp)
  apply Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top hi
  rintro x _
  obtain ⟨P, rfl⟩ := ha x
  have h : (p : D) ∣ aeval a P - f (aeval b P) := by
    rw [← AlgHom.comp_apply, ← aeval_algHom, ← eval_map_algebraMap, ← eval_map_algebraMap]
    exact (dvd_sub_comm.mp hb).trans (sub_dvd_eval_sub _ _ _)
  refine Submodule.mem_sup.mpr ⟨f (aeval b P), ⟨aeval b P, rfl⟩,
    aeval a P - f (aeval b P), ?_, add_sub_cancel _ _⟩
  obtain ⟨z, hz⟩ := h
  rw [hz, ← map_natCast (algebraMap V D) p, ← Algebra.smul_def]
  exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) Submodule.mem_top

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
