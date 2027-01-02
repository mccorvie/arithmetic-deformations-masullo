module

public import Mathlib.RingTheory.Unramified.Finite

/-!
# Finite étale sections from their diagonal graph
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TensorProduct Algebra.FormallyUnramified

variable {R B U : Type*} [CommRing R] [CommRing B] [Algebra R B] [CommRing U] [Algebra R U]

/-- The diagonal identity on the graph of a section implies that the
graph is generated as a module by its defining idempotent. -/
theorem scalar_graph {e : B} (l : B →ₗ[R] R) (hl : l e = 1)
    (hd : ∀ x : B, (x * e) ⊗ₜ[R] e = e ⊗ₜ[R] (x * e)) (x : B) :
    l (x * e) • e = x * e := by
  let v := (TensorProduct.lid R B).toLinearMap.comp
    (TensorProduct.map l (LinearMap.id (R := R) (M := B)))
  have h := congrArg v (hd x)
  simp only [v, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, hl, one_smul] at h
  exact h

/-- Recover the algebra section from a graph and a linear retraction. -/
@[expose] def graphSection {e : B} (l : B →ₗ[R] R) (hl : l e = 1)
    (hd : ∀ x : B, (x * e) ⊗ₜ[R] e = e ⊗ₜ[R] (x * e)) : B →ₐ[R] R where
  toFun x := l (x * e)
  map_one' := by rw [one_mul, hl]
  map_zero' := by rw [zero_mul, map_zero]
  map_add' x y := by rw [add_mul, map_add]
  map_mul' x y := by
    conv_lhs => rw [mul_assoc, ← scalar_graph l hl hd y, mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
  commutes' r := by rw [← Algebra.smul_def, map_smul, hl, smul_eq_mul, mul_one]; rfl

theorem graphSection_apply {e : B} (l : B →ₗ[R] R) (hl : l e = 1)
    (hd : ∀ x : B, (x * e) ⊗ₜ[R] e = e ⊗ₜ[R] (x * e))
    (f : B →ₐ[R] U) (he : f e = 1) :
    (Algebra.ofId R U).comp (graphSection l hl hd) = f := by
  ext x
  have h := congrArg f (scalar_graph l hl hd x)
  rw [map_smul, map_mul f, he, mul_one, Algebra.smul_def, mul_one] at h
  exact h

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
