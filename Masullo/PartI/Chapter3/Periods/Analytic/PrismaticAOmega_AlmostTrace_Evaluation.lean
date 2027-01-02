module

public import TauCeti.RingTheory.Almost.Projective.Basic

/-!
# The ideal of linear evaluations at one

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6. A functional killing the obstruction to splitting need not be a trace.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur

open TensorProduct TauCeti.Almost

universe u

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- Values at one of linear functionals on S. -/
@[expose] def values : Ideal R := LinearMap.range (LinearMap.applyₗ (1 : S))

theorem mem_values (a : R) :
    a ∈ values R S ↔ ∃ f : S →ₗ[R] R, f 1 = a := Iff.rfl

theorem values_annihilate (f : S →ₗ[R] R) (x : R ⧸ values R S) :
    f 1 • x = 0 := by
  have h : f 1 ∈ values R S := (mem_values R S _).mpr ⟨f,rfl⟩
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr h,
    zero_mul]

theorem tensor_values_zero (d : (Module.Dual R S) ⊗[R] S) (s : S) (x : R ⧸ values R S) :
    (s * dualTensorHom R S S d 1) ⊗ₜ[R] x = 0 := by
  induction d using TensorProduct.inductionOn with
  | tmul f t =>
    rw [dualTensorHom_apply, mul_smul_comm, smul_tmul, values_annihilate, tmul_zero]
  | add d e hd he => rw [map_add, LinearMap.add_apply, mul_add, add_tmul, hd, he, add_zero]

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur
