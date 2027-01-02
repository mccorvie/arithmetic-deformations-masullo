module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AlmostTrace_Evaluation

/-!
# Almost finite projectivity and the obstruction module

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6. Use the image of the dual tensor map to kill the extended obstruction module.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur

open TensorProduct TauCeti.Almost

universe u

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

theorem values_tensor_almostZero (J : BasicSetup R)
    (hp : J.IsAlmostFiniteProjective S) :
    J.IsAlmostZero (S ⊗[R] (R ⧸ values R S)) := by
  apply BasicSetup.isAlmostZero_iff.mpr
  intro a ha z
  obtain ⟨d,hd⟩ := BasicSetup.isAlmostFiniteProjective_iff_smul_id_mem_range.mp hp a ha
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add, hx, hy, add_zero]
  | tmul s x =>
    have h := tensor_values_zero R S d s x
    rw [hd, LinearMap.smul_apply, LinearMap.id_apply, mul_smul_comm, mul_one,
      ← TensorProduct.smul_tmul'] at h
    exact h

theorem functional_of_detection (J : BasicSetup R) (hp : J.IsAlmostFiniteProjective S)
    (detect : J.IsAlmostZero (S ⊗[R] (R ⧸ values R S)) → J.IsAlmostZero (R ⧸ values R S))
    (a : R) (ha : a ∈ J.ideal) : ∃ f : S →ₗ[R] R, f 1 = a := by
  have h := BasicSetup.isAlmostZero_iff.mp (detect (values_tensor_almostZero R S J hp))
    a ha 1
  rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq] at h
  exact (mem_values R S a).mp (Ideal.Quotient.eq_zero_iff_mem.mp h)

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur
