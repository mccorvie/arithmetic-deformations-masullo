module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_Approximation
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_Frame
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_IntegralIdempotents

/-!
# Reflection of unimodular rows across completion
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

universe u

section Error
variable {A R : Type u} [CommRing A] [CommRing R] [Algebra A R] (p : ℕ)

theorem unit_of_error (hA : HenselianPair A (Ideal.span {(p : A)}))
    {x : R} (h : Within p A 1 (x - 1)) : IsUnit x := by
  obtain ⟨a, ha⟩ := h
  have hx : x = algebraMap A R (p * a + 1) := by
    rw [map_add, map_mul, map_natCast, map_one, ← sub_eq_iff_eq_add, ha, pow_one]
  rw [hx]
  apply IsUnit.map
  apply Ideal.isUnit_of_sub_one_mem_jacobson
  rw [← Ideal.jacobson_bot, add_sub_cancel_right]
  exact hA.1 (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))

end Error



variable {A V : Type u} [CommRing A] [CommRing V] [Algebra A V]
variable {R U : Type u} [CommRing R] [CommRing U]
variable [Algebra A R] [Algebra V U] [Algebra R U] [Algebra A U]
variable [IsScalarTower A R U] [IsScalarTower A V U]
variable (p : ℕ)
variable [IsLocalization.Away (p : A) R] [IsLocalization.Away (p : V) U]

theorem reflectsUnitRow (hA : HenselianPair A (Ideal.span {(p : A)})) (hv : IsRegular (p : V))
    (hd : ∀ (n : ℕ) (x : V), ∃ a : A, (p : V)^n ∣ x - algebraMap A V a)
    (hr : ∀ (n : ℕ) (a : A), (p : V)^n ∣ algebraMap A V a → (p : A)^n ∣ a) :
    ReflectsUnitRow R U := by
  intro n v x hx
  let F : (Fin n → U) → U := fun t => ∑ i, algebraMap R U (v i) * t i
  have hF : Controlled p V x F :=
    Controlled.sum (H := fun i t => algebraMap R U (v i) * t i)
      (fun i => (Controlled.const _).mul (Controlled.proj i))
  obtain ⟨r, _, h⟩ := approximate_tuple (R := R) p hd x (fun _ : Unit => F) (fun _ => hF)
  have hu : IsUnit (∑ i, v i * r i) := by
    apply unit_of_error p hA
    apply generic_reflects (U := U) p hv hr
    rw [map_sub, map_one, map_sum]
    have hc := h ()
    change F x = 1 at hx
    rw [hx] at hc
    simpa only [F, Function.comp_apply, map_mul] using hc
  obtain ⟨t, ht⟩ := hu.exists_right_inv
  exact ⟨fun i => r i * t, by simp only [← mul_assoc, ← Finset.sum_mul, ht]⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
