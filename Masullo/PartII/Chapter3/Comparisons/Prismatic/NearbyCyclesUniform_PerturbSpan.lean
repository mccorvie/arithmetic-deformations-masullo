module

public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Preserving the openness bound under perturbation of generators
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

universe u
variable {A V : Type u} [CommRing A] [CommRing V] [Algebra A V] (p : ℕ)

private theorem close_span (m : ℕ)
    (hd : ∀ x : V, ∃ a : A, (p : V)^m ∣ x - algebraMap A V a)
    (J : Ideal A) (S : Set V)
    (hS : ∀ x ∈ S, ∃ a ∈ J, (p : V)^m ∣ x - algebraMap A V a)
    {x : V} (hx : x ∈ Ideal.span S) :
    ∃ a ∈ J, (p : V)^m ∣ x - algebraMap A V a := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => exact ⟨0, J.zero_mem, by rw [map_zero, sub_self]; exact dvd_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, he⟩ := hx
    obtain ⟨b, hb, hf⟩ := hy
    refine ⟨a + b, J.add_mem ha hb, ?_⟩
    rw [map_add, add_sub_add_comm]
    exact dvd_add he hf
  | smul r x _ hx =>
    obtain ⟨a, ha, he⟩ := hx
    obtain ⟨b, hb⟩ := hd r
    refine ⟨b * a, J.mul_mem_left _ ha, ?_⟩
    rw [smul_eq_mul, map_mul, ← sub_add_sub_cancel (r * x) (r * algebraMap A V a),
      ← mul_sub, ← sub_mul]
    exact dvd_add (dvd_mul_of_dvd_right he _) (dvd_mul_of_dvd_left hb _)

/-- Errors divisible by p times x do not change its associatedness class. -/
theorem associated_of_error (hA : (p : A) ∈ Ring.jacobson A) {x y : A}
    (h : x * (p : A) ∣ y - x) : Associated x y := by
  obtain ⟨c, hc⟩ := h
  have hu : IsUnit (1 + p * c) := by
    apply Ideal.isUnit_of_sub_one_mem_jacobson
    rw [add_sub_cancel_left]
    exact (Ring.jacobson A).mul_mem_right _ hA
  refine ⟨hu.unit, ?_⟩
  rw [hu.unit_spec, mul_add, mul_one, ← mul_assoc, ← hc, add_sub_cancel]

/-- For approximation to precision k+1, the approximating ideal contains
the same p^k, including when k is zero. Only one reduction level is used. -/
theorem perturb_span (hA : (p : A) ∈ Ring.jacobson A) {k : ℕ}
    (hd : ∀ x : V, ∃ a : A, (p : V)^(k+1) ∣ x - algebraMap A V a)
    (hr : ∀ a : A, (p : V)^(k+1) ∣ algebraMap A V a → (p : A)^(k+1) ∣ a)
    (J : Ideal A) (S : Set V)
    (hS : ∀ x ∈ S, ∃ a ∈ J, (p : V)^(k+1) ∣ x - algebraMap A V a)
    (hk : (p : V)^k ∈ Ideal.span S) : (p : A)^k ∈ J := by
  obtain ⟨a, ha, he⟩ := close_span p (k+1) hd J S hS hk
  have hdv : (p : A)^k * p ∣ a - (p : A)^k := by
    rw [← pow_succ, dvd_sub_comm]
    apply hr
    rwa [map_sub, map_pow, map_natCast]
  exact J.mem_of_dvd (associated_of_error p hA hdv).symm.dvd ha

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
