module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_BoundedRange

/-!
# Improving a bounded annihilator by Frobenius

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Use injective Frobenius and the fixed generators of an image to
remove a power from an annihilator of its cokernel.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open Module

universe u v w z
variable {A : Type u} [CommRing A] {Y : Type w} [AddCommGroup Y] [Module A Y]
    (t : A) (N : Submodule A Y)

variable (σ : A →+* A) (F : Y →+ Y)

/-- The image of a linear map spanned by Frobenius-fixed vectors is
saturated under inverse Frobenius when scalars have Frobenius roots. -/
theorem range_saturated (hσ : Function.Surjective σ) (hF : Function.Injective F)
    (h : ∀ a y, F (a • y) = σ a • F y)
    {M : Type w} [AddCommGroup M] [Module A M] (q : M →ₗ[A] Y)
    {ι : Type*} [Fintype ι] (u : ι → M)
    (hu : ∀ i, F (q (u i)) = q (u i))
    (he : ∀ m : M, ∃ c : ι → A, ∑ i, c i • u i = m)
    (y : Y) (hy : F y ∈ LinearMap.range q) : y ∈ LinearMap.range q := by
  obtain ⟨z,hz⟩ := hy
  obtain ⟨c, rfl⟩ := he z
  choose d hd using fun i => hσ (c i)
  refine ⟨∑ i, d i • u i, hF ?_⟩
  rw [← hz, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, h, hu, hd, map_smul]

/-- A uniformly bounded quotient stable under inverse Frobenius is killed
by every x for which t divides a power of x and Frobenius sends x to x^p. -/
theorem annihilate_of_power (p : ℕ) [Fact p.Prime]
    (h : ∀ a y, F (a • y) = σ a • F y)
    (hs : ∀ y, F y ∈ N → y ∈ N)
    (hb : ∃ n : ℕ, ∀ y : Y, t ^ n • y ∈ N)
    (x : A) (hx : σ x = x ^ p) (ht : ∃ k : ℕ, t ∣ x ^ k) :
    ∀ y : Y, x • y ∈ N := by
  have step (m : ℕ) (hm : ∀ y : Y, x ^ (p ^ m) • y ∈ N) :
      ∀ y : Y, x • y ∈ N := by
    induction m with
    | zero => rw [pow_zero] at hm; simpa only [pow_one] using hm
    | succ m ih =>
      refine ih fun y => hs _ ?_
      rw [h, map_pow, hx, ← pow_mul, ← pow_succ']
      exact hm _
  obtain ⟨n, hn⟩ := hb
  obtain ⟨k, hk⟩ := ht
  have hd : t ^ n ∣ x ^ (p ^ (k*n)) := by
    refine dvd_trans (pow_dvd_pow_of_dvd hk n) ?_
    rw [← pow_mul]
    exact pow_dvd_pow _ (Nat.lt_pow_self (Fact.out : Nat.Prime p).one_lt).le
  obtain ⟨b, e⟩ := hd
  refine step (k*n) fun y => ?_
  rw [e, mul_smul]
  exact hn _

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
