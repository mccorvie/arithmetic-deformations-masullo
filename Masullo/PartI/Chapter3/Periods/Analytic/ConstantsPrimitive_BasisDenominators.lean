module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PrimeKernel

/-!
# Lifting a multiple of each vector

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Clear finitely many denominators in the localized target, then account for
the kernel of localization on the integral cohomology group.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open Module

universe u v w z
variable {A : Type u} [CommRing A] {Y : Type w} [AddCommGroup Y] [Module A Y]
    {K : Type v} [Field K] {V : Type z} [AddCommGroup V] [Module K V]
    (π : A →+* K) (ρ : Y →+ V)

variable (t : A)

private theorem common_power {ι : Type*} [Fintype ι]
    (hd : ∀ z : K, ∃ (n : ℕ) (a : A), π a = π t ^ n * z) (d : ι → K) :
    ∃ (n : ℕ) (c : ι → A), ∀ i, π (c i) = π t ^ n * d i := by
  choose m a ha using fun i => hd (d i)
  let n := Finset.univ.sup m
  refine ⟨n, fun i => t ^ (n - m i) * a i, fun i => ?_⟩
  have h : m i ≤ n := Finset.le_sup (f := m) (Finset.mem_univ i)
  rw [map_mul, map_pow, ha, ← mul_assoc, ← pow_add, Nat.sub_add_cancel h]

/-- A power of the chosen denominator sends each integral element into
the comparison image. The exponent may still depend on the element. -/
theorem multiple_in_range
    (hρ : ∀ a y, ρ (a • y) = π a • ρ y)
    (hd : ∀ z : K, ∃ (n : ℕ) (a : A), π a = π t ^ n * z)
    (ht : ∀ y, ρ y = 0 → ∃ n : ℕ, t ^ n • y = 0)
    {M : Type w} [AddCommGroup M] [Module A M] (q : M →ₗ[A] Y)
    {ι : Type*} [Fintype ι] (b : Basis ι K V) (u : ι → M)
    (h : ∀ i, ρ (q (u i)) = b i) (y : Y) :
    ∃ n : ℕ, t ^ n • y ∈ LinearMap.range q := by
  obtain ⟨n,c,hc⟩ := common_power π t hd (b.equivFun (ρ y))
  let a := ∑ i, c i • u i
  have ha : ρ (q a) = ρ (t ^ n • y) := by
    unfold a
    rw [map_sum, map_sum, hρ, map_pow]
    refine Eq.trans ?_ (congrArg (fun z : V => π t ^ n • z) (b.sum_equivFun (ρ y)))
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hρ, h, hc, mul_smul]
  obtain ⟨m,hm⟩ := ht (q a - t ^ n • y) (by rw [map_sub, ha, sub_self])
  rw [smul_sub, sub_eq_zero, ← mul_smul, ← pow_add] at hm
  exact ⟨m + n, t ^ m • a, (map_smul q _ _).trans hm⟩

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
