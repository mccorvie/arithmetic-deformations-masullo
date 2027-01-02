module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticLocalRootsError_Division
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_TwistComplex

/-!
# Correcting integral roots in the tilt

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Correct a solution at one coefficient without inverting the parameter.
An error divisible by the mp-th power is removed by adding t^m times
an integral Artin–Schreier solution for the quotient.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite ProEtale AlmostCech
open Masullo.Complete.BettiLattices.FormalGluing
open AnalyticASRoot AnalyticCoker AnalyticLocalRootsError
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic


theorem correct_twist {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    (h : (p : R) = 0) (m : ℕ) (t b x z : R)
    (he : b - (x ^ p - t ^ (m * (p-1)) * x) = t ^ (p*m) * (z ^ p - z)) :
    (x + t ^ m * z) ^ p - t ^ (m * (p-1)) * (x + t ^ m * z) = b := by
  have : Fact p.Prime := ⟨hp⟩
  have hm : m * (p-1) + m = p * m := by
    rw [Nat.add_comm, twist_power p, Nat.mul_comm]
  rw [add_pow_prime_eq hp, h, zero_mul, zero_mul, zero_mul, add_zero, mul_pow, ← pow_mul,
    Nat.mul_comm m p, mul_add, ← mul_assoc _ (t ^ m), ← pow_add, hm]
  rw [mul_sub] at he
  linear_combination -he

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
    {Γ : Cᵒᵖ ⥤ CommRingCat.{0}} {p : Nat.Primes} [hp : Fact p.val.Prime] {c : Cyclo p}
    {b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C))}

local notation "F" => tiltedSheaf S Γ p.val
local notation "t(" V ")" => GlobalSection.val (tiltParameter S Γ c b (primeFlat c)) (op V)

theorem integral_root_at (G : StageGeometry S Γ c b) {V : (objects S).FullSubcategory}
    {n m : ℕ} (hn : p.val * m < p.val ^ n)
    (h : (p.val : (F).obj.obj (op V)) = 0) (a x : (F).obj.obj (op V))
    (hx : coefficient S Γ p.val n (op V) (x ^ p.val - t(V) ^ (m * (p.val-1)) * x) =
        coefficient S Γ p.val n (op V) a) :
    ∃ y : (F).obj.obj (op V), y ^ p.val - t(V) ^ (m * (p.val-1)) * y = a := by
  obtain ⟨s,z,he,_,hz,_⟩ := exists_root_of_coefficient_zero G hn
    (a - (x ^ p.val - t(V) ^ (m * (p.val-1)) * x)) (by rw [map_sub, hx, sub_self])
  exact ⟨_, correct_twist hp.out h m t(V) a x z (by rw [hz, he])⟩

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
