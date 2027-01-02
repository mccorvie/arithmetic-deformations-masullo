module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_TwistComplex
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCoker_Kernel

/-!
# Untwisting a root in the rational tilt

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
In the localization the parameter is invertible. Dividing the
twisted root by its power produces an ordinary Frobenius-fixed
section.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Complete.BettiLattices.FormalGluing.AnalyticCoker

variable {p : ℕ} [hp : Fact p.Prime]


theorem untwist_root {A B : Type*} [CommRing A] [CommRing B] (j : A →+* B)
    (t : A) (ht : IsUnit (j t)) (n : ℕ) (x : A)
    (hx : x ^ p - t ^ (n * (p-1)) * x = 0) :
    ∃ y : B, y ^ p = y ∧ (j t) ^ n * y = j x := by
  obtain ⟨y,hy⟩ : j t ^ n ∣ j x := (ht.pow n).dvd
  refine ⟨y,?_,hy.symm⟩
  have he := congrArg j (sub_eq_zero.mp hx)
  rw [map_pow, map_mul, map_pow, hy, mul_pow, ← pow_mul, ← mul_assoc, ← pow_add,
    Nat.add_comm _ n, twist_power p n] at he
  exact (ht.pow (n * p)).mul_left_cancel he

theorem detect_residue {A B : Type*} [CommRing A] [CommRing B] (j : A →+* B)
    (t : A) (ht : IsUnit (j t)) (n : ℕ) (z : ℤ) (h : (p : B) = 0)
    (hz : t ^ n * z = 0) : (z : ZMod p) = 0 ∨ (1 : B) = 0 := by
  by_cases h₀ : (z : ZMod p) = 0
  · exact Or.inl h₀
  refine Or.inr (one_eq_zero_of_residueHom p h h₀ ?_)
  have e := congrArg j hz
  rw [map_mul, map_pow, map_intCast, map_zero] at e
  rw [residueHom_intCast]
  exact (ht.pow n).mul_left_cancel (e.trans (mul_zero _).symm)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
