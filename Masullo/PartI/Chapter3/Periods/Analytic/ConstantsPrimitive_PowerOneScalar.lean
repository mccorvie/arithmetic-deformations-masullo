module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PowerOne
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_WittScalars

/-!
# Witt scalars on the first coefficient

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Modulo p, every map of Witt scalar rings intertwines the lifted Witt
Frobenius with the p-power map on the length-one quotient.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory ConstantsArrow TruncatedWittVector

variable (p : ℕ) [hp : Fact p.Prime] {T : Type 1} [CommRing T] (a : ZMod p →+* T)

local notation "B" => TruncatedWittVector p 1 T
local notation "R" => (ULift ℤ_[p] : Type 1)


variable (O : Type) [CommRing O] [CharP O p] [PerfectRing O p]

local notation "A" => (ULift (WittVector p O) : Type 1)

theorem onePower_wittPhi (b : A →+* B) (x : A) :
    onePower p a (b x) = b (wittPhi O x) := by
  have h : reduction O (wittPhi O x - x ^ p) = 0 := by
    rw [map_sub, reduction_phi, map_pow, sub_self]
  obtain ⟨u,hu⟩ := reduction_kernel O _ h
  have he := congrArg b hu
  rw [map_sub, map_pow, map_mul, map_natCast, one_prime_zero p a, zero_mul] at he
  exact (sub_eq_zero.mp he).symm

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
