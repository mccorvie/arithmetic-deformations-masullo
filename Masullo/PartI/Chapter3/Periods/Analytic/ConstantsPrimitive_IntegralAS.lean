module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PrimeMapInjective

/-!
# Integral Artin–Schreier operators

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Work at every integral denominator. The operators at adjacent powers
intertwine multiplication by s at the source with multiplication by
s^p at the target.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open scoped TensorProduct

variable {O : Type} [CommRing O] [IsDomain O] {p : ℕ} [Fact p.Prime] [CharP O p]
    {Y : Type 1} [AddCommGroup Y] [Module O Y] (s : O)
    (F : Y →ₛₗ[frobenius O p] Y)


/-- Clearing the denominator s^n in the Artin–Schreier map. -/
@[expose] def artinSchreierAt (n : ℕ) (y : Y) : Y :=
  F y - s ^ (n * (p - 1)) • y

theorem power_shift (m : ℕ) : m * (p - 1) + m = m * p := by
  calc
    _ = m * ((p - 1) + 1) := by rw [mul_add, mul_one]
    _ = m * p := by rw [Nat.sub_add_cancel (Fact.out : Nat.Prime p).one_le]

theorem artinSchreierAt_shift (n m : ℕ) (y : Y) :
    artinSchreierAt s F (n + m) (s ^ m • y) =
      s ^ (m * p) • artinSchreierAt s F n y := by
  rw [artinSchreierAt, artinSchreierAt, map_smulₛₗ, frobenius_def, ← pow_mul,
    smul_sub, ← mul_smul, ← mul_smul, ← pow_add, ← pow_add, add_mul,
    add_assoc, power_shift, add_comm (n * (p - 1))]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
