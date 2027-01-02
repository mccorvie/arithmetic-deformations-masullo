module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_IntegralAS

/-!
# Clearing denominators in the Artin–Schreier sequence

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
A solution in the fraction field gives an integral solution after a
common increase of the denominator. Allow torsion in the original
module by clearing a second power.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open scoped TensorProduct

variable {O : Type} [CommRing O] [IsDomain O] {p : ℕ} [Fact p.Prime] [CharP O p]
    {Y : Type 1} [AddCommGroup Y] [Module O Y] (s : O)
    (F : Y →ₛₗ[frobenius O p] Y)

variable (K : Type) [Field K] [Algebra O K] [IsFractionRing O K] [CharP K p]

local notation "ι" => toGeneric (O := O) K
local notation "a" => algebraMap O K s
local notation "T" => genericFrobenius K F


theorem artinSchreierAt_generic (n : ℕ) (y : Y) (v : K ⊗[O] Y)
    (hy : ι y = a ^ n • v) :
    ι (artinSchreierAt s F n y) = a ^ (n * p) • (T v - v) := by
  rw [artinSchreierAt, map_sub, ← genericFrobenius_apply K F,
    toGeneric_smul, map_pow, hy, map_smulₛₗ, iterateFrobenius_one_apply,
    ← pow_mul, ← mul_smul, ← pow_add, power_shift, smul_sub]

theorem generic_equality_clear (hd : ∀ z : O, z ≠ 0 → ∃ n : ℕ, z ∣ s ^ n)
    (y z : Y) (h : ι y = ι z) :
    ∃ m : ℕ, s ^ (m * p) • y = s ^ (m * p) • z := by
  obtain ⟨m,hm⟩ := toGeneric_torsion K s hd (y - z) (by rw [map_sub, h, sub_self])
  obtain ⟨d,hd'⟩ := pow_dvd_pow s (Nat.le_mul_of_pos_right m (Fact.out : Nat.Prime p).pos)
  exact ⟨m,sub_eq_zero.mp (by rw [← smul_sub, hd', mul_comm, mul_smul, hm, smul_zero])⟩

theorem artinSchreierAt_clear (hd : ∀ z : O, z ≠ 0 → ∃ n : ℕ, z ∣ s ^ n)
    (n : ℕ) (y z : Y) (h : ι (artinSchreierAt s F n y) = ι z) :
    ∃ m : ℕ, artinSchreierAt s F (n + m) (s ^ m • y) = s ^ (m * p) • z := by
  obtain ⟨m,hm⟩ := generic_equality_clear s K hd _ _ h
  exact ⟨m,(artinSchreierAt_shift s F n m y).trans hm⟩

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
