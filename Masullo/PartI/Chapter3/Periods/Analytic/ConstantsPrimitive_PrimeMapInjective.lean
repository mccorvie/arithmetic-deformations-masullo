module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PrimeMap

/-!
# Injectivity after scalar localization

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Frobenius changes the power in the annihilator of a torsion class. Once
the power is increased accordingly, injectivity on integral classes suffices.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open TensorProduct
open scoped TensorProduct nonZeroDivisors

variable {O : Type} [CommRing O] [IsDomain O] (K : Type) [Field K] [Algebra O K]
    [IsFractionRing O K] {Y : Type 1} [AddCommGroup Y] [Module O Y]

variable {p : ℕ} [Fact p.Prime] [CharP O p] [CharP K p]


theorem genericFrobenius_injective (s : O) (hs : s ≠ 0)
    (hd : ∀ a : O, a ≠ 0 → ∃ n : ℕ, a ∣ s ^ n)
    (F : Y →ₛₗ[frobenius O p] Y) (hF : Function.Injective F) :
    Function.Injective (genericFrobenius K F) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  obtain ⟨n,y,hy⟩ := toGeneric_clear K s hd v
  have h : toGeneric (O := O) K (F y) = 0 := by
    rw [← genericFrobenius_apply K F y, hy, map_smulₛₗ, hv, smul_zero]
  obtain ⟨m,hm⟩ := toGeneric_torsion K s hd (F y) h
  have hm' : s ^ m • y = 0 := by
    apply hF
    rw [map_zero, map_smulₛₗ, frobenius_def]
    obtain ⟨a,ha⟩ := dvd_pow_self (s ^ m) (Fact.out : Nat.Prime p).ne_zero
    rw [ha, mul_comm, mul_smul, hm, smul_zero]
  have hm'' := congrArg (toGeneric (O := O) K) hm'
  rw [toGeneric_smul, hy, map_pow, map_zero] at hm''
  have hu : algebraMap O K s ≠ 0 :=
    fun h => hs (IsFractionRing.injective O K (h.trans (map_zero _).symm))
  exact (smul_eq_zero.mp ((smul_eq_zero.mp hm'').resolve_left
    (pow_ne_zero _ hu))).resolve_left (pow_ne_zero _ hu)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
