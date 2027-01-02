module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_IntegralASBound

/-!
# Killing a boundary after increasing its denominator

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Clear a solution of the generic Artin–Schreier equation to make an
integral class lie in the image of the corresponding integral operator.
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


theorem artinSchreierAt_image (hs : s ≠ 0) (hd : ∀ z : O, z ≠ 0 → ∃ n : ℕ, z ∣ s ^ n)
    (hsur : Function.Surjective (fun v : K ⊗[O] Y => T v - v))
    (n : ℕ) (z : Y) :
    ∃ (m : ℕ) (y : Y), artinSchreierAt s F (n + m) y = s ^ (m * p) • z := by
  have hu : a ≠ 0 :=
    fun h => hs (IsFractionRing.injective O K (h.trans (map_zero _).symm))
  obtain ⟨v,hv⟩ := hsur ((a ^ (n * p))⁻¹ • ι z)
  change T v - v = (a ^ (n * p))⁻¹ • ι z at hv
  obtain ⟨m,y,hy⟩ := toGeneric_clear K s hd v
  have he : ι (s ^ n • y) = a ^ (n + m) • v := by
    rw [toGeneric_smul, map_pow, hy, pow_add, mul_smul]
  have hw : ι (artinSchreierAt s F (n + m) (s ^ n • y)) = ι (s ^ (m * p) • z) := by
    rw [artinSchreierAt_generic s F K (n + m) _ v he, hv, toGeneric_smul, map_pow,
      add_mul, add_comm (n * p), pow_add, mul_smul, smul_inv_smul₀ (pow_ne_zero _ hu)]
  obtain ⟨k,hk⟩ := artinSchreierAt_clear s F K hd (n + m) _ _ hw
  rw [add_assoc, ← mul_smul (s ^ (k * p)), ← pow_add, add_comm (k * p), ← add_mul] at hk
  exact ⟨m + k,_,hk⟩

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
