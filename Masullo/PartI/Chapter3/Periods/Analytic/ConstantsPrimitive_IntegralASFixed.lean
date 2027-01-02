module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_IntegralASBound

/-!
# Lifting fixed points using the integral sequences

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Exactness in the middle at every integral denominator gives all
Frobenius-fixed points of the generic fibre.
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


theorem artinSchreierAt_fixed (hs : s ≠ 0) (hd : ∀ z : O, z ≠ 0 → ∃ n : ℕ, z ∣ s ^ n)
    {X : Type 1} (j : X → Y)
    (h : ∀ (n : ℕ) y, artinSchreierAt s F n y = 0 → ∃ x, s ^ n • j x = y)
    (v : K ⊗[O] Y) (hv : T v = v) : ∃ x, ι (j x) = v := by
  obtain ⟨n,y,hy⟩ := toGeneric_clear K s hd v
  have hz : ι (artinSchreierAt s F n y) = ι (0 : Y) := by
    rw [artinSchreierAt_generic s F K n y v hy, hv, sub_self, smul_zero, map_zero]
  obtain ⟨m,hm⟩ := artinSchreierAt_clear s F K hd n y 0 hz
  rw [smul_zero] at hm
  obtain ⟨x,hx⟩ := h _ _ hm
  have e := congrArg ι hx
  rw [toGeneric_smul, toGeneric_smul, map_pow, map_pow, hy,
    ← mul_smul, ← pow_add, add_comm m n] at e
  have hu : a ≠ 0 :=
    fun h => hs (IsFractionRing.injective O K (h.trans (map_zero _).symm))
  refine ⟨x,sub_eq_zero.mp ?_⟩
  exact (smul_eq_zero.mp (show a ^ (n + m) • (ι (j x) - v) = 0 from
    by rw [smul_sub, e, sub_self])).resolve_left (pow_ne_zero _ hu)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
