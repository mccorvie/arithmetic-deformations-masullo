module

public import Mathlib.RingTheory.Localization.BaseChange
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_WittField

/-!
# Localizing the first coefficient module

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Inverting one element whose powers are cofinal for divisibility produces
all fractions. The tensor module may have arbitrary torsion before this
localization.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open TensorProduct
open scoped TensorProduct nonZeroDivisors

variable {O : Type} [CommRing O] [IsDomain O] (K : Type) [Field K] [Algebra O K]
    [IsFractionRing O K] {Y : Type 1} [AddCommGroup Y] [Module O Y]


/-- The canonical map to the generic fibre of the first coefficient module. -/
@[expose] def toGeneric : Y →ₗ[O] K ⊗[O] Y :=
  TensorProduct.mk O K Y 1

theorem toGeneric_smul (s : O) (y : Y) :
    toGeneric (O := O) K (s • y) = algebraMap O K s • toGeneric (O := O) K y := by
  rw [IsScalarTower.algebraMap_smul, map_smul]

theorem toGeneric_clear (s : O) (hd : ∀ a : O, a ≠ 0 → ∃ n : ℕ, a ∣ s ^ n)
    (v : K ⊗[O] Y) : ∃ (n : ℕ) (y : Y), toGeneric (O := O) K y = algebraMap O K s ^ n • v := by
  let f := toGeneric (Y := Y) (O := O) K
  have : IsLocalizedModule O⁰ f := IsLocalization.tensorProduct_isLocalizedModule O⁰ K
  obtain ⟨⟨y,a⟩,ha⟩ := IsLocalizedModule.surj O⁰ f v
  change (a.val : O) • v = toGeneric (O := O) K y at ha
  obtain ⟨n,b,hb⟩ := hd a.val (nonZeroDivisors.ne_zero a.property)
  refine ⟨n,b • y,?_⟩
  rw [map_smul, ← ha, ← map_pow, IsScalarTower.algebraMap_smul, hb, mul_comm, mul_smul]

theorem toGeneric_torsion (s : O) (hd : ∀ a : O, a ≠ 0 → ∃ n : ℕ, a ∣ s ^ n)
    (y : Y) (hy : toGeneric (O := O) K y = 0) : ∃ n : ℕ, s ^ n • y = 0 := by
  let f := toGeneric (Y := Y) (O := O) K
  have : IsLocalizedModule O⁰ f := IsLocalization.tensorProduct_isLocalizedModule O⁰ K
  obtain ⟨a,ha⟩ := IsLocalizedModule.exists_of_eq (S := O⁰) (show f y = f 0 from
    hy.trans (map_zero f).symm)
  change (a.val : O) • y = a.val • (0 : Y) at ha
  obtain ⟨n,b,hb⟩ := hd a.val (nonZeroDivisors.ne_zero a.property)
  exact ⟨n,by rw [hb, mul_comm, mul_smul, ha, smul_zero, smul_zero]⟩

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
