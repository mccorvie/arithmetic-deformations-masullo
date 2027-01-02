module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_PrimeLocalization
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Frobenius on the localized module

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Allow the scalar automorphism to act on the field as well as on the
coefficient module. This gives the semilinear map used on the generic fibre.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open TensorProduct
open scoped TensorProduct nonZeroDivisors

variable {O : Type} [CommRing O] [IsDomain O] (K : Type) [Field K] [Algebra O K]
    [IsFractionRing O K] {Y : Type 1} [AddCommGroup Y] [Module O Y]

variable {p : ℕ} [Fact p.Prime] [CharP O p] [CharP K p]


/-- The p-power map on the field regarded as semilinear over the ring. -/
@[expose] def relativePower : K →ₛₗ[frobenius O p] K :=
  { toFun := fun z => z ^ p
    map_add' := map_add (frobenius K p)
    map_smul' := fun a z => by
      rw [frobenius_def, Algebra.smul_def, Algebra.smul_def, map_pow, mul_pow] }

variable (F : Y →ₛₗ[frobenius O p] Y)

theorem relative_power_smul (a : K) (v : K ⊗[O] Y) :
    TensorProduct.map (relativePower K) F (a • v) =
      iterateFrobenius K p 1 a • TensorProduct.map (relativePower K) F v := by
  induction v using TensorProduct.inductionOn with
  | tmul z y =>
    rw [TensorProduct.smul_tmul', map_tmul, map_tmul, TensorProduct.smul_tmul',
      iterateFrobenius_one_apply]
    change ((a * z) ^ p) ⊗ₜ[O] F y = (a ^ p * z ^ p) ⊗ₜ[O] F y
    rw [mul_pow]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

/-- Localized semilinear Frobenius, with the scalar map normalized to
the first iterate as in the fixed-vector theorem. -/
@[expose] def genericFrobenius : K ⊗[O] Y →ₛₗ[iterateFrobenius K p 1] K ⊗[O] Y :=
  { (TensorProduct.map (relativePower K) F).toAddMonoidHom with
    map_smul' := relative_power_smul K F }

theorem genericFrobenius_apply (y : Y) :
    genericFrobenius K F (toGeneric (O := O) K y) = toGeneric (O := O) K (F y) := by
  change TensorProduct.map (relativePower K) F ((1 : K) ⊗ₜ[O] y) = (1 : K) ⊗ₜ[O] F y
  rw [map_tmul]
  change ((1 : K) ^ p) ⊗ₜ[O] F y = (1 : K) ⊗ₜ[O] F y
  rw [one_pow]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
