module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Lift

/-!
# Precision change for the lifted modules

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The inclusion and reduction act in either order as multiplication by p.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Finite

open CategoryTheory CategoryTheory.Limits Opposite ConstantsArrow

variable (p : ℕ) [Fact p.Prime]

local notation "R" => (ULift ℤ_[p] : Type 1)
local notation "M(" k ")" => ZMod (p ^ (k : ℕ))
local notation "T(" k ")" => via (modPower p k)

/-- Reduction through any number of levels. -/
def project {j k : ℕ} (h : j ≤ k) : T(k) ⟶ T(j) :=
  overMap _ _ (ULift.ringEquiv.symm.toRingHom.comp
    ((ZMod.castHom (pow_dvd_pow p h) _).comp ULift.ringEquiv.toRingHom))
    (RingHom.ext fun x => congrArg ULift.up (RingHom.congr_fun
      (PadicInt.zmod_cast_comp_toZModPow j k h) x.down))

theorem project_int {j k : ℕ} (h : j ≤ k) (z : ℤ) :
    project p h (ULift.up (z : M(k))) = ULift.up (z : M(j)) :=
  congrArg ULift.up (map_intCast (ZMod.castHom (pow_dvd_pow p h) M(j)) z)

theorem project_id (k : ℕ) : project p (le_refl k) = 𝟙 T(k) := by
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨z,rfl⟩ := repr_int p k x
  exact project_int p _ z

theorem reduce_project {j k : ℕ} (h : j ≤ k) :
    reduce p k ≫ project p h = project p (h.trans k.le_succ) := by
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨z,rfl⟩ := repr_int p (k+1) x
  change project p h (reduce p k (ULift.up (z : M(k+1)))) = _
  rw [reduce_int, project_int, project_int]

private theorem scalar_int (k : ℕ) (z : ℤ) :
    (p • 𝟙 T(k)) (ULift.up (z : M(k))) =
      ULift.up ((((p : ℤ) * z : ℤ) : M(k))) := by
  apply ULift.ext
  change p • (z : M(k)) = _
  simp only [Int.cast_mul, Int.cast_natCast, nsmul_eq_mul]

theorem raise_reduce (k : ℕ) : raise p k ≫ reduce p k = p • 𝟙 T(k) := by
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨z,rfl⟩ := repr_int p k x
  change reduce p k (raise p k (ULift.up (z : M(k)))) = _
  rw [raise_int, reduce_int, scalar_int]

theorem reduce_raise (k : ℕ) : reduce p k ≫ raise p k = p • 𝟙 T(k+1) := by
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨z,rfl⟩ := repr_int p (k+1) x
  change raise p k (reduce p k (ULift.up (z : M(k+1)))) = _
  rw [reduce_int, raise_int, scalar_int]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Finite
