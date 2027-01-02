module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Scalar

/-!
# The two short exact sequences of coefficients

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Identify the kernel of reduction to exponent j by multiplication by
the j-th power of p on integer representatives.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Finite

open CategoryTheory CategoryTheory.Limits Opposite ConstantsArrow

variable (p : ℕ) [Fact p.Prime]

local notation "R" => (ULift ℤ_[p] : Type 1)
local notation "M(" k ")" => ZMod (p ^ (k : ℕ))
local notation "T(" k ")" => via (modPower p k)

private theorem short_of_int (k j : ℕ) (f : T(k) ⟶ T(k+j))
    (hf : ∀ z : ℤ, f (ULift.up (z : M(k))) = ULift.up ((((p : ℤ)^j * z : ℤ) : M(k+j)))) :
    ∃ h, (ShortComplex.mk f (project p (Nat.le_add_left j k)) h).ShortExact := by
  let g := project p (Nat.le_add_left j k)
  have hz : f ≫ g = 0 := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨z,rfl⟩ := repr_int p k x
    change project p (Nat.le_add_left j k) (f (ULift.up (z : M(k)))) = 0
    rw [hf, project_int]
    apply ULift.ext
    change ((((p : ℤ)^j * z : ℤ) : M(j))) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
    exact dvd_mul_right _ _
  refine ⟨hz, ShortComplex.ShortExact.mk' ((ShortComplex.moduleCat_exact_iff _).mpr ?_)
    ((ModuleCat.mono_iff_injective _).mpr ?_) ((ModuleCat.epi_iff_surjective _).mpr ?_)⟩
  · intro x hx
    obtain ⟨z,rfl⟩ := repr_int p (k+j) x
    change project p (Nat.le_add_left j k) (ULift.up (z : M(k+j))) = 0 at hx
    rw [project_int] at hx
    have h : (z : M(j)) = 0 := congrArg (fun u : ULift.{1} M(j) => u.down) hx
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow] at h
    obtain ⟨w,rfl⟩ := h
    exact ⟨_,hf w⟩
  · apply (injective_iff_map_eq_zero f.hom).mpr
    intro x hx
    obtain ⟨z,rfl⟩ := repr_int p k x
    change f (ULift.up (z : M(k))) = 0 at hx
    rw [hf] at hx
    have h : ((((p : ℤ)^j * z : ℤ) : M(k+j))) = 0 :=
      congrArg (fun u : ULift.{1} M(k+j) => u.down) hx
    have hp : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, Nat.add_comm, pow_add,
      mul_dvd_mul_iff_left (pow_ne_zero _ hp)] at h
    apply ULift.ext
    change (z : M(k)) = 0
    rwa [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
  · intro x
    obtain ⟨z,rfl⟩ := repr_int p j x
    exact ⟨_,project_int p (Nat.le_add_left j k) z⟩

theorem short_one (k : ℕ) :
    ∃ h, (ShortComplex.mk (raise p k) (project p (Nat.le_add_left 1 k)) h).ShortExact :=
  short_of_int p k 1 _ (fun z => by rw [pow_one, raise_int])

theorem short_two (k : ℕ) :
    ∃ h, (ShortComplex.mk (raise p k ≫ raise p (k+1))
      (project p (Nat.le_add_left 2 k)) h).ShortExact := by
  apply short_of_int p k 2
  intro z
  change raise p (k+1) (raise p k (ULift.up (z : M(k)))) = _
  rw [raise_int, raise_int, pow_two, mul_assoc]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Finite
