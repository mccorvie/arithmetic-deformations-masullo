module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ClassicalSiteComparisonClosure
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# Coefficient extensions for the Artin comparison

Paper: Complete I.3.5.3.2, p. 103. Multiplication by p^k followed by the
specified reduction is short exact, including the step from the zero group.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison
open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace
open Masullo.ADI.Scholze EtaleToClassicalSite Stacks.EtaleCohomology

local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "Et(" X ")" => Sheaf (Scheme.smallEtaleTopology X) Ab₁
attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal


namespace PrimePowerArtin

variable (p : Nat.Primes) (k : ℕ)
local notation "M(" k ")" => ZMod (p.val ^ k)

private def multiple : M(1) →+ M(k+1) :=
  ZMod.lift (p.val ^ 1) ⟨(AddMonoidHom.mulLeft ((p.val : M(k+1)) ^ k)).comp (Int.castAddHom _), by
    change (p.val : M(k+1)) ^ k * ((↑(p.val ^ 1) : ℤ) : M(k+1)) = 0
    rw [Int.cast_natCast, Nat.cast_pow, pow_one, ← pow_succ, ← Nat.cast_pow, ZMod.natCast_self]⟩

private theorem multiple_int (z : ℤ) :
    multiple p k (z : M(1)) = (((p.val : ℤ)^k * z : ℤ) : M(k+1)) := by
  unfold multiple
  rw [ZMod.lift_coe, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  rfl

/-- Multiplication by p^k into the next coefficient group. -/
def includePrime : coeff p 1 ⟶ coeff p (k+1) :=
  AddCommGrpCat.ofHom (ULift.ringEquiv.symm.toRingHom.toAddMonoidHom.comp
    ((multiple p k).comp ULift.ringEquiv.toRingHom.toAddMonoidHom))

theorem includePrime_int (z : ℤ) :
    includePrime p k (ULift.up (z : M(1))) = ULift.up ((((p.val : ℤ)^k * z : ℤ) : M(k+1))) :=
  congrArg ULift.up (multiple_int p k z)

private theorem reduce_int (z : ℤ) :
    reduce p k (ULift.up (z : M(k+1))) = ULift.up (z : M(k)) := by
  refine congrArg ULift.up ?_
  exact map_intCast (ZMod.castHom (pow_dvd_pow p.val k.le_succ) M(k)) z

private theorem all_lifted_int (y : coeff p k) : ∃ z : ℤ, ULift.up (z : M(k)) = y := by
  obtain ⟨z, h⟩ := ZMod.intCast_surjective (show ULift.{1} M(k) from y).down
  exact ⟨z, ULift.ext h⟩

private theorem includePrime_mono : Mono (includePrime p k) := by
  apply (AddCommGrpCat.mono_iff_injective _).mpr
  apply (injective_iff_map_eq_zero (includePrime p k).hom).mpr
  intro x hx
  obtain ⟨z, rfl⟩ := all_lifted_int p 1 x
  change includePrime p k (ULift.up (z : M(1))) = 0 at hx
  rw [includePrime_int] at hx
  have h : ((((p.val : ℤ)^k * z : ℤ) : M(k+1))) = 0 :=
    congrArg (fun x : ULift.{1} M(k+1) => x.down) hx
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, pow_succ,
    mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr p.property.ne_zero))] at h
  apply ULift.ext
  change (z : M(1)) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, pow_one]
  exact h

private theorem reduce_epi : Epi (reduce p k) := by
  apply (AddCommGrpCat.epi_iff_surjective _).mpr
  intro x
  obtain ⟨z, rfl⟩ := all_lifted_int p k x
  exact ⟨_, reduce_int p k z⟩

theorem include_reduce : includePrime p k ≫ reduce p k = 0 := by
  apply AddCommGrpCat.ext
  intro x
  obtain ⟨z, rfl⟩ := all_lifted_int p 1 x
  change reduce p k (includePrime p k (ULift.up (z : M(1)))) = 0
  rw [includePrime_int, reduce_int]
  apply ULift.ext
  change ((((p.val : ℤ)^k * z : ℤ) : M(k))) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
  exact dvd_mul_right _ _

/-- The kernel of the actual reduction map is the image of the constant group
of order p. -/
theorem shortExact :
    (ShortComplex.mk (includePrime p k) (reduce p k) (include_reduce p k)).ShortExact := by
  refine ShortComplex.ShortExact.mk' ((ShortComplex.ab_exact_iff _).mpr ?_)
    (includePrime_mono p k) (reduce_epi p k)
  intro x hx
  obtain ⟨z, rfl⟩ := all_lifted_int p (k+1) x
  change reduce p k (ULift.up (z : M(k+1))) = 0 at hx
  rw [reduce_int] at hx
  have h : (z : M(k)) = 0 := congrArg (fun x : ULift.{1} M(k) => x.down) hx
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow] at h
  obtain ⟨w, rfl⟩ := h
  exact ⟨_, includePrime_int p k w⟩

end PrimePowerArtin

end Masullo.Complete.BettiLattices.EtaleComparison
