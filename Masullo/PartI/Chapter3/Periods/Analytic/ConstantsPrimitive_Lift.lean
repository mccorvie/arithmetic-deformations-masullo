module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfArrow_Witt

/-!
# Multiplication on the finite constant modules

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Work over the lifted p-adic integers, with the given modPower actions.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Finite

open CategoryTheory CategoryTheory.Limits Opposite ConstantsArrow

variable (p : ℕ) [Fact p.Prime]

local notation "R" => (ULift ℤ_[p] : Type 1)
local notation "M(" k ")" => ZMod (p ^ (k : ℕ))
local notation "T(" k ")" => via (modPower p k)

/-- A finite constant has an integral representative. -/
theorem repr_int (k : ℕ) (x : T(k)) : ∃ z : ℤ, ULift.up (z : M(k)) = x := by
  obtain ⟨z,h⟩ := ZMod.intCast_surjective (show ULift.{1} M(k) from x).down
  exact ⟨z, ULift.ext h⟩

theorem reduce_int (k : ℕ) (z : ℤ) :
    reduce p k (ULift.up (z : M(k+1))) = ULift.up (z : M(k)) :=
  congrArg ULift.up (map_intCast (ZMod.castHom (pow_dvd_pow p k.le_succ) M(k)) z)

private def step (k : ℕ) : M(k) →+ M(k+1) :=
  ZMod.lift (p ^ k) ⟨(AddMonoidHom.mulLeft (p : M(k+1))).comp (Int.castAddHom _), by
    change (p : M(k+1)) * ((↑(p ^ k) : ℤ) : M(k+1)) = 0
    rw [Int.cast_natCast, Nat.cast_pow, ← pow_succ', ← Nat.cast_pow, ZMod.natCast_self]⟩

private theorem step_int (k : ℕ) (z : ℤ) :
    step p k (z : M(k)) = (((p : ℤ) * z : ℤ) : M(k+1)) := by
  unfold step
  rw [ZMod.lift_coe, Int.cast_mul, Int.cast_natCast]
  rfl

private theorem step_mul (k : ℕ) (r : R) (x : M(k)) :
    step p k (((modPower p k) r).down * x) =
      ((modPower p (k+1)) r).down * step p k x := by
  have hm : ZMod.castHom (pow_dvd_pow p k.le_succ) M(k) ((modPower p (k+1)) r).down =
      ((modPower p k) r).down :=
    RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow k (k+1) k.le_succ) r.down
  rw [← hm]
  obtain ⟨z,hz⟩ := ZMod.intCast_surjective ((modPower p (k+1)) r).down
  obtain ⟨t,rfl⟩ := ZMod.intCast_surjective x
  rw [← hz, map_intCast, ← Int.cast_mul, step_int, step_int, ← Int.cast_mul, mul_left_comm]

/-- Multiplication by p into the next lifted constant module. -/
def raise (k : ℕ) : T(k) ⟶ T(k+1) :=
  letI := (modPower p k).toModule
  letI := (modPower p (k+1)).toModule
  ModuleCat.ofHom
    { toFun := fun x => ULift.up (step p k (show ULift.{1} M(k) from x).down)
      map_add' := fun x y => congrArg ULift.up (map_add (step p k)
        (show ULift.{1} M(k) from x).down (show ULift.{1} M(k) from y).down)
      map_smul' := fun r x => congrArg ULift.up (step_mul p k r (show ULift.{1} M(k) from x).down) }

theorem raise_int (k : ℕ) (z : ℤ) :
    raise p k (ULift.up (z : M(k))) = ULift.up ((((p : ℤ) * z : ℤ) : M(k+1))) :=
  congrArg ULift.up (step_int p k z)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Finite
