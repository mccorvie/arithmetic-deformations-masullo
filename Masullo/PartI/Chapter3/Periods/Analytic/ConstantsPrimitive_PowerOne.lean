module

public import TauCeti.RingTheory.WittVector.Truncated.Basic
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Lift
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfArrow_Analytic

/-!
# Power Frobenius on the length-one Witt sections

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The treatment includes the zero ring of sections. The p-power map
respects the given p-adic action through the length-one sections.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory ConstantsArrow TruncatedWittVector

variable (p : ℕ) [hp : Fact p.Prime] {T : Type 1} [CommRing T] (a : ZMod p →+* T)

local notation "B" => TruncatedWittVector p 1 T
local notation "R" => (ULift ℤ_[p] : Type 1)


theorem one_prime_zero (a : ZMod p →+* T) : (p : B) = 0 := by
  apply (oneEquiv p T).injective
  rw [map_natCast, map_zero, ← map_natCast a, ZMod.natCast_self, map_zero]

/-- The p-power map over the initial ring of characteristic p. -/
@[expose] def onePower : B →+* B where
  toFun x := x ^ p
  map_zero' := zero_pow hp.out.ne_zero
  map_one' := one_pow _
  map_add' x y := by
    rcases subsingleton_or_nontrivial B with h | _
    · exact h.elim _ _
    have : CharP B p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (one_prime_zero p a)
    exact map_add (frobenius B p) x y
  map_mul' x y := mul_pow x y p

theorem onePower_bijective [PerfectRing T p] :
    Function.Bijective (onePower p a) := by
  let e := oneEquiv p T
  have h : Function.Bijective (fun z : T => z ^ p) := PerfectRing.bijective_frobenius
  constructor
  · intro x y hxy
    apply e.injective
    apply h.1
    change e x ^ p = e y ^ p
    rw [← map_pow, ← map_pow]
    exact congrArg e hxy
  · intro y
    obtain ⟨x,hx⟩ := h.2 (e y)
    refine ⟨e.symm x,e.injective ?_⟩
    change e ((e.symm x) ^ p) = e y
    rw [map_pow, e.apply_symm_apply]
    exact hx

theorem onePower_finiteScalar (z : ULift.{1} (ZMod (p ^ 1))) :
    onePower p a (finiteScalar p 1 a z) = finiteScalar p 1 a z := by
  obtain ⟨n,rfl⟩ := Finite.repr_int p 1 z
  change onePower p a (finiteScalar p 1 a (n : ULift.{1} (ZMod (p ^ 1)))) =
    finiteScalar p 1 a (n : ULift.{1} (ZMod (p ^ 1)))
  rw [map_intCast, map_intCast]

theorem onePower_padic (b : R →+* WittVector p T) (z : R) :
    onePower p a (WittVector.truncate 1 (b z)) = WittVector.truncate 1 (b z) := by
  rw [truncate_padic a b, onePower_finiteScalar]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
