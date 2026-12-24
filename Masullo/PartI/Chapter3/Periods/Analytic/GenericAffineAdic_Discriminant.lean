module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.FieldTheory.Separable
import Masullo.PartI.Chapter3.Periods.Analytic.GenericAffineAdic_Discriminant_Imports

/-!
# Avoiding the critical values of a monic polynomial

Only finitely many translations of the value give a multiple root
in the residue field. The resultant detects separability on a neighbourhood
even when the degree of the derivative drops under specialization.
-/

public section

namespace Masullo.Foundations.PrismaticSite.affineGeneric.Equation

open Polynomial

section

variable {R D K : Type} [CommRing R] [CommRing D] [Field K] {F : R[X]}

/-- The resultant with the derivative tests separability after any base change. -/
theorem isUnit_resultant_map_iff (hm : F.Monic) (i : R →+* D) :
    IsUnit (i (F.resultant (derivative F))) ↔ (F.map i).Separable := by
  rcases subsingleton_or_nontrivial D with h | h
  · exact iff_of_true (by rw [Subsingleton.elim (i _) 1]; exact isUnit_one)
      (separable_of_subsingleton _)
  have hdeg : ((derivative F).map i).natDegree ≤ (derivative F).natDegree := natDegree_map_le
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hdeg
  rw [← resultant_map_map, ← hm.natDegree_map i, hk,
    resultant_add_right_deg _ _ _ _ _ le_rfl, (hm.map i).coeff_natDegree, one_pow, one_mul,
    isUnit_resultant_iff_isCoprime (hm.map i), separable_def, derivative_map]

/-- A power of the specified element avoids the critical values, provided
its positive powers are distinct and the derivative survives specialization. -/
theorem exists_shift (hm : F.Monic) (i : R →+* K) (hd : (derivative F).map i ≠ 0)
    (n : ℕ) (hinj : Function.Injective fun k : ℕ => (n : K) ^ (k + 1)) :
    ∃ b : R, (n : R) ∣ b ∧ (F - C b).Monic ∧
      i ((F - C b).resultant (derivative (F - C b))) ≠ 0 := by
  let L := AlgebraicClosure K
  let P := F.map i
  have hp : derivative P ≠ 0 := by rw [show P = F.map i from rfl, derivative_map]; exact hd
  have hpos : 0 < F.degree := by
    apply natDegree_pos_iff_degree_pos.mp
    apply Nat.pos_of_ne_zero
    intro he
    exact hd (by rw [derivative_of_natDegree_zero he, Polynomial.map_zero])
  have hinf := Set.infinite_range_of_injective
    ((algebraMap K L).injective.comp hinj)
  obtain ⟨_, ⟨k, rfl⟩, havoid⟩ := hinf.exists_notMem_finite
    (((derivative P).rootSet_finite L).image fun a : L => aeval a P)
  let b := (n : R) ^ (k + 1)
  have hm' : (F - C b).Monic := hm.sub_of_left (lt_of_le_of_lt degree_C_le hpos)
  refine ⟨b, dvd_pow_self _ (Nat.succ_ne_zero k), hm', ?_⟩
  apply IsUnit.ne_zero
  rw [isUnit_resultant_map_iff hm', Polynomial.map_sub, map_C, separable_def, derivative_sub,
    derivative_C, sub_zero, isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L]
  intro a
  refine or_iff_not_imp_right.mpr fun ha he => havoid ⟨a, mem_rootSet.mpr ⟨hp, not_not.mp ha⟩, ?_⟩
  rw [map_sub, aeval_C, sub_eq_zero] at he
  simpa only [b, map_pow, map_natCast, Function.comp_apply] using he

end

end Masullo.Foundations.PrismaticSite.affineGeneric.Equation
