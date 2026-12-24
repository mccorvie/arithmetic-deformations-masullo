module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Equation
public import Mathlib.FieldTheory.Separable
import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Shift_Imports

/-!
# A separable perturbation of a standard étale equation

As in the integral model argument in GenericAffineAdic, avoid the finite
set of critical values of the polynomial in the residue field. Here we
also impose a lower bound on the exponent from the normalized disc.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBeta

open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.affineGeneric
open TauCeti Huber Polynomial CategoryTheory ValuationSpectrum Filter

local notation "ρ(" f ")" => Pair.Hom.toRingHom (Test.pull f)

section Avoid

variable {R K : Type} [CommRing R] [Field K] {F : R[X]}

private theorem avoid (hm : F.Monic) (i : R →+* K) (hd : (derivative F).map i ≠ 0)
    (p : ℕ) (hinj : Function.Injective fun k : ℕ => (p : K) ^ k) (N : ℕ) :
    ∃ m ≥ N, (F - C ((p : R) ^ m)).Monic ∧
      i ((F - C ((p : R) ^ m)).resultant (derivative (F - C ((p : R) ^ m)))) ≠ 0 := by
  let L := AlgebraicClosure K
  let P := F.map i
  have hp : derivative P ≠ 0 := by rw [show P = F.map i from rfl, derivative_map]; exact hd
  have hpos : 0 < F.degree := by
    apply natDegree_pos_iff_degree_pos.mp
    apply Nat.pos_of_ne_zero
    intro he
    exact hd (by rw [derivative_of_natDegree_zero he, Polynomial.map_zero])
  have hinf := Set.infinite_range_of_injective
    ((algebraMap K L).injective.comp (hinj.comp (add_right_injective N)))
  obtain ⟨_, ⟨k, rfl⟩, havoid⟩ := hinf.exists_notMem_finite
    (((derivative P).rootSet_finite L).image fun a : L => aeval a P)
  let b := (p : R) ^ (N + k)
  have hm' : (F - C b).Monic := hm.sub_of_left (lt_of_le_of_lt degree_C_le hpos)
  refine ⟨N + k, Nat.le_add_right _ _, hm', ?_⟩
  apply IsUnit.ne_zero
  rw [Equation.isUnit_resultant_map_iff hm', Polynomial.map_sub, map_C, separable_def,
    derivative_sub, derivative_C, sub_zero, isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L]
  intro a
  refine or_iff_not_imp_right.mpr fun ha he => havoid ⟨a, mem_rootSet.mpr ⟨hp, not_not.mp ha⟩, ?_⟩
  rw [map_sub, aeval_C, sub_eq_zero] at he
  simpa only [b, map_pow, map_natCast, Function.comp_apply] using he

private theorem powers_injective {B : Test} (i : B.R →+* K) {p : ℕ}
    (hp : IsPseudoUniformizer (p : B.R)) :
    Function.Injective fun k : ℕ => (p : K) ^ k := by
  have hn : (p : K) ≠ 0 := by simpa only [map_natCast] using (hp.isUnit.map i).ne_zero
  have hne (k l : ℕ) (h : k < l) : (p : K) ^ k ≠ (p : K) ^ l := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [Nat.add_assoc, pow_add]
    intro he
    have h₁ := mul_left_cancel₀ (pow_ne_zero k hn) ((mul_one _).trans he)
    have h₂ := ((hp.isTopologicallyNilpotent.pow (Nat.succ_ne_zero m)).isUnit_one_sub.map i).ne_zero
    rw [map_sub, map_one, map_pow, map_natCast, Ne, sub_eq_zero] at h₂
    exact h₂ h₁
  intro k l h
  exact le_antisymm (le_of_not_gt fun hl => hne _ _ hl h.symm)
    (le_of_not_gt fun hk => hne _ _ hk h)

end Avoid

section Restriction

variable {D : Test} [IsTateRing D.R] [IsStronglyNoetherian D.R]

private theorem unit_near {p : ℕ} (hp : IsPseudoUniformizer (p : D.R))
    (x : D.space.obj) (d : D.R) (hd : d ∉ (D.valuations x).val.supp) :
    ∃ (L : Test) (_ : IsTateRing L.R) (_ : IsStronglyNoetherian L.R) (i : L.space ⟶ D.space),
      PreAdicSpace.IsOpenImmersion i.hom ∧ x ∈ Set.range i.hom.base ∧ IsUnit (ρ(i) d) := by
  let w := D.valuations x
  have hcont := ((mem_spa_iff _ _).mp w.property).1
  obtain ⟨k, hk⟩ := hcont.exists_pow_vlt_of_isTopologicallyNilpotent hp.isTopologicallyNilpotent hd
  let a := (hp.isUnit.pow k).unit
  let s := d * ↑a⁻¹
  have hs : s * (p : D.R) ^ k = d := Units.inv_mul_cancel_right d a
  have hw : w ∈ spaBasicOpen D.pair.plus {1} s := by
    have hv := (valuation_lt_iff _ _ _).mpr hk
    rw [← hs, map_mul] at hv
    have ht : 1 < w.val.valuation s := by
      refine lt_of_mul_lt_mul_right (a := w.val.valuation ((p : D.R) ^ k)) ?_ zero_le
      rwa [one_mul]
    rw [mem_spaBasicOpen, mem_rationalSubset_iff]
    refine ⟨w.property, ?_, ?_⟩
    · intro t ht'
      rw [Finset.mem_singleton.mp ht', ← valuation_le_iff, map_one]
      exact ht.le
    · rw [← valuation_le_iff, map_zero, not_le]
      exact zero_lt_one.trans ht
  obtain ⟨P, hP, _⟩ := D.sheaf.exists_compatible_isSheaf
  let U : Chart D.R := ⟨D.pair, P, hP⟩
  let L : Test := { R := _, pair := U.localizedPair s, sheaf := U.localized_sheafy s D.sheaf }
  let i : L.space ⟶ D.space := Test.map (U.restrictMap s)
  refine ⟨L, ?_, U.stronglyNoetherian s, i, U.restrictMap_open s D.sheaf, ?_, ?_⟩
  · unfold L
    infer_instance
  · obtain ⟨z, hz⟩ :
      w ∈ Set.range (U.restrictMap s).spaComap := by rw [U.range_restrictMap]; exact hw
    obtain ⟨y, hy⟩ := L.valuations.surjective z
    refine ⟨y, D.valuations.injective ?_⟩
    rw [Test.valuations_apply, hy, show Test.pull i = U.restrictMap s from
      Test.pull_map (B := L) (C := D) (U.restrictMap s)]
    exact hz
  · obtain ⟨z, -, hz⟩ := U.exists_inverse s
    rw [show Test.pull i = U.restrictMap s from Test.pull_map (B := L) (C := D) (U.restrictMap s),
      ← hs, map_mul]
    exact (isUnit_iff_exists_inv'.mpr ⟨z, hz⟩).mul ((hp.isUnit.pow k).map _)

/-- Avoid the critical values while satisfying any prescribed congruence,
and shrink the base so the translated polynomial is separable. -/
theorem separable_near {p : ℕ} (hp : IsPseudoUniformizer (p : D.R))
    {B : Test} (a : B.space ⟶ D.space) (y : B.space.obj)
    (F : D.R[X]) (hm : F.Monic) (x : B.R) (hu : IsUnit ((F.map ρ(a)).derivative.eval x))
    (N : ℕ) :
    ∃ (L : Test) (_ : IsTateRing L.R) (_ : IsStronglyNoetherian L.R) (i : L.space ⟶ D.space)
      (m : ℕ), PreAdicSpace.IsOpenImmersion i.hom ∧ a.hom.base y ∈ Set.range i.hom.base ∧
      N ≤ m ∧ ((F - C ((p : D.R) ^ m)).map ρ(i)).Monic ∧
        ((F - C ((p : D.R) ^ m)).map ρ(i)).Separable := by
  let w := B.valuations y
  let K := FractionRing (B.R ⧸ w.val.supp)
  let l := (algebraMap (B.R ⧸ w.val.supp) K).comp (Ideal.Quotient.mk w.val.supp)
  let j := l.comp ρ(a)
  have hd : (derivative F).map j ≠ 0 := by
    have hv := (hu.map l).ne_zero
    rw [derivative_map, ← eval_map_apply, Polynomial.map_map] at hv
    intro he
    exact hv (by change ((derivative F).map j).eval _ = 0; rw [he, eval_zero])
  obtain ⟨m, hN, hm', ha⟩ := avoid hm j hd p (powers_injective j hp) N
  let H := F - C ((p : D.R) ^ m)
  let d := H.resultant H.derivative
  have hd' : d ∉ (D.valuations (a.hom.base y)).val.supp := by
    rw [Test.valuations_apply, Pair.Hom.spaComap_val, supp_comap]
    intro e
    apply ha
    change algebraMap _ K (Ideal.Quotient.mk w.val.supp (ρ(a) d)) = 0
    change ρ(a) d ∈ w.val.supp at e
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr e, map_zero]
  obtain ⟨L, hL, hL', i, hi, hy, h⟩ := unit_near hp _ d hd'
  exact ⟨L, hL, hL', i, m, hi, hy, hN, hm'.map _, (Equation.isUnit_resultant_map_iff hm' _).mp h⟩

end Restriction

end Masullo.Complete.BettiLattices.ProperBeta
