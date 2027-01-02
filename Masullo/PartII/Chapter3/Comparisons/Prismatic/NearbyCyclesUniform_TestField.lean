module

public import TauCeti.RingTheory.Huber.ValuedField
public import TauCeti.RingTheory.Valuation.AdicSeparated
public import Mathlib.Topology.Algebra.Valued.WithVal

/-!
# A separated valuation test makes p a pseudouniformizer
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TauCeti TauCeti.Huber

universe u
open Filter Topology MonoidWithZeroHom

variable {V : Type u} [CommRing V] [IsDomain V] [ValuationRing V]
    {K : Type u} [Field K] {Γ : Type u} [LinearOrderedCommGroupWithZero Γ]
    [Valued K Γ] [Algebra V K] (p : ℕ) [IsHausdorff (Ideal.span {(p : V)}) V]

private theorem test_cofinal (h : (Valued.v (R := K)).Integers V)
    {x : K} (hx : x ≠ 0) : ∃ n : ℕ, (Valued.v (p : K)) ^ n ≤ Valued.v x := by
  rcases le_total 1 (Valued.v x) with he | he
  · exact ⟨0, by rw [pow_zero]; exact he⟩
  obtain ⟨a, rfl⟩ := h.exists_of_le_one he
  have ha : a ≠ 0 := fun e => hx (by rw [e, map_zero])
  obtain ⟨n, hn⟩ := TauCeti.PreValuationRing.exists_dvd_pow_of_isHausdorff
    (ϖ := (p : V)) ha
  exact ⟨n, by simpa only [map_pow, map_natCast] using h.le_of_dvd hn⟩

/-- No rank assumption on the test valuation. Separation supplies
cofinality, and the nonunit condition forces strict decrease. -/
theorem test_pseudo (h : (Valued.v (R := K)).Integers V)
    (hp : (p : V) ≠ 0) (hn : ¬ IsUnit (p : V)) : IsPseudoUniformizer (p : K) := by
  have hp' : 0 < Valued.v (p : K) := by
    simpa only [map_natCast] using h.valuation_pos_iff_ne_zero.mpr hp
  have hn' : Valued.v (p : K) < 1 := by
    simpa only [map_natCast] using
      lt_of_le_of_ne (h.map_le_one (p : V)) (mt h.isUnit_iff_valuation_eq_one.mpr hn)
  refine isPseudoUniformizer_iff.mpr ⟨isUnit_iff_ne_zero.mpr
    (fun e => hp'.ne' (by rw [e, map_zero])), ?_⟩
  apply (Valued.hasBasis_nhds_zero K Γ).tendsto_right_iff.mpr
  intro γ _
  obtain ⟨x, hx⟩ := ValueGroup₀.restrict₀_surjective (Valued.v (R := K) : K →*₀ Γ) γ.val
  change Valued.v.restrict x = γ.val at hx
  obtain ⟨n, hnx⟩ := test_cofinal p h (x := x)
    (fun e => γ.ne_zero (hx.symm.trans (by rw [e, map_zero])))
  filter_upwards [eventually_gt_atTop n] with m hm
  change Valued.v.restrict ((p : K) ^ m) < γ.val
  rw [← hx, Valuation.restrict_lt_iff, map_pow]
  exact (pow_right_strictAnti₀ hp' hn' hm).trans_le hnx

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
