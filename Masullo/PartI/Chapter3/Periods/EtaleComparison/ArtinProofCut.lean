module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofSingleBranch
public import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Cutting a convex open along a regular band
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open TopologicalSpace

/-- One direction separates a finite set of points in the plane. -/
theorem separating_direction (S : Finset ℂ) :
    ∃ f : ℂ →L[ℝ] ℝ, Set.InjOn f (S : Set ℂ) := by
  let g (z : ℂ × ℂ) := (z.2.re - z.1.re) / (z.1.im - z.2.im)
  obtain ⟨a, ha⟩ := ((S.finite_toSet.prod S.finite_toSet).image g).exists_notMem
  refine ⟨Complex.reCLM + a • Complex.imCLM, ?_⟩
  intro x hx y hy he
  change x.re + a * x.im = y.re + a * y.im at he
  by_cases e : x.im = y.im
  · rw [e] at he
    exact Complex.ext (add_right_cancel he) e
  exfalso
  apply ha
  exact ⟨(x, y), ⟨hx, hy⟩, (div_eq_iff (sub_ne_zero.mpr e)).mpr (by
    change y.re - x.re = a * (x.im - y.im)
    rw [mul_sub]
    linarith)⟩

/-- At the next cut, the overlap is nonempty, convex and contains
none of the marked points. The far side contains the new point alone. -/
theorem cut_band (B : Opens ℂ) (hB : Convex ℝ (B : Set ℂ)) (f : ℂ →L[ℝ] ℝ)
    (S : Finset ℂ) (hs : S.Nonempty) (a : ℂ) (ha : a ∈ B)
    (hb : ∀ z ∈ S, z ∈ B) (hm : ∀ z ∈ S, f z < f a) :
    ∃ (L R : Opens ℂ) (z : ℂ) (r : ℝ),
      L ⊔ R = B ∧ Convex ℝ (L : Set ℂ) ∧ Convex ℝ (R : Set ℂ) ∧
      z ∈ L ⊓ R ∧ a ∈ R ∧ a ∉ L ∧ (∀ x ∈ S, x ∈ L ∧ f x < r) ∧
      (∀ x ∈ L, f x < f a) ∧ (∀ x ∈ R, r < f x) := by
  obtain ⟨w, hw, he⟩ := S.exists_max_image f hs
  obtain ⟨r, hr, hr₁⟩ := exists_between (hm w hw)
  obtain ⟨s, hs₁, hs₂⟩ := exists_between hr₁
  obtain ⟨u, hu, hu₁⟩ := exists_between hs₁
  obtain ⟨z, hz, eq⟩ := hB.isPreconnected.intermediate_value (hb w hw) ha f.continuous.continuousOn
    (show u ∈ Set.Icc (f w) (f a) from ⟨(hr.trans hu).le, (hu₁.trans hs₂).le⟩)
  let A : Opens ℂ := ⟨{x | f x < s}, isOpen_lt f.continuous continuous_const⟩
  let D : Opens ℂ := ⟨{x | r < f x}, isOpen_lt continuous_const f.continuous⟩
  refine ⟨B ⊓ A, B ⊓ D, z, r, ?_, hB.inter (convex_halfSpace_lt f.toLinearMap.isLinear s),
    hB.inter (convex_halfSpace_gt f.toLinearMap.isLinear r),
    ⟨⟨hz, eq.trans_lt hu₁⟩, hz, hu.trans_eq eq.symm⟩, ⟨ha, hr₁⟩, fun h => hs₂.not_ge (le_of_lt h.2),
    fun x hx => ⟨⟨hb x hx, (he x hx).trans_lt (hr.trans hs₁)⟩, (he x hx).trans_lt hr⟩,
    fun x hx => lt_trans hx.2 hs₂, fun _ hx => hx.2⟩
  refine le_antisymm (sup_le inf_le_left inf_le_left) ?_
  intro x hx
  rcases lt_or_ge (f x) s with h|h
  · exact Or.inl ⟨hx, h⟩
  · exact Or.inr ⟨hx, hs₁.trans_le h⟩

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
