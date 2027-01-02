module

public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FunProp

/-!
# Moving a point continuously in a disk

In a ball of radius r move the centre by a small vector and decrease
the translation linearly with the radius. A contraction gives the unique
inverse image of each point. The perturbation is supported in the
closed ball, so it extends by the identity in a chart.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open Filter Topology TopologicalSpace
open Metric

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def push (a : E) (r : ℝ) (v x : E) : E :=
  x + max (r - dist x a) 0 • v

private theorem push_fixed (a : E) (r : ℝ) (v x : E) (hx : x ∉ ball a r) :
    push a r v x = x := by
  rw [push, max_eq_right (sub_nonpos.mpr (le_of_not_gt hx)), zero_smul, add_zero]

private theorem move_lip (a : E) (r : ℝ) (x y : E) :
    ‖max (r - dist x a) 0 - max (r - dist y a) 0‖ ≤ dist x y := by
  have h := lipschitzWith_max.dist_le_mul (r - dist x a, 0) (r - dist y a, 0)
  rw [dist_prod_same_right, NNReal.coe_one, one_mul, dist_sub_left] at h
  rw [← dist_eq_norm]
  exact h.trans (abs_dist_sub_le x y a)

private theorem push_bijective [CompleteSpace E] (a : E) (r : ℝ) (v : E) (hv : ‖v‖ < 1) :
    Function.Bijective (push a r v) := by
  let g := fun z x : E => z - max (r - dist x a) 0 • v
  have hg (z : E) : ContractingWith ‖v‖₊ (g z) := by
    refine ⟨hv, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    dsimp only [g]
    rw [dist_sub_left, dist_eq_norm, ← sub_smul, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (move_lip a r x y) (norm_nonneg v)
  have he (z x : E) : Function.IsFixedPt (g z) x ↔ push a r v x = z :=
    sub_eq_iff_eq_add.trans eq_comm
  exact ⟨fun x y h => (hg _).fixedPoint_unique' ((he _ _).mpr h) ((he _ _).mpr rfl),
    fun z => ⟨_, (he z _).mp (hg z).fixedPoint_isFixedPt⟩⟩

end

/-- A small continuous family of supported bijections around each point.
The parameter is the desired image of the given point. -/
@[expose] def Movable (F : Type) [TopologicalSpace F] : Prop :=
  ∀ a : F, ∀ U ∈ 𝓝 a, ∃ h : F → F → F,
    ∀ᶠ b in 𝓝 a, Function.Bijective (h b) ∧ h b a = b ∧
      (∀ x ∉ U, h b x = x) ∧ ∀ x, ContinuousAt (fun z : F × F => h z.1 z.2) (b, x)

section
variable {F : Type} [TopologicalSpace F] [T2Space F] {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [ProperSpace E]

private theorem supported_bijective {X : Type} {s : Set X} {g : X → X}
    (h : Set.BijOn g s s) (u : ∀ x ∉ s, g x = x) : Function.Bijective g := by
  have hc : Set.BijOn g sᶜ sᶜ := (Set.bijOn_id _).congr fun x hx => (u x hx).symm
  have hi : Set.InjOn g (s ∪ sᶜ) :=
    (Set.injOn_union disjoint_compl_right).mpr ⟨h.injOn, hc.injOn,
      fun x hx y hy e => hc.mapsTo hy (e ▸ h.mapsTo hx)⟩
  simpa only [Set.union_compl_self, Set.bijOn_univ] using h.union hc hi

/-- Use one Euclidean chart to move a point within an arbitrary
neighbourhood, keeping the complement fixed. -/
theorem chart_motion (e : OpenPartialHomeomorph F E) (a : F) (ha : a ∈ e.source)
    (U : Set F) (hu : U ∈ 𝓝 a) :
    ∃ h : F → F → F, ∀ᶠ b in 𝓝 a, Function.Bijective (h b) ∧ h b a = b ∧
      (∀ x ∉ U, h b x = x) ∧ ∀ x, ContinuousAt (fun z : F × F => h z.1 z.2) (b, x) := by
  classical
  have hc := e.continuousAt ha
  have hm : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e a) :=
    inter_mem (e.open_target.mem_nhds (e.map_source ha))
      ((e.continuousAt_symm (e.map_source ha)) (by rwa [e.left_inv ha]))
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp hm
  have hs := hsub.trans Set.inter_subset_left
  let v := fun b => r⁻¹ • (e b - e a)
  have hv : ContinuousAt v a := continuousAt_const.smul (hc.sub continuousAt_const)
  have hn : ∀ᶠ b in 𝓝 a, ‖v b‖ < 1 := hv.norm.eventually (gt_mem_nhds (by simp [v]))
  let g := fun b => push (e a) r (v b)
  let h := fun b x => if x ∈ e.source then e.symm (g b (e x)) else x
  refine ⟨h, ?_⟩
  filter_upwards [hn, e.open_source.mem_nhds ha] with b hb hbs
  have ho (x : E) (hx : x ∉ closedBall (e a) r) : g b x = x :=
    push_fixed _ _ _ _ (fun h => hx (ball_subset_closedBall h))
  have hg : Set.BijOn (g b) e.target e.target := by
    have hi : Set.BijOn (g b) e.targetᶜ e.targetᶜ :=
      (Set.bijOn_id _).congr fun x hx => (ho x (mt (@hs x) hx)).symm
    simpa only [compl_compl] using hi.compl (push_bijective _ r _ hb)
  have hf (x : F) (hx : x ∉ e.symm '' closedBall (e a) r) (y : F) : h y x = x := by
    by_cases he : x ∈ e.source
    · have hh : e x ∉ ball (e a) r := fun k => hx ⟨_, ball_subset_closedBall k, e.left_inv he⟩
      rw [show h y x = e.symm (g y (e x)) from ite_eq_left he, show g y (e x) = e x from push_fixed _ _ _ _ hh,
        e.left_inv he]
    · exact ite_eq_right he
  refine ⟨supported_bijective ?_ (fun x hx => ite_eq_right hx), ?_,
    fun x hx => hf x (by rintro ⟨z, hz, rfl⟩; exact hx (hsub hz).2) b, ?_⟩
  · exact (e.symm.toPartialEquiv.bijOn.comp (hg.comp e.toPartialEquiv.bijOn)).congr
      fun x hx => (show h b x = e.symm (g b (e x)) from ite_eq_left hx).symm
  · dsimp only [h, g, push, v]
    rw [ite_eq_left ha, dist_self, sub_zero, max_eq_left hr.le, smul_inv_smul₀ hr.ne',
      add_sub_cancel, e.left_inv hbs]
  · intro x
    by_cases hx : x ∈ e.source
    · have hgx : ContinuousAt (fun z : F × F => g z.1 (e z.2)) (b, x) := by
        have h₁ := (e.continuousAt hbs).comp (f := Prod.fst) (continuousAt_fst (p := (b,x)))
        have h₂ := (e.continuousAt hx).comp (f := Prod.snd) (continuousAt_snd (p := (b,x)))
        unfold g push v
        exact h₂.add ((continuousAt_const.sub (h₂.dist continuousAt_const)).max
          continuousAt_const |>.smul (continuousAt_const.smul (h₁.sub continuousAt_const)))
      apply ((e.continuousAt_symm (hg.mapsTo (e.map_source hx))).comp (f := fun z : F × F => g z.1 (e z.2)) hgx).congr
      filter_upwards [(continuousAt_snd (p := (b,x))) (e.open_source.mem_nhds hx)]
        with z hz using (show h z.1 z.2 = e.symm (g z.1 (e z.2)) from ite_eq_left hz).symm
    · have hk : IsClosed (e.symm '' closedBall (e a) r) :=
        ((isCompact_closedBall _ _).image_of_continuousOn
          (e.continuousOn_symm.mono hs)).isClosed
      have hxk : x ∉ e.symm '' closedBall (e a) r := by
        rintro ⟨z, hz, rfl⟩
        exact hx (e.map_target (hs hz))
      apply continuousAt_snd.congr
      filter_upwards [(continuousAt_snd (p := (b,x))) (hk.isOpen_compl.mem_nhds hxk)]
        with z hz using (hf z.2 hz z.1).symm

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
