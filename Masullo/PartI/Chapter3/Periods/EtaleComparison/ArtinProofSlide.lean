module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofSliceCharts
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A local retraction near one point of the central fibre

Keep the vertical coordinate and interpolate the base coordinate
toward the centre using a smooth cutoff. Only the germ at the central
fibre matters. The support fits inside the chosen chart.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open Filter Topology TopologicalSpace
open Metric

variable {D B E G : Type} [TopologicalSpace B] [TopologicalSpace D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
  (p : D → B) (y : B) (b : OpenPartialHomeomorph B E) (c : OpenPartialHomeomorph D (E × G))

section
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem change_coords (z : D)
    (g : E × G → E × G) (hg : ContDiffAt ℝ 1 g (c z)) (he : g (c z) = c z)
    (f : D → D) (hf : ∀ᶠ w in 𝓝 z, f w = c.symm (g (c w)))
    (d : OpenPartialHomeomorph D H) (hd : z ∈ d.source)
    (h₁ : ContDiffAt ℝ 1 (c ∘ d.symm) (d z)) (h₂ : ContDiffAt ℝ 1 (d ∘ c.symm) (c z)) :
    ContDiffAt ℝ 1 (d ∘ f ∘ d.symm) (d z) := by
  have h₃ : ContDiffAt ℝ 1 g ((c ∘ d.symm) (d z)) := by
    rw [Function.comp_apply,d.left_inv hd]; exact hg
  have h₄ : ContDiffAt ℝ 1 (d ∘ c.symm) ((g ∘ c ∘ d.symm) (d z)) := by
    rw [Function.comp_apply,Function.comp_apply,d.left_inv hd,he]; exact h₂
  apply (h₄.comp _ (h₃.comp _ h₁)).congr_of_eventuallyEq
  have ht : Tendsto d.symm (𝓝 (d z)) (𝓝 z) := by
    simpa only [d.left_inv hd] using (d.continuousAt_symm (d.map_source hd)).tendsto
  filter_upwards [ht.eventually hf] with w hw using congrArg d hw

end

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]

/-- A chart collapse which fixes the fibre and is differentiable in
each compatible chart along it. -/
theorem slide (hb : y ∈ b.source) (hc : Adapted p b c)
    (hs : ∀ W ⊆ c.source, IsCompact W → ∀ z, p z = y → z ∉ W → Wᶜ ∈ 𝓝 z)
    (x : D) (hx : x ∈ c.source) (hpx : p x = y) :
    ∃ f : D → D, (∀ᶠ z in 𝓝 x, p (f z) = y) ∧
      ∀ z, p z = y → f z = z ∧ ContinuousAt f z ∧
        ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
          (d : OpenPartialHomeomorph D H), z ∈ d.source →
          (z ∈ c.source → ContDiffAt ℝ 1 (c ∘ d.symm) (d z)) →
          (z ∈ c.source → ContDiffAt ℝ 1 (d ∘ c.symm) (c z)) →
            ContDiffAt ℝ 1 (d ∘ f ∘ d.symm) (d z) := by
  classical
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (c.open_target.mem_nhds (c.map_source hx))
  let β : ContDiffBump (c x) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let g := fun w : E × G => (w.1 + β w • (b y - w.1),w.2)
  have hg : ContDiff ℝ 1 g :=
    (contDiff_fst.add (β.contDiff.smul (contDiff_const.sub contDiff_fst))).prodMk contDiff_snd
  have hv (z : D) (hz : p z = y) (hzc : z ∈ c.source) : g (c z) = c z := by
    have he := (hc z hzc).2.trans (congrArg b hz)
    simp only [g,← he,sub_self,smul_zero,add_zero]
  let f := fun z => if z ∈ c.source then c.symm (g (c z)) else z
  have hfc (z : D) (hzc : z ∈ c.source) : ∀ᶠ w in 𝓝 z, f w = c.symm (g (c w)) :=
    (c.open_source.eventually_mem hzc).mono fun _ h => ite_eq_left h
  refine ⟨f, ?_, ?_⟩
  · have ht : Tendsto (g ∘ c) (𝓝 x) (𝓝 (c x)) := by
      simpa only [Function.comp_apply, hv _ hpx hx] using
        (hg.continuous.continuousAt.comp (f := c) (c.continuousAt hx)).tendsto
    filter_upwards [hfc x hx, ht (c.open_target.mem_nhds (c.map_source hx)),
      (c.continuousAt hx).eventually β.eventuallyEq_one] with z hz ht hz₁
    rw [hz]
    apply b.injOn (hc _ (c.map_target ht)).1 hb
    rw [← (hc _ (c.map_target ht)).2, c.right_inv ht]
    change (c z).1 + β (c z) • (b y - (c z).1) = b y
    rw [show β (c z) = 1 from hz₁,one_smul,add_sub_cancel]
  · intro z hz
    by_cases hzc : z ∈ c.source
    · have he := hv z hz hzc
      have h₁ : g (c z) ∈ c.target := he.symm ▸ c.map_source hzc
      refine ⟨(hfc z hzc).self_of_nhds.trans ((congrArg c.symm he).trans (c.left_inv hzc)),
        ?_, fun d hd h₂ h₃ =>
          change_coords c z g hg.contDiffAt he f (hfc z hzc) d hd (h₂ hzc) (h₃ hzc)⟩
      exact ((c.continuousAt_symm h₁).comp (f := g ∘ c)
        (hg.continuous.continuousAt.comp (f := c) (c.continuousAt hzc))).congr
          ((hfc z hzc).mono (fun _ e => e.symm))
    · let W := c.symm '' closedBall (c x) r
      have hw : W ⊆ c.source := Set.image_subset_iff.mpr fun w h => c.map_target (hsub h)
      have hk : IsCompact W := (isCompact_closedBall _ _).image_of_continuousOn
        (c.continuousOn_symm.mono hsub)
      have hf : ∀ᶠ w in 𝓝 z, f w = w := by
        filter_upwards [hs W hw hk z hz (mt (@hw z) hzc)] with w h
        by_cases hws : w ∈ c.source
        · have hβ : β (c w) = 0 := β.zero_of_le_dist (le_of_not_gt fun h₁ =>
            h ⟨_,ball_subset_closedBall h₁,c.left_inv hws⟩)
          simp only [f,ite_eq_left hws,g,hβ,zero_smul,add_zero,Prod.mk.eta,c.left_inv hws]
        · exact ite_eq_right hws
      refine ⟨hf.self_of_nhds, continuousAt_id.congr (hf.mono fun _ e => e.symm), ?_⟩
      intro H _ _ d hd _ _
      apply contDiffAt_id.congr_of_eventuallyEq
      have ht : Tendsto d.symm (𝓝 (d z)) (𝓝 z) := by
        simpa only [d.left_inv hd] using (d.continuousAt_symm (d.map_source hd)).tendsto
      filter_upwards [ht.eventually hf,d.open_target.mem_nhds (d.map_source hd)] with w he hw
      exact (congrArg d he).trans (d.right_inv hw)

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
