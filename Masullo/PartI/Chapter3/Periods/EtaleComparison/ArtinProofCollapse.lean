module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofSlide
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Combining chart retractions on a compact subset

Composition preserves all the neighbourhoods already mapped into K,
since each additional factor fixes K pointwise. A finite subcover
suffices even though the coordinate patches can have different models.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open Filter Topology TopologicalSpace

variable {D I : Type} [TopologicalSpace D] (K : Set D)
  {H : I → Type} [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)]
  (c : ∀ i, OpenPartialHomeomorph D (H i))

/-- A map fixing K which is continuously differentiable in the
indicated coordinates at points of K. -/
@[expose] def FixedSmooth (f : D → D) : Prop :=
  ∀ x ∈ K, f x = x ∧ ContinuousAt f x ∧
    ∀ i, x ∈ (c i).source → ContDiffAt ℝ 1 (c i ∘ f ∘ (c i).symm) (c i x)

theorem FixedSmooth.comp {f g : D → D} (hf : FixedSmooth K c f) (hg : FixedSmooth K c g) :
    FixedSmooth K c (f ∘ g) := by
  intro x hx
  obtain ⟨hfx,hfc,hfd⟩ := hf x hx
  obtain ⟨hgx,hgc,hgd⟩ := hg x hx
  have hc : ContinuousAt f (g x) := hgx.symm ▸ hfc
  refine ⟨by rw [Function.comp_apply,hgx,hfx], hc.comp hgc, fun i hi => ?_⟩
  have he : ContDiffAt ℝ 1 (c i ∘ f ∘ (c i).symm)
      ((c i ∘ g ∘ (c i).symm) (c i x)) := by
    simp only [Function.comp_apply,(c i).left_inv hi,hgx]
    exact hfd i hi
  apply (he.comp _ (hgd i hi)).congr_of_eventuallyEq
  have ht : Tendsto (g ∘ (c i).symm) (𝓝 (c i x)) (𝓝 x) := by
    have hg₁ : ContinuousAt g ((c i).symm (c i x)) := by rw [(c i).left_inv hi]; exact hgc
    simpa only [Function.comp_apply,(c i).left_inv hi,hgx] using
      (hg₁.comp ((c i).continuousAt_symm ((c i).map_source hi))).tendsto
  filter_upwards [ht ((c i).open_source.mem_nhds hi)] with z hz
  exact congrArg (c i ∘ f) ((c i).left_inv hz).symm

private theorem combine (u : K → D → D) (hu : ∀ x, FixedSmooth K c (u x)) (s : Finset K) :
    ∃ f, FixedSmooth K c f ∧ ∀ x ∈ K, ∀ i ∈ s, (∀ᶠ z in 𝓝 x, u i z ∈ K) →
      ∀ᶠ z in 𝓝 x, f z ∈ K := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨id, fun x _ => ⟨rfl,continuousAt_id,?_⟩, fun _ _ _ h => (Finset.notMem_empty _ h).elim⟩
    intro i hi
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [(c i).open_target.mem_nhds ((c i).map_source hi)] with z hz
      using (c i).right_inv hz
  | @insert i s _ ih =>
    obtain ⟨g,hg,h⟩ := ih
    refine ⟨u i ∘ g, FixedSmooth.comp K c (hu i) hg, ?_⟩
    intro x hx j hj he
    rcases Finset.mem_insert.mp hj with rfl | hj
    · have ht : Tendsto g (𝓝 x) (𝓝 x) := by
        simpa only [(hg x hx).1] using (hg x hx).2.1.tendsto
      exact ht.eventually he
    · filter_upwards [h x hx j hj he] with z hz
      rw [Function.comp_apply,(hu i _ hz).1]
      exact hz

/-- A single retraction germ on a neighbourhood of K. -/
theorem collapse_compact (hk : IsCompact K)
    (h : ∀ x : K, ∃ f, (∀ᶠ z in 𝓝 x.val, f z ∈ K) ∧ FixedSmooth K c f) :
    ∃ f, FixedSmooth K c f ∧ ∀ x ∈ K, ∀ᶠ z in 𝓝 x, f z ∈ K := by
  choose u hv hu using h
  let V := fun x : K => interior {z | u x z ∈ K}
  obtain ⟨s,hs⟩ := hk.elim_nhds_subcover' (fun x hx => V ⟨x,hx⟩)
    (fun x hx => isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr (hv ⟨x,hx⟩)))
  obtain ⟨f,hf,h⟩ := combine K c u hu s
  refine ⟨f,hf,fun x hx => ?_⟩
  obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp (hs hx)
  exact h x hx i hi (mem_interior_iff_mem_nhds.mp he)

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
