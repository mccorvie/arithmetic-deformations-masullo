module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofCollapse
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Local triviality of a submersion with compact connected fibres

We require compatible charts only along the central fibre. It suffices
for the part of the total space above the chosen base chart to be
Hausdorff. The fibre dimensions can vary between charts.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open Filter Topology TopologicalSpace

variable {D B E I : Type} [TopologicalSpace B] [TopologicalSpace D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : I → Type} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
  [∀ i, FiniteDimensional ℝ (G i)]
  (p : D → B) (y : B) (b : OpenPartialHomeomorph B E)
  (c : ∀ i, OpenPartialHomeomorph D (E × G i))

private theorem separate_support (s : Set D) (ho : IsOpen s) [T2Space s]
    (W : Set D) (hw : W ⊆ s) (hk : IsCompact W) (z : D) (hz : z ∈ s) (he : z ∉ W) :
    Wᶜ ∈ 𝓝 z := by
  have hl : IsCompact ((Subtype.val : s → D) ⁻¹' W) := by
    rw [IsEmbedding.subtypeVal.isCompact_iff, Set.image_preimage_eq_of_subset]
    · exact hk
    · rwa [Subtype.range_coe]
  have hu := ho.isOpenEmbedding_subtypeVal.isOpenMap _ hl.isClosed.isOpen_compl
  exact mem_of_superset (hu.mem_nhds (show z ∈ _ from ⟨⟨z,hz⟩,he,rfl⟩))
    (by rintro _ ⟨w,h,rfl⟩; exact h)

private theorem retraction (hp : Continuous p) (hb : y ∈ b.source) [T2Space (p ⁻¹' b.source)]
    (hk : IsCompact (p ⁻¹' {y})) (ha : ∀ i, Adapted p b (c i))
    (hc : ∀ z, p z = y → ∃ i, z ∈ (c i).source)
    (hd : ∀ i j z, p z = y → z ∈ (c i).source → z ∈ (c j).source →
      ContDiffAt ℝ 1 (c j ∘ (c i).symm) (c i z)) :
    ∃ f, FixedSmooth (p ⁻¹' {y}) c f ∧ ∀ x, p x = y → ∀ᶠ z in 𝓝 x, p (f z) = y := by
  apply collapse_compact _ c hk
  intro x
  obtain ⟨i,hi⟩ := hc x.val x.property
  have hs (W : Set D) (hw : W ⊆ (c i).source) (hk : IsCompact W)
      (z : D) (hz : p z = y) (h : z ∉ W) : Wᶜ ∈ 𝓝 z :=
    separate_support _ (b.open_source.preimage hp) W (fun _ h => (ha i _ (hw h)).1)
      hk z (show p z ∈ b.source from hz.symm ▸ hb) h
  obtain ⟨f,hf,hr⟩ := slide p y b (c i) hb (ha i) hs x.val hi x.property
  refine ⟨f,hf,fun z hz => ?_⟩
  obtain ⟨he,h₁,h₂⟩ := hr z hz
  exact ⟨he,h₁,fun j hj => h₂ (c j) hj (hd j i z hz hj) (fun h => hd i j z hz h hj)⟩

/-- Local triviality from adapted smooth charts around a compact fibre
and connectedness of all the fibres. -/
theorem submersion_trivialization (hp : Continuous p)
    (ht : ∀ z, T2Space (p ⁻¹' {z})) (hs : ∀ z, ConnectedSpace (p ⁻¹' {z}))
    (hb : y ∈ b.source) [T2Space (p ⁻¹' b.source)]
    (hk : IsCompact (p ⁻¹' {y})) (ha : ∀ i, Adapted p b (c i))
    (hc : ∀ z, p z = y → ∃ i, z ∈ (c i).source)
    (hd : ∀ i j z, p z = y → z ∈ (c i).source → z ∈ (c j).source →
      ContDiffAt ℝ 1 (c j ∘ (c i).symm) (c i z)) :
    ∃ e : Bundle.Trivialization (p ⁻¹' {y}) p, y ∈ e.baseSet := by
  classical
  have := ht y
  have := hs y
  have := isCompact_iff_compactSpace.mp hk
  obtain ⟨f,hf,h⟩ := retraction p y b c hp hb hk ha hc hd
  let r := fun w => if e : p (f w) = y then (⟨f w,e⟩ : (p ⁻¹' {y})) else Classical.arbitrary _
  have hr (x : (p ⁻¹' {y})) : r x.val = x := by
    have he : p (f x.val) = y := (h _ x.property).self_of_nhds
    exact Subtype.ext (by simp only [r,dite_eq_left he,(hf _ x.property).1])
  have hu : Set.BijOn r (p ⁻¹' {y}) Set.univ :=
    ⟨fun _ _ => Set.mem_univ _,fun x hx z hz e =>
      congrArg Subtype.val ((hr ⟨x,hx⟩).symm.trans (e.trans (hr ⟨z,hz⟩))),
      fun x _ => ⟨x.val,x.property,hr x⟩⟩
  apply product_of_retraction p y ht (fun z => (hs z).toPreconnectedSpace) hk r hu
  apply IsLocalHomeomorphOn.mk
  intro x hx
  obtain ⟨i,hi⟩ := hc x hx
  have he : (fun z => (r z).val) =ᶠ[𝓝 x] f := by
    filter_upwards [h x hx] with z hz
    simp only [r,dite_eq_left hz]
  have hrx : ContinuousAt r x := IsInducing.subtypeVal.continuousAt_iff.mpr
    ((hf x hx).2.1.congr he.symm)
  have hd₁ : ContDiffAt ℝ 1 (fun z => c i (r ((c i).symm z)).val) (c i x) := by
    apply ((hf x hx).2.2 i hi).congr_of_eventuallyEq
    have h₁ : Tendsto (c i).symm (𝓝 (c i x)) (𝓝 x) := by
      simpa only [(c i).left_inv hi] using
        ((c i).continuousAt_symm ((c i).map_source hi)).tendsto
    exact (he.comp_tendsto h₁).fun_comp (c i)
  obtain ⟨e,hxe,hwe⟩ := slice_inverse p y b (c i) hb (ha i) r hr ⟨x,hx⟩ hi hrx hd₁
  exact ⟨e.restr {w | (p w,r w) = e w}, ⟨hxe, mem_interior_iff_mem_nhds.mpr hwe⟩,
    fun _ hw => interior_subset hw.2⟩

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
