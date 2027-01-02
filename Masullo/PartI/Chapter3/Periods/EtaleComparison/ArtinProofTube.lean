module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofProducts
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Connected.Clopen

/-!
# A product neighbourhood of a compact fibre

Suppose a retraction to one fibre, paired with projection to the base,
gives local coordinates at each point on the fibre. The tube lemma
first gives injectivity on one common neighbourhood, then puts a
product inside its image. The new compact slices are clopen in their
fibres, so connectedness makes them the entire fibres.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open Filter Topology TopologicalSpace

variable {B D : Type} [TopologicalSpace B] [TopologicalSpace D]
  (p : D → B) (y : B)

private theorem tube_injective {F : Type} [TopologicalSpace F] [T2Space F]
    (s : Set D) (hs : IsCompact s) (r : D → F) (hr : Set.InjOn r s)
    (h : IsLocalHomeomorphOn (fun z => (p z,r z)) s) :
    ∃ U : Opens D, s ⊆ U ∧ IsOpenEmbedding ((U : Set D).domRestrict (fun z => (p z,r z))) := by
  let f := fun z => (p z,r z)
  let W : Set (D × D) := {w | f w.1 = f w.2 → w.1 = w.2}
  have hw : s ×ˢ s ⊆ interior W := by
    rintro ⟨x,z⟩ ⟨hx,hz⟩
    apply mem_interior_iff_mem_nhds.mpr
    by_cases e : x = z
    · subst z
      obtain ⟨u, hu, he⟩ := h x hx
      filter_upwards [(u.open_source.prod u.open_source).mem_nhds ⟨hu,hu⟩] with w hw
      exact fun hg => u.injOn hw.1 hw.2 (by rw [← he]; exact hg)
    · have h₁ : ContinuousAt (fun w : D × D => r w.1) (x,z) :=
        ((h.continuousAt hx).snd).comp (f := Prod.fst) continuousAt_fst
      have h₂ : ContinuousAt (fun w : D × D => r w.2) (x,z) :=
        ((h.continuousAt hz).snd).comp (f := Prod.snd) continuousAt_snd
      filter_upwards [(h₁.ne_iff_eventually_ne h₂).mp (mt (hr hx hz) e)] with w hw
      exact fun hg => (hw (congrArg Prod.snd hg)).elim
  obtain ⟨V,T,hv,ht,hsv,hst,hvt⟩ := generalized_tube_lemma hs hs isOpen_interior hw
  let L := {x | ∃ e : OpenPartialHomeomorph D (B × F), x ∈ e.source ∧ f = e}
  have hl : IsOpen L := isOpen_iff_forall_mem_open.mpr fun x ⟨e,hx,he⟩ =>
    ⟨e.source, fun z hz => ⟨e,hz,he⟩, e.open_source, hx⟩
  let U : Opens D := ⟨(V ∩ T) ∩ L, (hv.inter ht).inter hl⟩
  refine ⟨U, fun x hx => ⟨⟨hsv hx,hst hx⟩, h x hx⟩, ?_⟩
  have hU : IsLocalHomeomorphOn f (U : Set D) := fun x hx => hx.2
  have hh : IsLocalHomeomorph ((U : Set D).domRestrict f) :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
      (hU.comp U.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
        (fun z _ => z.property))
  exact hh.isOpenEmbedding_of_injective fun x z e => Subtype.ext
    ((show (x.val,z.val) ∈ W from interior_subset (hvt ⟨x.property.1.1,z.property.1.2⟩)) e)

section
variable {F : Type} [TopologicalSpace F] [CompactSpace F] [Nonempty F]

private theorem exhaust (t : ∀ z, T2Space (p ⁻¹' {z}))
    (c : ∀ z, PreconnectedSpace (p ⁻¹' {z})) (A : Opens B) (g : A × F → D)
    (hg : IsOpenEmbedding g) (he : ∀ z, p (g z) = z.1.val) :
    Set.range g = p ⁻¹' (A : Set B) := by
  ext x
  refine ⟨fun ⟨z,hz⟩ => hz ▸ Set.mem_preimage.mpr ((he z).symm ▸ z.1.property), ?_⟩
  intro hx
  let w : A := ⟨p x,hx⟩
  let k : F → (p ⁻¹' {p x}) := fun b => ⟨g (w,b),he _⟩
  have hk : Continuous k :=
    (hg.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  have ho : Set.range k = (Subtype.val : (p ⁻¹' {p x}) → D) ⁻¹' Set.range g := by
    ext z
    constructor
    · rintro ⟨b,rfl⟩
      exact ⟨(w,b),rfl⟩
    · rintro ⟨⟨v,b⟩,h⟩
      have hw : v = w := Subtype.ext ((he (v,b)).symm.trans ((congrArg p h).trans z.property))
      subst v
      exact ⟨b,Subtype.ext h⟩
  have := t (p x)
  have hcl : IsClopen (Set.range k) := ⟨(isCompact_range hk).isClosed,
    by rw [ho]; exact hg.isOpen_range.preimage continuous_subtypeVal⟩
  have hu := (preconnectedSpace_iff_clopen.mp (c (p x)) _ hcl).resolve_left
    (Set.range_nonempty k).ne_empty
  exact show (⟨x,rfl⟩ : (p ⁻¹' {p x})) ∈ Subtype.val ⁻¹' Set.range g from
    (ho ▸ hu : _ = Set.univ) ▸ Set.mem_univ _

variable [T2Space F]

/-- Extend local coordinates at the compact central fibre to a single
trivialization. The Hausdorff hypotheses are entirely fibrewise. -/
theorem product_of_retraction (t : ∀ z, T2Space (p ⁻¹' {z}))
    (c : ∀ z, PreconnectedSpace (p ⁻¹' {z})) (hs : IsCompact (p ⁻¹' {y}))
    (r : D → F) (hr : Set.BijOn r (p ⁻¹' {y}) Set.univ)
    (h : IsLocalHomeomorphOn (fun z => (p z,r z)) (p ⁻¹' {y})) :
    ∃ e : Bundle.Trivialization F p, y ∈ e.baseSet := by
  obtain ⟨U,hu,hk⟩ := tube_injective p _ hs r hr.injOn h
  let k := (U : Set D).domRestrict (fun z => (p z,r z))
  have hw : ({y} : Set B) ×ˢ (Set.univ : Set F) ⊆ Set.range k := by
    rintro ⟨b,w⟩ ⟨hb,hw⟩
    obtain ⟨x,hx,rfl⟩ := hr.surjOn hw
    exact ⟨⟨x,hu hx⟩, Prod.ext ((show p x = y from hx).trans (show b = y from hb).symm) rfl⟩
  obtain ⟨V,T,hv,_,hy,ht,hvt⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    hk.isOpen_range hw
  let A : Opens B := ⟨V,hv⟩
  have ha (z : A × F) : (z.1.val,z.2) ∈ Set.range k :=
    hvt ⟨z.1.property,ht (Set.mem_univ _)⟩
  choose g hg using ha
  have ho : IsOpenEmbedding g := by
    apply IsOpenEmbedding.of_comp g hk
    rw [show k ∘ g = Prod.map Subtype.val id from funext hg]
    exact hv.isOpenEmbedding_subtypeVal.prodMap .id
  have he : IsOpenEmbedding (Subtype.val ∘ g) :=
    U.isOpen.isOpenEmbedding_subtypeVal.comp ho
  have hp (z : A × F) : p ((Subtype.val ∘ g) z) = z.1.val := congrArg Prod.fst (hg z)
  exact product_trivialization p A y (hy rfl) _ he hp (exhaust p t c A _ he hp)

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
