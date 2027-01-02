module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofVertical
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofTube
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Coordinates on the fixed fibre

A chart whose first coordinate factors through projection identifies
the central fibre with a slice. Apply the inverse function theorem in
this chart and transfer the result back to the actual fibre subtype.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open Filter Topology TopologicalSpace

variable {D B E G : Type} [TopologicalSpace B] [TopologicalSpace D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
  (p : D → B) (y : B) (b : OpenPartialHomeomorph B E) (c : OpenPartialHomeomorph D (E × G))

/-- Adapted coordinates for a submersion. -/
@[expose] def Adapted : Prop :=
  ∀ z ∈ c.source, p z ∈ b.source ∧ (c z).1 = b (p z)

private theorem in_slice (hb : y ∈ b.source) (hc : Adapted p b c)
    (u : G) (hu : (b y,u) ∈ c.target) : p (c.symm (b y,u)) = y := by
  obtain ⟨h,e⟩ := hc _ (c.map_target hu)
  exact b.injOn h hb (e.symm.trans (congrArg Prod.fst (c.right_inv hu)))

private theorem slice_chart (hb : y ∈ b.source) (hc : Adapted p b c)
    (x : (p ⁻¹' {y})) (hx : x.val ∈ c.source) :
    ∃ a : OpenPartialHomeomorph (p ⁻¹' {y}) G, x ∈ a.source ∧
      ∀ z, a z = (c z.val).2 := by
  classical
  let g := fun u : G => if h : (b y,u) ∈ c.target then
    (⟨c.symm (b y,u), in_slice p y b c hb hc u h⟩ : (p ⁻¹' {y})) else x
  have hg (u : G) (hu : (b y,u) ∈ c.target) : (g u).val = c.symm (b y,u) := by
    simp only [g, dite_eq_left hu]
  have he (w : (p ⁻¹' {y})) (hw : w.val ∈ c.source) : (b y,(c w.val).2) = c w.val :=
    Prod.ext (((hc _ hw).2.trans (congrArg b w.property)).symm) rfl
  have ht (w : (p ⁻¹' {y})) (hw : w.val ∈ c.source) : (b y,(c w.val).2) ∈ c.target := by
    rw [he w hw]
    exact c.map_source hw
  refine ⟨{
    toFun := fun z => (c z.val).2
    invFun := g
    source := Subtype.val ⁻¹' c.source
    target := Prod.mk (b y) ⁻¹' c.target
    map_source' := fun w hw => ht w hw
    map_target' := fun u hu => show (g u).val ∈ c.source from by
      rw [hg _ hu]; exact c.map_target hu
    left_inv' := fun w hw => Subtype.ext (by rw [hg _ (ht w hw), he w hw, c.left_inv hw])
    right_inv' := fun u hu => by rw [hg _ hu, c.right_inv hu]
    open_source := c.open_source.preimage continuous_subtypeVal
    open_target := c.open_target.preimage (continuous_const.prodMk continuous_id)
    continuousOn_toFun := (c.continuousOn.comp continuous_subtypeVal.continuousOn
      (fun _ h => h)).snd
    continuousOn_invFun := ?_ }, hx,fun _ => rfl⟩
  rw [IsInducing.subtypeVal.continuousOn_iff]
  exact (c.continuousOn_symm.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ h => h)).congr hg

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]

/-- Given a retraction smooth in the indicated coordinates, the
original projection and the retraction form a chart at x. -/
theorem slice_inverse (hb : y ∈ b.source) (hc : Adapted p b c)
    (r : D → (p ⁻¹' {y})) (hr : ∀ w : (p ⁻¹' {y}), r w.val = w)
    (x : (p ⁻¹' {y})) (hx : x.val ∈ c.source)
    (hrx : ContinuousAt r x.val)
    (hd : ContDiffAt ℝ 1 (fun z => c (r (c.symm z)).val) (c x.val)) :
    ∃ e : OpenPartialHomeomorph D (B × (p ⁻¹' {y})), x.val ∈ e.source ∧
      ∀ᶠ z in 𝓝 x.val, (p z,r z) = e z := by
  obtain ⟨a, ha, ea⟩ := slice_chart p y b c hb hc x hx
  have he : (b y,(c x.val).2) = c x.val :=
    Prod.ext (((hc _ hx).2.trans (congrArg b x.property)).symm) rfl
  let f := fun z => (c (r (c.symm z)).val).2
  have hf : ContDiffAt ℝ 1 f (b y,(c x.val).2) := he.symm ▸ hd.snd
  have hs : ∀ᶠ v in 𝓝 (c x.val).2, f (b y,v) = v := by
    have hm : (b y,(c x.val).2) ∈ c.target := he.symm ▸ c.map_source hx
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt
      (c.open_target.mem_nhds hm)] with v hv
    let w : (p ⁻¹' {y}) := ⟨c.symm (b y,v), in_slice p y b c hb hc v hv⟩
    exact (congrArg (fun u : (p ⁻¹' {y}) => (c u.val).2) (hr w)).trans
      (congrArg Prod.snd (c.right_inv hv))
  obtain ⟨d, hdx, ed⟩ := vertical_inverse (b y) (c x.val).2 f hf hs
  let g := c.trans d
  have hg : x.val ∈ g.source := ⟨hx, show c x.val ∈ d.source from he ▸ hdx⟩
  have hge (w : D) (hw : w ∈ c.source) : g w = (b.prod a) (p w,r w) := by
    rw [show g w = d (c w) from rfl,ed]
    apply Prod.ext (hc _ hw).2
    change (c (r (c.symm (c w))).val).2 = a (r w)
    rw [c.left_inv hw,ea]
  have hga : g x.val ∈ (b.prod a).target := by
    rw [hge _ hx,hr]
    exact (b.prod a).map_source ⟨(hc _ hx).1,ha⟩
  refine ⟨g.trans (b.prod a).symm, ⟨hg,hga⟩, ?_⟩
  filter_upwards [c.open_source.mem_nhds hx,
    hrx (a.open_source.mem_nhds (show r x.val ∈ a.source by rw [hr]; exact ha))] with w hw hw₁
  rw [OpenPartialHomeomorph.trans_apply, hge w hw, (b.prod a).left_inv (show (p w,r w) ∈ (b.prod a).source from ⟨(hc _ hw).1,hw₁⟩)]

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
