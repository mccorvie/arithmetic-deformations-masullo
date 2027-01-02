module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofMarks
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofProducts

/-!
# Moving punctures in a locally trivial compact family

The topology on the base need not be Hausdorff. All separation
arguments occur in the compact model of the central fibre.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open Filter Topology TopologicalSpace

variable {B F D U Z : Type} [TopologicalSpace B] [TopologicalSpace F]
  [TopologicalSpace D] [TopologicalSpace U] [TopologicalSpace Z]
  [T2Space F] [CompactSpace F]

/-- Remove a finite family of markings which is locally a homeomorphism
over the base and has locally constant fibre cardinality. -/
theorem punctured_trivialization (p : D → B) (j : U → D) (q : U → B) (hj : IsEmbedding j)
    (hq : Continuous q) (he : ∀ x, p (j x) = q x) (y : B) (hn : y ∈ Set.range q)
    (e : Bundle.Trivialization F p) (hy : y ∈ e.baseSet) (m : Movable F)
    (i : Z → D) (hi : Continuous i) (hin : Function.Injective i)
    (hr : Set.range j = (Set.range i)ᶜ)
    (b : Z → B) (hb : ∀ z, p (i z) = b z) (hl : IsLocalHomeomorph b)
    (hf : ∀ z, Finite (b ⁻¹' {z}))
    (hc : ∀ᶠ z in 𝓝 y, Nat.card (b ⁻¹' {z}) = Nat.card (b ⁻¹' {y})) :
    ∃ (S : Set F) (g : Bundle.Trivialization S q), y ∈ g.baseSet := by
  let v := fun z => (e (i z)).2
  have hs (z : Z) (hz : b z ∈ e.baseSet) : i z ∈ e.source :=
    e.mem_source.mpr ((hb z).symm ▸ hz)
  have hv (z : Z) (hz : b z = y) : ∀ᶠ u in 𝓝 z, ContinuousAt v u := by
    filter_upwards [hl.continuous.continuousAt (x := z)
      (e.open_baseSet.mem_nhds (hz.symm ▸ hy))] with u hu
    exact ((e.toOpenPartialHomeomorph.continuousAt (hs u hu)).comp
      (f := i) hi.continuousAt).snd
  have hinj : Set.InjOn v (b ⁻¹' {y}) := by
    intro z hz w hw heq
    have hz₁ := hs z ((show b z = y from hz).symm ▸ hy)
    have hw₁ := hs w ((show b w = y from hw).symm ▸ hy)
    apply hin
    apply e.toOpenPartialHomeomorph.injOn hz₁ hw₁
    exact Prod.ext (by rw [e.proj_toFun _ hz₁, e.proj_toFun _ hw₁, hb, hb,
      show b z = y from hz, show b w = y from hw]) heq
  obtain ⟨k,hk⟩ := move_marks b v y m hl hf hc hv hinj
  obtain ⟨W, hw, ho, hyw⟩ := mem_nhds_iff.mp (hk.and (e.open_baseSet.mem_nhds hy))
  let A : Opens B := ⟨W, ho⟩
  have ha : (A : Set B) ⊆ e.baseSet := fun _ h => (hw h).2
  have hkc : Continuous (fun z : A × F => k z.1.val z.2) := by
    rw [continuous_iff_continuousAt]
    intro z
    exact ((hw z.1.property).1.2.2 z.2).comp
      (f := Prod.map Subtype.val id) (continuous_subtypeVal.prodMap continuous_id).continuousAt
  obtain ⟨l,hlk⟩ := fibre_product_homeo (fun z : A => k z.val)
    (fun z => (hw z.property).1.1) hkc
  let T := e.preimageHomeomorph ha
  let H := l.trans T.symm
  have ht (z : A × F) : T (H z) = (z.1,k z.1.val z.2) :=
    (T.apply_symm_apply _).trans (hlk _ _)
  have hp (z : A × F) : p (H z).val = z.1.val := by
    have h := ht z
    unfold T at h
    rw [e.preimageHomeomorph_apply] at h
    exact congrArg (fun x : A × F => x.1.val) h
  let R := v '' (b ⁻¹' {y})
  refine ⟨Rᶜ, restrict_product p j q hj hq he A y hyw hn H hp _ ?_⟩
  intro z
  rw [hr, Set.mem_compl_iff, Set.mem_compl_iff]
  apply not_congr
  have hh : k z.1.val z.2 ∈ v '' (b ⁻¹' {z.1.val}) ↔ z.2 ∈ R := by
    rw [← (hw z.1.property).1.2.1]
    exact ⟨fun ⟨_, hx, he⟩ => (hw z.1.property).1.1.1 he ▸ hx,
      fun hx => ⟨_, hx, rfl⟩⟩
  rw [← hh]
  have heq : (e (H z).val).2 = k z.1.val z.2 := congrArg Prod.snd (ht z)
  constructor
  · rintro ⟨w,hwi⟩
    exact ⟨w, (hb _).symm.trans ((congrArg p hwi).trans (hp z)),
      (congrArg (fun x => (e x).2) hwi).trans heq⟩
  · rintro ⟨w,hwz,hvw⟩
    have hbw : b w = z.1.val := hwz
    have hiw := hs w (hbw.symm ▸ ha z.1.property)
    have hhz := e.mem_source.mpr (ha (H z).property)
    refine ⟨w, e.toOpenPartialHomeomorph.injOn hiw hhz (Prod.ext ?_ (hvw.trans heq.symm))⟩
    rw [e.proj_toFun _ hiw, e.proj_toFun _ hhz, hb, hbw, hp]

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
