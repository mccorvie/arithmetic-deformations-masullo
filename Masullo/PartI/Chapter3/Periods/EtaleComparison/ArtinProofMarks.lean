module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofPositions
public import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Trivializing a finite family of markings

List the local sections using the local homeomorphism at each marking.
A simultaneous motion shows these sections remain distinct. The fibre
count then proves they exhaust all markings on nearby fibres.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open Filter Topology TopologicalSpace

variable {F B Z : Type} [TopologicalSpace F] [T2Space F] [TopologicalSpace B]
  [TopologicalSpace Z] (p : Z → B) (v : Z → F) (y : B)

private theorem local_marks (hp : IsLocalHomeomorph p) (h : ∀ z, p z = y →
    ∀ᶠ t in 𝓝 z, ContinuousAt v t) (i : (p ⁻¹' {y})) :
    ∃ u : B → Z, u y = i.val ∧ ∀ᶠ z in 𝓝 y, p (u z) = z ∧ ContinuousAt (v ∘ u) z := by
  obtain ⟨e, he, hpe⟩ := hp i.val
  have hi : e i.val = y := by rw [← hpe]; exact i.property
  have ht : y ∈ e.target := hi ▸ e.map_source he
  have hy : e.symm y = i.val := (congrArg e.symm hi.symm).trans (e.left_inv he)
  have hc : Tendsto e.symm (𝓝 y) (𝓝 i.val) := hy ▸ (e.continuousAt_symm ht).tendsto
  refine ⟨e.symm, hy, ?_⟩
  filter_upwards [e.open_target.mem_nhds ht, hc.eventually (h _ i.property)] with z hz hv
  exact ⟨by rw [hpe, e.right_inv hz], hv.comp (e.continuousAt_symm hz)⟩

/-- In local coordinates of a compact family, the marking at y can be
sent onto the entire nearby marking by a continuous family of bijections. -/
theorem move_marks (m : Movable F) (hp : IsLocalHomeomorph p)
    (hf : ∀ z, Finite (p ⁻¹' {z}))
    (hn : ∀ᶠ z in 𝓝 y, Nat.card (p ⁻¹' {z}) = Nat.card (p ⁻¹' {y}))
    (h : ∀ z, p z = y → ∀ᶠ t in 𝓝 z, ContinuousAt v t) (hi : Set.InjOn v (p ⁻¹' {y})) :
    ∃ k : B → F → F, ∀ᶠ z in 𝓝 y,
      Function.Bijective (k z) ∧ k z '' (v '' (p ⁻¹' {y})) = v '' (p ⁻¹' {z}) ∧
      ∀ x, ContinuousAt (fun w : B × F => k w.1 w.2) (z,x) := by
  have := hf y
  choose u hu hv using local_marks p v y hp h
  let a := fun i : (p ⁻¹' {y}) => v i.val
  have ha : Function.Injective a := fun i j e => Subtype.ext (hi i.property j.property e)
  obtain ⟨k, hk⟩ := m.follow a (fun i => v ∘ u i) y ha (fun i => congrArg v (hu i))
    (eventually_all.mpr fun i => (hv i).mono fun z hz => hz.2)
  refine ⟨k, ?_⟩
  filter_upwards [hn, hk, eventually_all.mpr hv] with z hzn hzk hz
  have := hf z
  let b : (p ⁻¹' {y}) → (p ⁻¹' {z}) := fun i => ⟨u i z, (hz i).1⟩
  have hb : Function.Bijective b := by
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_, hzn.symm⟩
    intro i j e
    apply ha
    apply hzk.1.1
    rw [hzk.2.1, hzk.2.1]
    exact congrArg (fun t : (p ⁻¹' {z}) => v t.val) e
  refine ⟨hzk.1, Set.ext fun x => ?_, hzk.2.2⟩
  constructor
  · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
    exact ⟨u ⟨w,hw⟩ z, (hz _).1, (hzk.2.1 ⟨w,hw⟩).symm⟩
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨i, e⟩ := hb.2 ⟨w,hw⟩
    exact ⟨a i, ⟨i.val, i.property, rfl⟩, (hzk.2.1 i).trans (congrArg (fun t : (p ⁻¹' {z}) => v t.val) e)⟩

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
