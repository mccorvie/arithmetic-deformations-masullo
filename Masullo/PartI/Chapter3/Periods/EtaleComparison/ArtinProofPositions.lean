module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofMotion
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Filter.Finite

/-!
# Simultaneous motion of finitely many points

Choose disjoint neighbourhoods once at the central parameter.
After shrinking, every moving point stays in its own neighbourhood.
The product of supported motions then realizes the entire list.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open Filter Topology TopologicalSpace

variable {F B I : Type} [TopologicalSpace F] [T2Space F] [TopologicalSpace B]

section
variable [Finite I] (a : I → F) (u : I → B → F) (y : B)

private theorem move_list (m : Movable F) (ha : Function.Injective a)
    (hu : ∀ i, u i y = a i) (hc : ∀ᶠ z in 𝓝 y, ∀ i, ContinuousAt (u i) z)
    (s : Finset I) :
    ∃ h : B → F → F, ∀ᶠ z in 𝓝 y,
      Function.Bijective (h z) ∧ (∀ i ∈ s, h z (a i) = u i z) ∧
      (∀ i ∉ s, h z (a i) = a i) ∧
      ∀ x, ContinuousAt (fun p : B × F => h p.1 p.2) (z,x) := by
  classical
  obtain ⟨V, hv, hd⟩ := (Set.finite_range a).t2_separation
  have hn (i : I) := (hv (a i)).2.mem_nhds (hv (a i)).1
  have he : ∀ᶠ z in 𝓝 y, ∀ i, u i z ∈ V (a i) :=
    eventually_all.mpr fun i => hc.self_of_nhds i (by rw [hu]; exact hn i)
  have hdj {i j : I} (h : i ≠ j) := Set.disjoint_left.mp
    (hd (Set.mem_range_self i) (Set.mem_range_self j) (ha.ne h))
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => id, Eventually.of_forall fun z =>
      ⟨Function.bijective_id, fun i hi => (Finset.notMem_empty i hi).elim,
        fun _ _ => rfl, fun _ => continuousAt_snd⟩⟩
  | @insert i s hi ih =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨w, hw⟩ := m (a i) _ (hn i)
    have ht : Tendsto (u i) (𝓝 y) (𝓝 (a i)) := hu i ▸ (hc.self_of_nhds i).tendsto
    refine ⟨fun z => w (u i z) ∘ g z, ?_⟩
    filter_upwards [hc, hg, he, ht.eventually hw] with z hcz hgz hze hwz
    refine ⟨hwz.1.comp hgz.1, ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [Function.comp_apply, hgz.2.2.1 _ hi, hwz.2.1]
      · have hjn : j ≠ i := fun e => hi (e ▸ hj)
        rw [Function.comp_apply, hgz.2.1 j hj, hwz.2.2.1 _ (hdj hjn (hze j))]
    · intro j hj
      have hjn : j ≠ i := fun e => hj (Finset.mem_insert.mpr (.inl e))
      have hjs : j ∉ s := fun e => hj (Finset.mem_insert.mpr (.inr e))
      rw [Function.comp_apply, hgz.2.2.1 j hjs, hwz.2.2.1 _ (hdj hjn (hv _).1)]
    · intro x
      have hh : ContinuousAt (fun p : B × F => (u i p.1, g p.1 p.2)) (z,x) :=
        ((hcz i).comp (f := Prod.fst) continuousAt_fst).prodMk (hgz.2.2.2 x)
      exact (hwz.2.2.2 (g z x)).comp (f := fun p : B × F => (u i p.1, g p.1 p.2)) hh

/-- A simultaneously varying bijection moving a fixed configuration
of points to a finite list of continuous sections. -/
theorem Movable.follow (m : Movable F) (ha : Function.Injective a)
    (hu : ∀ i, u i y = a i) (hc : ∀ᶠ z in 𝓝 y, ∀ i, ContinuousAt (u i) z) :
    ∃ h : B → F → F, ∀ᶠ z in 𝓝 y,
      Function.Bijective (h z) ∧ (∀ i, h z (a i) = u i z) ∧
      ∀ x, ContinuousAt (fun p : B × F => h p.1 p.2) (z,x) := by
  let := Fintype.ofFinite I
  obtain ⟨h, hh⟩ := move_list a u y m ha hu hc Finset.univ
  exact ⟨h, hh.mono fun z hz => ⟨hz.1, fun i => hz.2.1 i (Finset.mem_univ _), hz.2.2.2⟩⟩

end

/-- A continuous family of bijections on a compact Hausdorff space
has a continuous family of inverses. No separation is needed on B. -/
theorem fibre_product_homeo [CompactSpace F] (h : B → F → F)
    (hb : ∀ z, Function.Bijective (h z)) (hc : Continuous (fun p : B × F => h p.1 p.2)) :
    ∃ e : B × F ≃ₜ B × F, ∀ z x, e (z,x) = (z,h z x) := by
  let g := fun p : B × F => (p.1, h p.1 p.2)
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨z,x⟩ ⟨w,y⟩ he
      obtain rfl : z = w := congrArg Prod.fst he
      exact Prod.ext rfl ((hb _).1 (congrArg Prod.snd he))
    · rintro ⟨z,x⟩
      obtain ⟨y,rfl⟩ := (hb z).2 x
      exact ⟨(z,y),rfl⟩
  have hk : IsClosedMap g := by
    intro S hs
    let f := fun p : (B × F) × F => (p.1.1,p.2)
    have hf : Continuous f := (continuous_fst.fst).prodMk continuous_snd
    have he : g '' S = Prod.fst '' (f ⁻¹' S ∩ {p | h p.1.1 p.2 = p.1.2}) := by
      ext z
      constructor
      · rintro ⟨p,hp,rfl⟩
        exact ⟨(g p,p.2), ⟨hp, rfl⟩, rfl⟩
      · rintro ⟨⟨z,x⟩,⟨hp,he⟩,rfl⟩
        exact ⟨(z.1,x), hp, Prod.ext rfl he⟩
    rw [he]
    exact isClosedMap_fst_of_compactSpace _ ((hs.preimage hf).inter
      (isClosed_eq (hc.comp hf) continuous_fst.snd))
  exact ⟨(Equiv.ofBijective g hg).toHomeomorphOfContinuousClosed
    (continuous_fst.prodMk hc) hk, fun _ _ => rfl⟩

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
