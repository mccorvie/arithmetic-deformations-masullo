module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofTiles

/-!
# Contracting up to a family of disjoint neighbourhoods
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open Topology TopologicalSpace
open scoped unitInterval

section
variable {X : Type} [TopologicalSpace X] {J : Type}

private theorem contract_piece (H : C(I × X, X)) (h₀ : ∀ x, H (0, x) = x)
    (U V : Opens X) [ContractibleSpace U] (hv : IsClopen (V : Set X))
    (h : U ≤ V) (hr : ∀ x : V, H (1, x.val) ∈ U) : ContractibleSpace V := by
  let j : C(U, V) := ⟨fun x => ⟨x.val, h x.property⟩, continuous_subtypeVal.subtype_mk _⟩
  let r : C(V, U) := ⟨fun x => ⟨H (1, x.val), hr x⟩,
    (H.continuous.comp (continuous_const.prodMk continuous_subtypeVal)).subtype_mk _⟩
  have hm (t : I) (x : V) : H (t, x.val) ∈ V := by
    have e := (hv.preimage (H.continuous.comp
      (continuous_id.prodMk (continuous_const (y := x.val))))).eq_univ
      ⟨0, show H (0, x.val) ∈ V from (h₀ x.val).symm ▸ x.property⟩
    exact Set.eq_univ_iff_forall.mp e t
  have hh : (ContinuousMap.id V).Homotopic (j.comp r) := by
    refine ⟨⟨⟨fun z => ⟨H (z.1, z.2.val), hm z.1 z.2⟩, ?_⟩,
      fun x => Subtype.ext (h₀ x.val), fun _ => rfl⟩⟩
    exact (H.continuous.comp (continuous_fst.prodMk
      (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
  obtain ⟨x, hx⟩ := ((id_nullhomotopic U).comp_left r).comp_right j
  exact (contractible_iff_id_nullhomotopic V).mpr ⟨x, hh.trans hx⟩

private theorem clopen_piece (V : J → Opens X) (h : ∀ x, ∃ i, x ∈ V i)
    (d : Pairwise (fun i j => Disjoint (V i) (V j))) (i : J) :
    IsClopen (V i : Set X) := by
  refine ⟨isOpen_compl_iff.mp ?_, (V i).isOpen⟩
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨j, hj⟩ := h x
  have ne : i ≠ j := fun e => hx (e.symm ▸ hj)
  apply Filter.mem_of_superset ((V j).isOpen.mem_nhds hj)
  intro y hy hz
  have hm : y ∈ V i ⊓ V j := ⟨hz, hy⟩
  rw [(d ne).eq_bot] at hm
  exact hm

/-- If the identity can be deformed into disjoint contractible opens,
fixing a marked point of each, the preimages of these opens at the
end of the deformation form a contractible partition. -/
theorem tiles_of_compression (U : J → Opens X) (d : Pairwise (fun i j => Disjoint (U i) (U j)))
    (c : ∀ i, ContractibleSpace (U i))
    (H : C(I × X, X)) (h₀ : ∀ x, H (0, x) = x)
    (h₁ : ∀ x, ∃ i, H (1, x) ∈ U i)
    (hfix : ∀ i, ∃ x ∈ U i, H (1, x) = x) :
    ∃ V : J → Opens X, Tiles ⊤ V := by
  let r : C(X, X) := ⟨fun x => H (1, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let V (i : J) := Opens.comap r (U i)
  have hd : Pairwise (fun i j => Disjoint (V i) (V j)) := by
    intro i j ne
    dsimp only [V]
    rw [disjoint_iff, ← map_inf, (d ne).eq_bot, map_bot]
  have cov (x : X) : ∃ i, x ∈ V i := h₁ x
  refine ⟨V, le_antisymm (by intro x _; exact Opens.mem_iSup.mpr (cov x)) le_top, ?_, hd⟩
  intro i
  have hv := clopen_piece V h₁ hd i
  have hm : U i ≤ V i := by
    obtain ⟨x, hx, he⟩ := hfix i
    have hh : x ∈ V i := show H (1, x) ∈ U i from he.symm ▸ hx
    have e := (hv.preimage (continuous_subtypeVal (p := fun y => y ∈ U i))).eq_univ
      ⟨⟨x, hx⟩, hh⟩
    exact fun y hy => Set.eq_univ_iff_forall.mp e ⟨y, hy⟩
  exact contract_piece H h₀ (U i) (V i) hv hm (fun x => x.property)

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
