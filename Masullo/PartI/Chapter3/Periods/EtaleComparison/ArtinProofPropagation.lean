module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofFibreModel
import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofTransport

/-!
# Testing the fibres at a single point of a connected base
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Topology TopologicalSpace

section
variable {E S Y : TopCat.{0}} (p : E ⟶ S) [PreconnectedSpace S]

/-- A single fibre supplies the model for every bundle chart, up to
changing fibre coordinates. -/
theorem local_tiles_of_one (h : TrivialAround p) (b : BallBasis S)
    {F : TopCat.{0}} [MetrizableSpace F] [StronglyLocallyContractibleSpace F]
    {n : ℕ} (s : Tiled F n) (x : S) (u : F ≃ₜ (p ⁻¹' {x})) : LocalPatches p n := by
  let P := fun y => Nonempty (F ≃ₜ (p ⁻¹' {y}))
  have hl : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_exists_open P).mpr
    intro y
    obtain ⟨G, e, he⟩ := h y
    refine ⟨e.baseSet, e.open_baseSet, he, ?_⟩
    intro z hz
    let v := (e.preimageSingletonHomeomorph hz).trans (e.preimageSingletonHomeomorph he).symm
    exact propext ⟨fun ⟨d⟩ => ⟨d.trans v⟩, fun ⟨d⟩ => ⟨d.trans v.symm⟩⟩
  apply TrivialTiles.local_patches _ _ b
  intro y
  obtain ⟨G, e, he⟩ := h y
  obtain ⟨a⟩ : P y := (hl.apply_eq_of_preconnectedSpace x y) ▸ (show P x from ⟨u⟩)
  exact ⟨F, e.transFiberHomeomorph ((e.preimageSingletonHomeomorph he).symm.trans a.symm),
    he, inferInstance, inferInstance, s⟩

/-- Specialization to one disc on each side. -/
theorem local_patches_of_one (h : TrivialAround p) (b : BallBasis S)
    {F : TopCat.{0}} [MetrizableSpace F] [StronglyLocallyContractibleSpace F]
    {n : ℕ} (s : Shape F n) (x : S) (u : F ≃ₜ (p ⁻¹' {x})) : LocalPatches p n :=
  local_tiles_of_one p h b s.tiled x u

private theorem one_direction (i : Y ⟶ E) (hi : IsCoveringMap i)
    {F : TopCat.{0}} (e : Bundle.Trivialization F p) (B : Opens S) [ContractibleSpace B]
    (hs : (B : Set S) ⊆ e.baseSet) {x y : S} (hx : x ∈ B) (hy : y ∈ B) :
    IsPreconnected (i ⁻¹' (p ⁻¹' {x})) → IsPreconnected (i ⁻¹' (p ⁻¹' {y})) := by
  obtain ⟨γ⟩ := PathConnectedSpace.joined (⟨x, hx⟩ : B) (⟨y, hy⟩ : B)
  exact propagate_in_chart hi e (hs hx) (hs hy) (γ.map continuous_subtypeVal)
    (fun t => hs (γ t).property)

/-- Across a preconnected base, a covering of a locally trivial
family has preconnected fibres as soon as this holds at one point. -/
theorem preconnected_over_one (h : TrivialAround p) (b : BallBasis S)
    (i : Y ⟶ E) (hi : IsCoveringMap i) (x : S)
    (hx : IsPreconnected (i ⁻¹' (p ⁻¹' {x}))) :
    ∀ y : S, IsPreconnected (i ⁻¹' (p ⁻¹' {y})) := by
  let P := fun y => IsPreconnected (i ⁻¹' (p ⁻¹' {y}))
  have hl : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_exists_open P).mpr
    intro y
    obtain ⟨F, e, he⟩ := h y
    obtain ⟨B, hy, hs, _, hc, _⟩ := b y ⟨e.baseSet, e.open_baseSet⟩ he
    refine ⟨B, B.isOpen, hy, fun z hz => propext ⟨?_, ?_⟩⟩
    · exact one_direction p i hi e B hs hz hy
    · exact one_direction p i hi e B hs hy hz
  intro y
  exact Eq.mp (hl.apply_eq_of_preconnectedSpace x y) hx

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
