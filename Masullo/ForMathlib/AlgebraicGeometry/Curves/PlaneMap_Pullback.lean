module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Properties

/-!
# A proper map on an open subscheme recovers the whole inverse image

In a commuting square of open immersions, properness of the map to the
smaller target makes its image closed in the pullback. Irreducibility
then identifies the pullback with the original nonempty open.
-/

public section
noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Masullo.PlaneMap

variable {U X V Y : Scheme.{u}} [IsIntegral X] [Nonempty U]
  (j : U ⟶ X) [IsOpenImmersion j] (g : U ⟶ V) [IsProper g]
  (f : X ⟶ Y) [IsSeparated f] (a : V ⟶ Y) [IsOpenImmersion a]

/-- A proper morphism onto the smaller target has no extra points above it
in a separated extension to an integral scheme. -/
theorem pullback_open (e : j ≫ f = g ≫ a) : IsPullback j g f a := by
  let t := pullback.lift j g e
  have t₁ : t ≫ pullback.fst f a = j := pullback.lift_fst _ _ _
  have t₂ : t ≫ pullback.snd f a = g := pullback.lift_snd _ _ _
  have : IsOpenImmersion (t ≫ pullback.fst f a) := by rw [t₁]; infer_instance
  have : IsOpenImmersion t := IsOpenImmersion.of_comp t (pullback.fst f a)
  have : IsProper (t ≫ pullback.snd f a) := by rw [t₂]; infer_instance
  have : IsProper t := IsProper.of_comp t (pullback.snd f a)
  have : Nonempty ↥(pullback f a : Scheme.{u}) := ⟨t (Classical.arbitrary U)⟩
  have : IsIntegral (pullback f a) := isIntegral_of_isOpenImmersion (pullback.fst f a)
  have hd := t.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  have hs : t.opensRange = ⊤ := by
    apply SetLike.coe_injective
    change Set.range t = Set.univ
    rw [← t.isClosedMap.isClosed_range.closure_eq, hd.closure_eq]
  have := isIso_of_isOpenImmersion_of_opensRange_eq_top t hs
  exact IsPullback.of_iso_pullback ⟨e⟩ (asIso t) t₁ t₂

omit [IsIntegral X] [Nonempty U] [IsProper g] [IsSeparated f] [IsOpenImmersion j]
  [IsOpenImmersion a] in
/-- The inverse image of the open range is exactly the given range. -/
theorem inverse_range (h : IsPullback j g f a) : Set.range j = f ⁻¹' Set.range a := by
  rw [← Scheme.Pullback.range_fst, ← h.isoPullback_hom_fst (C := Scheme)]
  change Set.range (pullback.fst f a ∘ h.isoPullback.hom) = _
  exact (Scheme.homeoOfIso h.isoPullback).surjective.range_comp _

end Masullo.PlaneMap
