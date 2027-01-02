module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_Pushout
public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_Cover

/-!
# Compatible labellings on the pullback of a finite open cover
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof

open CategoryTheory Limits AlgebraicGeometry
open Masullo.PartII.Chapter2 SpecialDiagonal SmoothLift ChartIntersection

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} {C D : Chart g}
  {W : Chart (fibreStructure f C)} {T : Chart (fibreStructure f D)}

open ChartCech
local notation "Faces(" I ")" => {s : Finset I // Finset.Nonempty s}

/-- The pullback map for the source fibres is affine. -/
theorem fibre_affine (f : X ⟶ Y) (t : C ⟶ D) : IsAffineHom (fibreSourceMap f t) :=
  MorphismProperty.of_isPullback (P := @IsAffineHom) (fibre_square f t).flip
    (inferInstanceAs (IsAffineHom (Spec.map t.base.left.unop)))

/-- Add the images of the old labels to a labelling on the new open. -/
theorem enlarge (t : C ⟶ D) (W : Chart (fibreStructure f C)) (T : Chart (fibreStructure f D))
    (p : ((transport f t).obj T).U ⟶ W.U) :
    ∃ V : Chart (fibreStructure f D), V.U = T.U ∧ Nonempty (W ⟶ (transport f t).obj V) := by
  classical
  let l := W.V.image (fun x ↦ p.left.unop x)
  let h : Function.Surjective (MvPolynomial.eval₂Hom (chartScalars (fibreStructure f D) T.U)
      (Subtype.val : ↥(T.V ∪ l) → T.U.left.unop)) := by
    intro y
    obtain ⟨x, hx⟩ := T.generates y
    refine ⟨MvPolynomial.rename (fun v : T.V ↦
      (⟨v.1, Finset.mem_union_left _ v.2⟩ : ↥(T.V ∪ l))) x, ?_⟩
    exact (MvPolynomial.eval₂Hom_rename _ _ _ _).trans hx
  exact ⟨⟨T.U, T.V ∪ l, h⟩, rfl, ⟨⟨p, fun v hv ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)⟩⟩⟩

variable [Smooth g] [Smooth f] [IsProper f]

/-- A single source label admits a compatible label on the inverse image. -/
theorem lift_label (t : C ⟶ D) (W : Chart (fibreStructure f C)) [IsOpenImmersion W.U.hom]
    (U : (pullback f C.U.hom).Opens) (ha : IsAffineOpen U)
    (hr : Set.range W.U.hom = SetLike.coe U) :
    ∃ V : Chart (fibreStructure f D), IsOpenImmersion V.U.hom ∧
      Set.range V.U.hom = SetLike.coe (fibreSourceMap f t ⁻¹ᵁ U) ∧
      Nonempty (W ⟶ (transport f t).obj V) := by
  have := fibre_affine f t
  obtain ⟨T, ho, ht⟩ := exists_label f D _ (ha.preimage (fibreSourceMap f t))
  have hs : Set.range (T.U.hom ≫ fibreSourceMap f t) ⊆ Set.range W.U.hom := by
    rintro _ ⟨x, rfl⟩
    rw [hr]
    exact (show T.U.hom x ∈ SetLike.coe (fibreSourceMap f t ⁻¹ᵁ U) by rw [← ht]; exact Set.mem_range_self x)
  let p := Spec.preimage (IsOpenImmersion.lift W.U.hom (T.U.hom ≫ fibreSourceMap f t) hs)
  have hw : Spec.map p ≫ W.U.hom = T.U.hom ≫ fibreSourceMap f t := by
    rw [show Spec.map p = _ from Spec.map_preimage _, IsOpenImmersion.lift_fac]
  obtain ⟨V, hv, h⟩ := enlarge t W T (MorphismProperty.CostructuredArrow.homMk p.op trivial hw)
  exact ⟨V, by rw [hv]; exact ho, by rw [hv]; exact ht, h⟩

end Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof
