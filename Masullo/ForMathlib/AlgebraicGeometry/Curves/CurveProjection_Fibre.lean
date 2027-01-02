module

public import Masullo.ForMathlib.AlgebraicGeometry.Curves.PlaneMap_Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Restricting a finite projection to an affine chart

The pullback square is used twice. It preserves the point fibre and
restricts the locus on which the map is étale.
-/

public section
noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Masullo.PlaneMap

namespace Masullo.CurveProjection

variable {U X V Y : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (g : U ⟶ V)
  (f : X ⟶ Y) (a : V ⟶ Y) [IsOpenImmersion a]

/-- Point counts agree in the pullback of the open chart. -/
theorem point_count (sq : IsPullback j g f a)
    (y : V) : Nat.card ↥(g ⁻¹' {y}) = Nat.card ↥(f ⁻¹' {a y}) := by
  let w (x : U) : f (j x) = a (g x) := congrArg (fun t : U ⟶ Y => t x) sq.w
  let t : ↥(g ⁻¹' {y}) → ↥(f ⁻¹' {a y}) :=
    fun x => ⟨j x.val, (w x.val).trans (congrArg (fun z => a z) x.property)⟩
  apply Nat.card_congr (Equiv.ofBijective t _)
  constructor
  · intro x z e
    exact Subtype.ext (j.isOpenEmbedding.injective (congrArg Subtype.val e))
  · intro x
    have h : x.val ∈ Set.range j := by
      rw [inverse_range j g f a sq]
      exact ⟨y, (show f x.val = a y from x.property).symm⟩
    obtain ⟨z, hz⟩ := h
    have he : g z = y := a.isOpenEmbedding.injective
      ((w z).symm.trans ((congrArg (fun b => f b) hz).trans x.property))
    exact ⟨⟨z, he⟩, Subtype.ext hz⟩

omit [IsOpenImmersion j] [IsOpenImmersion a] in
/-- Surjectivity is preserved by pullback. -/
theorem pullback_surjective (sq : IsPullback j g f a)
    [Surjective f] : Surjective g := by
  rw [← sq.isoPullback_hom_snd]
  infer_instance

/-- An open of the affine target with all inverse images in an étale chart
is contained in the good locus of the restricted map. -/
theorem restrict_etale (sq : IsPullback j g f a)
    (B : X.Opens) [Etale (B.ι ≫ f)] (W : V.Opens)
    (h : ∀ y ∈ W, f ⁻¹' {a y} ⊆ B) : Etale (g ∣_ W) := by
  let l := (g ⁻¹ᵁ W).ι ≫ j
  have hl : Set.range l ⊆ Set.range B.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact h (g x.val) x.property (congrArg (fun t : U ⟶ Y => t x.val) sq.w)
  have he : Etale (l ≫ f) := by
    rw [← IsOpenImmersion.lift_fac B.ι l hl, Category.assoc]
    infer_instance
  have : Etale ((g ∣_ W) ≫ W.ι ≫ a) := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, ← sq.w, ← Category.assoc]
    exact he
  exact Etale.of_comp _ (W.ι ≫ a)

end Masullo.CurveProjection
