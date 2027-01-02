module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedAlternatingRoof_Change
public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagramRoof_Paste

/-!
# Comparing a span over two descriptions of the same scalar map

The level ring of the tower is a bundled algebra. The ordinary forms
use a divided power truncation. We work with the diagram maps before
deriving, so the change of scalar presentation is an identity on elements.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FullComparison

open CategoryTheory DerivedCategory DiagramRoof
open AlternatingRoof (retype)
open AmbientForms (restrict)

universe u
attribute [local instance] HasDerivedCategory.standard

variable {R S : Type u} [CommRing R] [CommRing S]
  {K J : Type (u+1)} [Category.{u} K] [Category.{u} J]
  {M X Y : K ⥤ CochainComplex (ModuleCat.{u} R) ℕ}
  {N U V : J ⥤ CochainComplex (ModuleCat.{u} S) ℕ}
  {σ τ : R →+* S} {w : J ⥤ K}

section

private theorem retype_square (e : σ = τ) (i : M ⟶ X) (j : N ⟶ U)
    (s : w ⋙ M ⟶ N ⋙ restrict σ) (t : w ⋙ X ⟶ U ⋙ restrict σ)
    (h : Functor.whiskerLeft w i ≫ t = s ≫ Functor.whiskerRight j (restrict σ)) :
    Functor.whiskerLeft w i ≫ retype e t = retype e s ≫ Functor.whiskerRight j (restrict τ) := by
  subst τ
  exact h

end

variable [EssentiallySmall.{u} K] [EssentiallySmall.{u} J]

/-- The isomorphism obtained from the two projections. -/
@[expose] def span (i : M ⟶ X) (j : M ⟶ Y)
    (hi : ∀ k, QuasiIso (i.app k)) (hj : ∀ k, QuasiIso (j.app k)) :
    sections (plus X) ≅ sections (plus Y) :=
  (iso i hi).symm ≪≫ iso j hj

/-- The specified derived arrows respect a span of objectwise quasi-isomorphisms. -/
theorem span_square (w : J ⥤ K) (σ : R →+* S)
    (i : M ⟶ X) (j : M ⟶ Y) (a : N ⟶ U) (b : N ⟶ V)
    (hi : ∀ k, QuasiIso (i.app k)) (hj : ∀ k, QuasiIso (j.app k))
    (ha : ∀ k, QuasiIso (a.app k)) (hb : ∀ k, QuasiIso (b.app k))
    (s : w ⋙ M ⟶ N ⋙ restrict σ) (t : w ⋙ X ⟶ U ⋙ restrict σ)
    (r : w ⋙ Y ⟶ V ⋙ restrict σ)
    (h : Functor.whiskerLeft w i ≫ t = s ≫ Functor.whiskerRight a (restrict σ))
    (k : Functor.whiskerLeft w j ≫ r = s ≫ Functor.whiskerRight b (restrict σ)) :
    (span i j hi hj).hom ≫ arrow w σ r = arrow w σ t ≫
      (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.map (span a b ha hb).hom :=
  paste (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus
    (iso i hi).symm (iso a ha).symm (iso j hj) (iso b hb)
    (DiagramRoof.reverse _ _ _ (iso_square w σ i a hi ha s t h))
    (iso_square w σ j b hj hb s r k)

/-- Apply the same span to an equal description of the scalar map. -/
theorem span_square_of_eq (w : J ⥤ K) (e : σ = τ)
    (i : M ⟶ X) (j : M ⟶ Y) (a : N ⟶ U) (b : N ⟶ V)
    (hi : ∀ k, QuasiIso (i.app k)) (hj : ∀ k, QuasiIso (j.app k))
    (ha : ∀ k, QuasiIso (a.app k)) (hb : ∀ k, QuasiIso (b.app k))
    (s : w ⋙ M ⟶ N ⋙ restrict σ) (t : w ⋙ X ⟶ U ⋙ restrict σ)
    (r : w ⋙ Y ⟶ V ⋙ restrict σ)
    (h : Functor.whiskerLeft w i ≫ t = s ≫ Functor.whiskerRight a (restrict σ))
    (k : Functor.whiskerLeft w j ≫ r = s ≫ Functor.whiskerRight b (restrict σ)) :
    (span i j hi hj).hom ≫ arrow w τ (retype e r) = arrow w τ (retype e t) ≫
      (ModuleCat.restrictScalars.{u} τ).mapDerivedCategoryPlus.map (span a b ha hb).hom :=
  span_square w τ i j a b hi hj ha hb (retype e s) (retype e t) (retype e r)
    (retype_square e i a s t h) (retype_square e j b s r k)

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
