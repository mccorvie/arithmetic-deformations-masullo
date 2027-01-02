module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSections_Rows
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSections_Completion

/-!
# Enlargement on the completed mixed totalization
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.Sections

open AlgebraicGeometry CategoryTheory Limits
open Masullo.PartII.Chapter2 (Chart chartScalars)
open scoped Simplicial

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y}
  {M L T : MixedChart g f}

open Masullo.PartII.Chapter2 (derivedBaseChange)
open ADIV
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

variable [Smooth g] [Smooth f] (N : AllOrders.Normalized G) (k : AllOrders.Choice)
    (M : MixedChart g f) (a : SimplexCategory)

/-- The actual map of A-complexes induced by the inclusion of the original labels. -/
@[expose] def mixedMap :=
  (ModuleCat.restrictScalars.{u} (algebraMap A (baseRing N k M.base a))).mapDerivedCategory.map
    (DerivedCategory.Q.map ((relativeTotalization f N k M.base a).obj.asFunctor.map (addLabels M)))

/-- Paper: Complete II.3.5.2.3, p. 191. Reduction of the enlargement is an isomorphism. -/
theorem mixed_reduced (hG : G.IsICrystalline) :
    IsIso ((derivedBaseChange (Ideal.Quotient.mk G.I)).map (mixedMap N k M a)) := by
  have h := special_add M a
  have e := chartComparison_naturality f N k a (addLabels M)
  have h₁ := chartComparison_isIso f N k a M.fibre hG
  have h₂ := chartComparison_isIso f N k a (enlarged M).fibre hG
  have h₃ := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr h
  apply (isIso_comp_right_iff _ (chartComparison f N k a (enlarged M).fibre)).mp
  erw [e]
  exact IsIso.comp_isIso' h₁ (Functor.map_isIso
    (ModuleCat.restrictScalars.{u} (specialScalars f M.base a)).mapDerivedCategory
    (DerivedCategory.Q.map ((specialTotalization f M.base a).obj.asFunctor.map (addLabels M))))

/-- Paper: Complete II.3.5.2.3, p. 191. Completing the mixed b-totalization
turns the map adjoining all pullbacks of the base labels into an isomorphism. -/
theorem mixed_complete (hG : G.IsICrystalline) :
    IsIso ((completionFunctor G.I G.locallyPrincipal.fg).map (mixedMap N k M a)) :=
  complete_iso N _ (mixed_reduced N k M a hG)

end Masullo.PartII.Chapter3.EtaleMixed.Sections
