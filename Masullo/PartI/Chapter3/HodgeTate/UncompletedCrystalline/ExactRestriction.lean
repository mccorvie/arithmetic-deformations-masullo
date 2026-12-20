module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.ExactRestriction_Imports

/-! # Injective restriction via pseudofiltered colimits

We apply Stacks Tag 04B0 after lifting the universe of morphisms in
the indexing categories. This accommodates large sites with small homs.
-/

noncomputable section
namespace Masullo.Complete.UncompletedCrystalline.AffineRestriction

open CategoryTheory Limits Opposite
open _root_.Stacks.Sites.LocalizationShriek
variable {J A : Type 1} [Category.{0} J] [Category.{0} A] {R : Type} [CommRing R]
local notation "M" => (ModuleCat R : Type 2)

attribute [local instance] ModuleCat.hasLimitsOfSize

/-- Every span and every parallel pair admits a cocone. -/
public structure ExactIndex (C : Type 1) [Category.{0} C] : Prop where
  span : ∀ ⦃x y z : C⦄ (a : x ⟶ y) (b : x ⟶ z), ∃ (t : C) (c : y ⟶ t) (d : z ⟶ t),
    a ≫ c = b ≫ d
  par : ∀ ⦃x y : C⦄ (a b : x ⟶ y), ∃ (z : C) (c : y ⟶ z), a ≫ c = b ≫ c

private theorem exact_colimits (h : ExactIndex J) : HasExactColimitsOfShape J M := by
  have : AB5 M := ⟨fun D _ _ =>
    HasExactColimitsOfShape.domain_of_functor D (forget₂ M AddCommGrpCat.{1})⟩
  have : HasExactColimitsOfShape (ULiftHom.{1} J) M := by
    apply hasExactColimitsOfShape_of_isPseudofiltered
    · intro x y z a b
      obtain ⟨t,c,d,e⟩ := h.span a.down b.down
      exact ⟨ULiftHom.objUp t, ⟨c⟩, ⟨d⟩, congrArg ULift.up e⟩
    · intro x y a b
      obtain ⟨z,c,e⟩ := h.par a.down b.down
      exact ⟨ULiftHom.objUp z, ⟨c⟩, congrArg ULift.up e⟩
  exact HasExactColimitsOfShape.of_domain_equivalence M ULiftHom.equiv.symm

/-- Restricting an injective along a functor with exact pointwise left Kan extension. -/
public theorem restrict_injective (P : A ⥤ J) (h : ∀ j, ExactIndex (CostructuredArrow P j))
    (I : J ⥤ M) (hi : Injective I) : Injective (P ⋙ I) := by
  have (Q : A ⥤ M) : P.HasPointwiseLeftKanExtension Q := fun _ => inferInstance
  have : PreservesFiniteLimits (P.lan : (A ⥤ M) ⥤ (J ⥤ M)) := by
    apply preservesFiniteLimits_of_evaluation
    intro b
    have : HasExactColimitsOfShape (CostructuredArrow P b) M := exact_colimits (h b)
    have : PreservesFiniteLimits (colim (J := CostructuredArrow P b) (C := M)) :=
      HasExactColimitsOfShape.preservesFiniteLimits
    exact preservesFiniteLimits_of_natIso (lanCompEvaluationIsoColim (E := M) P b).symm
  exact (P.lanAdjunction M).map_injective I hi

end Masullo.Complete.UncompletedCrystalline.AffineRestriction
