module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRealization_Vertical
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRealization_Family

/-!
# The positive diagram inverts choices of labels

Changes of labels over fixed arity become equivalences after localization.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.OperatorRealization

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open Masullo.ADII.Higher OperatorLevels OperatorLabels OperatorDescent
open OperatorTuples SSet
open scoped Simplicial CategoryTheory.Prod
attribute [local instance] CochainComplex.symmetricCategory
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}}

theorem weak_fixed (A : ChainAlgebra R) {X Y : positive.FullSubcategory} (f : X ⟶ Y)
    (h : OverId OperatorLabels.arity f) : weak R ((family R).map (𝟙 A ×ₘ f)) := by
  rw [family_fixed]
  apply vertical_weak
  · exact h
  · exact send_inert A f.hom X.property (vertical_inert f h)

theorem weak_vertical {X Y : ChainAlgebra R × positive.FullSubcategory}
    (g : X ⟶ Y) (h : OverId (forget R) g) : weak R ((family R).map g) := by
  rcases X with ⟨A,X⟩
  rcases Y with ⟨B,Y⟩
  obtain ⟨e,he⟩ := h
  have t : A = B := congrArg Prod.fst e
  subst B
  have a : g.1 = 𝟙 A := by
    change ((forget R).map g).1 = _
    rw [he, eqToHom_fst]
    rfl
  have b : OverId OperatorLabels.arity g.2 := by
    refine ⟨congrArg Prod.snd e, ?_⟩
    change ((forget R).map g).2 = _
    rw [he, eqToHom_snd]
    rfl
  have eg : g = 𝟙 A ×ₘ g.2 := CategoryTheory.Prod.hom_ext a rfl
  rw [eg]
  exact weak_fixed A g.2 b

end Masullo.Complete.EInfinity.OperatorRealization
