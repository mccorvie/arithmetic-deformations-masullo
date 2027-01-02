module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorChoice_Principle

/-!
# The comparison diagram inverts vertical morphisms

Quasi-isomorphisms between resolutions are detected on the good subcategory.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open ComposableArrows

namespace Series

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D) (G : ObjectProperty C) (W : MorphismProperty C)

variable {J : Type u} [SmallCategory J] {n : ℕ}


variable {X : SSet.{u}} (F : nerve G.FullSubcategory ⟶ X)

/-- Invert the class W on good objects before descent. -/
@[expose] def Inverts : Prop :=
  ∀ ⦃x y : G.FullSubcategory⦄ (f : x ⟶ y), W (G.ι.map f) →
    ((nerve.edgeMk f).map F).IsEquivalence

theorem inverts_choice (h : Weak P W) (hW : Inverts G W F) :
    Strings.Inverts (projection G W) (nerveMap (goodSource G W) ≫ F) := by
  intro x y a ha
  apply (Edge.isEquivalence_iff_of_edge_eq (e' :=
    (nerve.edgeMk ((goodSource G W).map a)).map F) ?_).mpr
  · exact hW _ (weak_of_over P G W h a ha)
  · exact congrArg (fun t => F.app (.op ⦋1⦌) t) (nerveMap_app_mk₁ (goodSource G W) a)

end Series

end Masullo.Complete.EInfinity.OperatorDescent
