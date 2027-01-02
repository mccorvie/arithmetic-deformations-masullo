module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorChoice_Contraction

/-!
# The two arity maps coincide

The projection of every augmentation is an identity. The two sides therefore agree as functors to the base category.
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


/-- The resolved source as an object of the good subcategory. -/
@[expose] def goodSource : Choice G W ⥤ G.FullSubcategory :=
  G.lift (source G W) (fun x => x.good)

theorem sides (h : Weak P W) : goodSource G W ⋙ G.ι ⋙ P = projection G W ⋙ P := by
  have hv (x : Choice G W) := h.vertical x.weak
  choose e he using hv
  refine CategoryTheory.Functor.ext (fun x => e x) ?_
  intro x y f
  change P.map f.left = eqToHom (e x) ≫ P.map f.right ≫ eqToHom (e y).symm
  have ha := congrArg P.map f.comm
  rw [P.map_comp,P.map_comp,he,he] at ha
  rw [← Category.assoc,← ha,Category.assoc,eqToHom_trans,eqToHom_refl,Category.comp_id]

theorem over {X : SSet.{u}} (q : X ⟶ nerve D) (F : nerve G.FullSubcategory ⟶ X)
    (h : Weak P W) (hF : F ≫ q = nerveMap (G.ι ⋙ P)) :
    (nerveMap (goodSource G W) ≫ F) ≫ q = nerveMap (projection G W) ≫ nerveMap P := by
  rw [Category.assoc,hF]
  exact congrArg nerveMap (sides P G W h)

end Series

end Masullo.Complete.EInfinity.OperatorDescent
