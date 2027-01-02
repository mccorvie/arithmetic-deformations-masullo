module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorChoice_Inverts

/-!
# Relative descent from the subcategory of good objects

For every resolution the resulting functor compares to the value on its source. The equivalence and its verticality hold in all simplicial degrees.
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


local notation "point(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

/-- The relative extension theorem for a class of functorially resolvable objects. -/
theorem extend (h : Weak P W) (s : ∀ m : ℕ, Steps (J := Strings P m) P G W)
    {X : SSet.{u}} [Quasicategory X] (q : X ⟶ nerve D) [CategoricalFibration q]
    (F : nerve G.FullSubcategory ⟶ X)
    (hF : F ≫ q = nerveMap (G.ι ⋙ P)) (hW : Inverts G W F) :
    ∃ H : nerve C ⟶ X, H ≫ q = nerveMap P ∧
      ∃ d : Edge point(nerveMap (goodSource G W) ≫ F) point(nerveMap (projection G W) ≫ H),
        d.IsEquivalence ∧ ((ihom (nerve (Choice G W))).map q).app _ d.edge =
          (Edge.id point(nerveMap (projection G W) ≫ nerveMap P)).edge :=
  Rigid.descend_over (projection G W) q (nerveMap P) _ (over P G W q F h hF)
    (inverts_choice P G W F h hW) (contractions P h s)

end Series

end Masullo.Complete.EInfinity.OperatorDescent
