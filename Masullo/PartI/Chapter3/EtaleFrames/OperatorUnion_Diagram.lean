module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUnion_Comparison

/-!
# Restrictions of the comparison on strings

Each of the original maps is recovered by passing to its summand.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent.Union

open CategoryTheory ComposableArrows

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)

variable (s : Addition P)

variable {n : ℕ} {x y x' y' : Strings P n}

theorem pairMap_l
    (e : x.seq ⋙ P = y.seq ⋙ P) (e' : x'.seq ⋙ P = y'.seq ⋙ P)
    (f : x ⟶ x') (g : y ⟶ y') :
    inl P s x y e ≫ pairMap P s e e' f g = f ≫ inl P s x' y' e' := by
  apply Strings.Hom.ext
  refine NatTrans.ext (funext fun j => ?_)
  exact combine_l P s (CategoryTheory.Functor.congr_obj e j)
    (CategoryTheory.Functor.congr_obj e' j) _ _ (align P (CategoryTheory.Functor.congr_obj e j)
      (CategoryTheory.Functor.congr_obj e' j) (f.over j) (g.over j))

theorem pairMap_r
    (e : x.seq ⋙ P = y.seq ⋙ P) (e' : x'.seq ⋙ P = y'.seq ⋙ P)
    (f : x ⟶ x') (g : y ⟶ y') :
    inr P s x y e ≫ pairMap P s e e' f g = g ≫ inr P s x' y' e' := by
  apply Strings.Hom.ext
  refine NatTrans.ext (funext fun j => ?_)
  exact combine_r P s (CategoryTheory.Functor.congr_obj e j)
    (CategoryTheory.Functor.congr_obj e' j) _ _ (align P (CategoryTheory.Functor.congr_obj e j)
      (CategoryTheory.Functor.congr_obj e' j) (f.over j) (g.over j))

end Masullo.Complete.EInfinity.OperatorDescent.Union
