module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUnion_Pair

/-!
# A simultaneous map of pairs

The action on pairs has the prescribed restriction to the two summands.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent.Union

open CategoryTheory ComposableArrows

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)

variable (s : Addition P)

variable {x y x' y' : C}

/-- Combine a pair of arrows over the same base arrow. -/
@[expose] def combine (e : P.obj x = P.obj y) (e' : P.obj x' = P.obj y')
    (f : x ⟶ x') (g : y ⟶ y') (h : P.map f = eqToHom e ≫ P.map g ≫ eqToHom e'.symm) :
    (s.pair e).obj ⟶ (s.pair e').obj :=
  (s.lift e e' f g h).choose

theorem combine_l (e : P.obj x = P.obj y) (e' : P.obj x' = P.obj y')
    (f : x ⟶ x') (g : y ⟶ y') (h : P.map f = eqToHom e ≫ P.map g ≫ eqToHom e'.symm) :
    (s.pair e).l ≫ combine P s e e' f g h = f ≫ (s.pair e').l :=
  (s.lift e e' f g h).choose_spec.1

theorem combine_r (e : P.obj x = P.obj y) (e' : P.obj x' = P.obj y')
    (f : x ⟶ x') (g : y ⟶ y') (h : P.map f = eqToHom e ≫ P.map g ≫ eqToHom e'.symm) :
    (s.pair e).r ≫ combine P s e e' f g h = g ≫ (s.pair e').r :=
  (s.lift e e' f g h).choose_spec.2

end Masullo.Complete.EInfinity.OperatorDescent.Union
