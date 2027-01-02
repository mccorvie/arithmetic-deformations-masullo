module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUnion_Rows

/-!
# The two inclusions of strings

Each inclusion is a vertical transformation, hence a morphism in the category of lifts.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent.Union

open CategoryTheory ComposableArrows

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)

variable (s : Addition P)

variable {n : ℕ} {x y x' y' : Strings P n}

/-- The string from the objectwise sum of the two diagrams. -/
@[expose] def pairString (x y : Strings P n) (e : x.seq ⋙ P = y.seq ⋙ P) : Strings P n :=
  ⟨together P s e⟩

/-- Include the first string. -/
@[expose] def inl (x y : Strings P n) (e : x.seq ⋙ P = y.seq ⋙ P) :
    x ⟶ pairString P s x y e where
  map := {
    app i := (s.pair (CategoryTheory.Functor.congr_obj e i)).l
    naturality i j a := (combine_l P s _ _ _ _ (same_map P e a)).symm }
  over i := (s.pair (CategoryTheory.Functor.congr_obj e i)).left

/-- Include the second string. -/
@[expose] def inr (x y : Strings P n) (e : x.seq ⋙ P = y.seq ⋙ P) :
    y ⟶ pairString P s x y e where
  map := {
    app i := (s.pair (CategoryTheory.Functor.congr_obj e i)).r
    naturality i j a := (combine_r P s _ _ _ _ (same_map P e a)).symm }
  over i := (s.pair (CategoryTheory.Functor.congr_obj e i)).right

theorem joint (e : x.seq ⋙ P = y.seq ⋙ P) {z : Strings P n}
    (a b : pairString P s x y e ⟶ z) (l : inl P s x y e ≫ a = inl P s x y e ≫ b)
    (r : inr P s x y e ≫ a = inr P s x y e ≫ b) : a = b := by
  apply Strings.Hom.ext
  refine NatTrans.ext (funext fun j => ?_)
  exact (s.pair (CategoryTheory.Functor.congr_obj e j)).joint _ _
    (congrArg (fun u : x ⟶ z => u.map.app j) l)
    (congrArg (fun u : y ⟶ z => u.map.app j) r)

end Masullo.Complete.EInfinity.OperatorDescent.Union
