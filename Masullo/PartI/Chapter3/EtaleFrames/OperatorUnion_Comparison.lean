module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUnion_Vertical

/-!
# A pair of maps between lifts

Combining the two maps gives a map of strings. The left inclusion detects verticality.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent.Union

open CategoryTheory ComposableArrows

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)

variable (s : Addition P)

variable {n : ℕ} {x y x' y' : Strings P n}

theorem combine_over {a b a' b' : C} (e : P.obj a = P.obj b)
    (e' : P.obj a' = P.obj b') (f : a ⟶ a') (g : b ⟶ b') (hf : OverId P f)
    (hg : OverId P g) :
    OverId P (combine P s e e' f g (align P e e' hf hg)) := by
  apply over_cancel P (s.pair e).left
  rw [combine_l]
  exact overId_comp P hf (s.pair e').left

/-- On vertical transformations, combine their components. -/
@[expose] def pairMap
    (e : x.seq ⋙ P = y.seq ⋙ P) (e' : x'.seq ⋙ P = y'.seq ⋙ P)
    (f : x ⟶ x') (g : y ⟶ y') :
    pairString P s x y e ⟶ pairString P s x' y' e' where
  map := {
    app i := combine P s (CategoryTheory.Functor.congr_obj e i)
      (CategoryTheory.Functor.congr_obj e' i) (f.map.app i) (g.map.app i)
      (align P (CategoryTheory.Functor.congr_obj e i) (CategoryTheory.Functor.congr_obj e' i)
        (f.over i) (g.over i))
    naturality i j a := by
      apply (s.pair (CategoryTheory.Functor.congr_obj e i)).joint
      · dsimp only [pairString,together]
        rw [← Category.assoc,combine_l,Category.assoc,combine_l,
          ← Category.assoc,← Category.assoc,combine_l,Category.assoc,Category.assoc,combine_l,
          ← Category.assoc,← Category.assoc,f.map.naturality]
      · dsimp only [pairString,together]
        rw [← Category.assoc,combine_r,Category.assoc,combine_r,
          ← Category.assoc,← Category.assoc,combine_r,Category.assoc,Category.assoc,combine_r,
          ← Category.assoc,← Category.assoc,g.map.naturality] }
  over i := combine_over P s (CategoryTheory.Functor.congr_obj e i)
    (CategoryTheory.Functor.congr_obj e' i) _ _ (f.over i) (g.over i)

end Masullo.Complete.EInfinity.OperatorDescent.Union
