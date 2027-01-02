module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLax_Family

/-!
# Transformations on simultaneous operations

A monoidal transformation acts on every position, over the identity of the arity.
-/

public section
noncomputable section

universe u v u' v' w w'

namespace Masullo.Complete.EInfinity.OperatorLax

open CategoryTheory MonoidalCategory TauCeti Functor.LaxMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  {I : Type w} {J : Type w'}

variable [SymmetricCategory C] [SymmetricCategory D]
  {F G : C ⥤ D} [F.LaxBraided] [G.LaxBraided] (τ : F ⟶ G) [NatTrans.IsMonoidal τ]
open CategoryOfOperators
variable {X Y Z : CategoryOfOperators.{w} C}

/-- Component of a monoidal transformation on a tuple of objects. -/
@[expose] def entry (X : CategoryOfOperators.{w} C) : tuple F X ⟶ tuple G X :=
  (ι D X.base).map (show (fun i => F.obj (X.obj i)) ⟶ (fun i => G.obj (X.obj i))
    from fun i => τ.app (X.obj i))

theorem entry_natural (f : X ⟶ Y) :
    send F f ≫ entry τ Y = entry τ X ≫ send G f := by
  let h : tuple F X ⟶ tuple G Y :=
    ⟨f.base,fun j => (send F f).app j ≫ τ.app (Y.obj j)⟩
  trans h
  · refine CategoryOfOperators.hom_ext (Category.comp_id f.base) fun j => ?_
    dsimp only [entry,ι]
    erw [comp_ofFamily_app]
    rfl
  · symm
    refine CategoryOfOperators.hom_ext (Category.id_comp f.base) fun j => ?_
    dsimp only [entry,ι]
    erw [ofFamily_comp_app]
    exact congrArg ((listTensorPermIso (tuple F X).obj
      (.of_eq (congrArg (FinPointed.Hom.fiber · j) (Category.id_comp f.base)))).hom ≫ ·)
      (operation_natural τ X.obj (f.base.fiber j) (f.app j)).symm

/-- The transformation assembled over the entire category of operators. -/
@[expose] def transform : operators.{u,v,u',v',w} F ⟶ operators G where
  app := entry τ
  naturality _ _ f := entry_natural τ f

end Masullo.Complete.EInfinity.OperatorLax
