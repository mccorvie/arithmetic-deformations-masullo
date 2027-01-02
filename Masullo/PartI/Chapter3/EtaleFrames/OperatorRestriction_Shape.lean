module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRestriction_Permutation
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRestriction_Grouping

/-!
# Restricting operations to a full subcategory

An operation whose inputs and outputs belong to a full symmetric monoidal subcategory is already an operation there.
-/

public section
noncomputable section

universe u v w w'

namespace Masullo.Complete.EInfinity.OperatorRestriction

open CategoryTheory MonoidalCategory TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {P : ObjectProperty C} [P.IsMonoidal] {I : Type w} {J : Type w'}

open CategoryOfOperators

variable [SymmetricCategory C]

variable {X Y Z : CategoryOfOperators.{w} P.FullSubcategory}

/-- The underlying tuple in the ambient category. -/
@[expose] def underlying (X : CategoryOfOperators.{w} P.FullSubcategory) :
    CategoryOfOperators.{w} C :=
  ⟨X.base,fun i => (X.obj i).obj⟩

/-- Restrict a map of operator tuples, retaining its underlying pointed function. -/
@[expose] def restrict (X Y : CategoryOfOperators.{w} P.FullSubcategory)
    (f : underlying X ⟶ underlying Y) : X ⟶ Y :=
  ⟨f.base,fun j => ObjectProperty.homMk
    ((forgetTensor X.obj (f.base.fiber j)).hom ≫ f.app j)⟩

theorem restrict_app (f : underlying X ⟶ underlying Y) (j : Fin Y.base.len) :
    ((restrict X Y f).app j).hom =
      (forgetTensor X.obj (f.base.fiber j)).hom ≫ f.app j := rfl

theorem restrict_base (f : underlying X ⟶ underlying Y) :
    (restrict X Y f).base = f.base := rfl

end Masullo.Complete.EInfinity.OperatorRestriction
