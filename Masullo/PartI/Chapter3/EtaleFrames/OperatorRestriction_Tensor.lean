module

public import TauCeti.CategoryTheory.CategoryOfOperators.SymmetricMonoidal
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Ordered tensors in a full monoidal subcategory

Forgetting membership in the subcategory commutes with the ordered tensor, including the empty list.
-/

public section
noncomputable section

universe u v w w'

namespace Masullo.Complete.EInfinity.OperatorRestriction

open CategoryTheory MonoidalCategory TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {P : ObjectProperty C} [P.IsMonoidal] {I : Type w} {J : Type w'}

/-- The ordered tensor in the full subcategory compared with that of the underlying objects. -/
@[expose] def forgetTensor (X : I → P.FullSubcategory) :
    (l : List I) → (listTensor X l).obj ≅ listTensor (fun i => (X i).obj) l
  | [] => Iso.refl _
  | i :: l => whiskerLeftIso (X i).obj (forgetTensor X l)

theorem forgetTensor_nil (X : I → P.FullSubcategory) :
    (forgetTensor X []).hom = 𝟙 (𝟙_ C) := rfl

theorem forgetTensor_cons (X : I → P.FullSubcategory) (i : I) (l : List I) :
    (forgetTensor X (i :: l)).hom = (X i).obj ◁ (forgetTensor X l).hom := rfl

end Masullo.Complete.EInfinity.OperatorRestriction
