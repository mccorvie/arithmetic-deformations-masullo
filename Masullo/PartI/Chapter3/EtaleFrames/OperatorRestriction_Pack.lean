module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRestriction_Functor

/-!
# Full subcategories and the operator construction

The identification of operator tuples with entries in a full monoidal subcategory is a functor over the pointed arity category.
-/

public section
noncomputable section

universe u v w w'

namespace Masullo.Complete.EInfinity.OperatorRestriction

open CategoryTheory MonoidalCategory TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {P : ObjectProperty C} [P.IsMonoidal] {I : Type w} {J : Type w'}

open CategoryOfOperators

variable [SymmetricCategory C] (P : ObjectProperty C) [P.IsMonoidal]

/-- Tuples whose entries all belong to the full subcategory. -/
@[expose] def entries : ObjectProperty (CategoryOfOperators.{w} C) :=
  fun X => ∀ j, P (X.obj j)

/-- Retain the subcategory membership at every entry. -/
@[expose] def pack (X : (entries.{u,v,w} P).FullSubcategory) :
    CategoryOfOperators.{w} P.FullSubcategory :=
  ⟨X.obj.base,fun j => ⟨X.obj.obj j,X.property j⟩⟩

/-- Regard a tuple of objects satisfying the property as a tuple in the subcategory. -/
@[expose] def packFunctor :
    (entries.{u,v,w} P).FullSubcategory ⥤ CategoryOfOperators.{w} P.FullSubcategory where
  obj := pack P
  map {X Y} f := restrict (pack P X) (pack P Y) f.hom
  map_id X := restrict_id (pack P X)
  map_comp {X Y Z} f g := restrict_comp (X := pack P X) (Y := pack P Y)
    (Z := pack P Z) f.hom g.hom

theorem pack_over :
    packFunctor P ⋙ toFinPointed.{w} P.FullSubcategory =
      (entries P).ι ⋙ toFinPointed.{w} C := rfl

end Masullo.Complete.EInfinity.OperatorRestriction
