module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRestriction_Compose

/-!
# Restriction of a vertical family

The action on maps over an identity is given by applying fullness separately at each entry.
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

theorem restrict_family {m : FinPointed.{w}} {A B : Fin m.len → P.FullSubcategory}
    (f : (fun i => (A i).obj) ⟶ (fun i => (B i).obj)) :
    restrict ((ι P.FullSubcategory m).obj A) ((ι P.FullSubcategory m).obj B)
        ((ι C m).map f) =
      (ι P.FullSubcategory m).map (fun i => ObjectProperty.homMk (f i) : A ⟶ B) := by
  refine CategoryOfOperators.hom_ext rfl fun j => ?_
  erw [listTensorPermIso_self,Iso.refl_hom,Category.id_comp]
  apply ObjectProperty.hom_ext P
  let U := (ι P.FullSubcategory m).obj A
  have h := CategoryOfOperators.congr_app (restrict_id U) j
  erw [listTensorPermIso_self,Iso.refl_hom,Category.id_comp] at h
  have e := congrArg InducedCategory.Hom.hom h
  rw [restrict_app] at e
  erw [restrict_app (X := U) (Y := (ι P.FullSubcategory m).obj B) ((ι C m).map f) j]
  exact (Category.assoc (forgetTensor A (FinPointed.Hom.fiber (𝟙 m) j)).hom
    (CategoryOfOperators.Hom.app (𝟙 (underlying U)) j) (f j)).symm.trans (congrArg (· ≫ f j) e)

end Masullo.Complete.EInfinity.OperatorRestriction
