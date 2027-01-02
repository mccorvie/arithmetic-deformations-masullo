module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorBase_Strict

/-!
# Changing the direction of the equivalence

Take an inverse in the homotopy category of the functor category, then choose an edge representing that inverse.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed

open SSet.HomotopyCategory

namespace Rigid

variable {K X : SSet.{u}} {B : Type u} [SmallCategory B]

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)

local notation "point(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

theorem reverse [Quasicategory X] {F G : K ⟶ X} (h : Equivalent X F G) :
    Equivalent X G F := by
  obtain ⟨e,he⟩ := h
  have := he.isIso_homotopyCategoryHomMk
  obtain ⟨d,hd⟩ := homMk_surjective (inv (homMk e))
  exact ⟨d,(Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).mpr
    (by rw [hd]; infer_instance)⟩

end Rigid

end Masullo.Complete.EInfinity.OperatorDescent
