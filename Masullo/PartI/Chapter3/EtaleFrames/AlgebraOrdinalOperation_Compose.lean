module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalOperation_Interchange

/-!
# Composition of simplicial families

Paper: Complete I.3.5.5.1, pp. 107–108. Compute the restriction of internal composition to a fixed precomposition or postcomposition functor.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

local notation "hm" x:max => HomotopyCategory.mk x
local notation "ℒ" U:max => Equiv.symm (ihomObj₀Equiv _ _) U


lemma into_unit (K : SSet.{1}) (f : X ⟶ Y) :
    toUnit K ≫ curry' f = SSet.const (ℒ f) := by
  rw [ihomObj₀Equiv_symm_eq_unitHomEquiv, ← comp_const (toUnit K),
    ← unitHomEquiv_symm_apply, Equiv.symm_apply_apply]

lemma internal_pre (f : K ⟶ X) (Y : SSet.{1}) :
    lift (SSet.const (ℒ f)) (𝟙 ((ihom X).obj Y)) ≫ MonoidalClosed.comp K X Y =
      (pre f).app Y := by
  rw [← into_unit, ← lift_whiskerRight_assoc, curry'_whiskerRight_comp]
  simp

lemma internal_post (K : SSet.{1}) (g : X ⟶ Y) :
    lift (𝟙 ((ihom K).obj X)) (SSet.const (ℒ g)) ≫ MonoidalClosed.comp K X Y =
      (ihom K).map g := by
  rw [← into_unit, ← lift_whiskerLeft_assoc, whiskerLeft_curry'_comp]
  simp

lemma internal_pre_edge (f : K ⟶ X) (e : ((ihom X).obj Y) _⦋1⦌) :
    ((pre f).app Y).app _ e =
      (MonoidalClosed.comp K X Y).app _ ((Edge.id (ℒ f)).edge, e) := by
  rw [← internal_pre, NatTrans.comp_app_apply]
  exact congrArg ((MonoidalClosed.comp K X Y).app _)
    (Prod.ext (const_app_one (ℒ f) e) rfl)

lemma internal_post_edge (g : X ⟶ Y) (e : ((ihom K).obj X) _⦋1⦌) :
    ((ihom K).map g).app _ e =
      (MonoidalClosed.comp K X Y).app _ (e, (Edge.id (ℒ g)).edge) := by
  rw [← internal_post, NatTrans.comp_app_apply]
  exact congrArg ((MonoidalClosed.comp K X Y).app _)
    (Prod.ext rfl (const_app_one (ℒ g) e))

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
