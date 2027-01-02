module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalProduct_Strict

/-!
# Transport of the prescribed operations

Paper: Complete I.3.5.5.1, pp. 107–108. Changing the presentation of a lifted edge changes its image in the homotopy category by exactly the two endpoint identifications.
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


variable {Z : SSet.{1}}
local notation "H" w:max => hm (ℒ w)

theorem change_target {x y z : X _⦋0⦌} (h : y = z) (a : Edge x y) (b : Edge x z)
    (q : a.edge = b.edge) : homMk a ≫ eqToHom (congrArg HomotopyCategory.mk h) = homMk b := by
  subst z
  rw [Edge.ext q, eqToHom_refl, Category.comp_id]

theorem pre_eqToHom (r : K ⟶ X) {F G : X ⟶ Y} (h : F = G) :
    preArrow r (eqToHom (congrArg (fun f => H f) h)) =
      eqToHom (congrArg (fun f => H (r ≫ f)) h) := by
  subst G
  exact preArrow_id r F

theorem post_eqToHom (r : X ⟶ Y) {F G : K ⟶ X} (h : F = G) :
    postArrow r (eqToHom (congrArg (fun f => H f) h)) =
      eqToHom (congrArg (fun f => H (f ≫ r)) h) := by
  subst G
  exact postArrow_id r F

theorem pre_change (r : K ⟶ X) {F G F' G' : X ⟶ Y} (h : F = F') (k : G = G')
    (a : H F' ⟶ H G') :
    preArrow r (eqToHom (congrArg (fun f => H f) h) ≫ a ≫
      eqToHom (congrArg (fun f => H f) k.symm)) =
    eqToHom (congrArg (fun f => H (r ≫ f)) h) ≫ preArrow r a ≫
      eqToHom (congrArg (fun f => H (r ≫ f)) k.symm) := by
  subst F' G'
  exact (preArrow_comp _ _ _).trans (congrArg₂ CategoryStruct.comp (preArrow_id _ _)
    ((preArrow_comp _ _ _).trans (congrArg (preArrow r a ≫ ·) (preArrow_id _ _))))

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
