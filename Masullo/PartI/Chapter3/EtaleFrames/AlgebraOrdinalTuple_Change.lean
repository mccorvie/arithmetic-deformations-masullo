module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalOperation_Diagram

/-!
# Prescribing restrictions along maps

Paper: Complete I.3.5.5.1, pp. 107–108. Formulate extension of isomorphisms using the actual endpoints of composed diagrams.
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
local notation "H" U:max => hm (ℒ U)

theorem lift_moved [X.Quasicategory] (u : X ⟶ Y) {x y : X _⦋0⦌} {a b : Y _⦋0⦌}
    (ha : u.app _ x = a) (hb : u.app _ y = b)
    (lift : ∀ i : (mapHomotopyCategory u).obj (hm x) ≅ (mapHomotopyCategory u).obj (hm y),
      ∃ j : hm x ≅ hm y, (mapHomotopyCategory u).map j.hom = i.hom)
    (e : hm a ≅ hm b) :
    ∃ j : hm x ≅ hm y, moveArrow u ha hb j.hom = e.hom := by
  subst a b
  obtain ⟨j,hj⟩ := lift e
  refine ⟨j, Eq.trans ?_ hj⟩
  generalize j.hom = f
  obtain ⟨d, rfl⟩ := homMk_surjective f
  rw [moveArrow_edge u _ _ d (d.map u) rfl, mapHomotopyCategory_map_homMk]

@[expose] def postIso (g : X ⟶ Y) {F G : K ⟶ X} (i : H F ≅ H G) :
    H (F ≫ g) ≅ H (G ≫ g) where
  hom := postArrow g i.hom
  inv := postArrow g i.inv
  hom_inv_id := by rw [← postArrow_comp, i.hom_inv_id, postArrow_id]
  inv_hom_id := by rw [← postArrow_comp, i.inv_hom_id, postArrow_id]

@[expose] def preIso (g : K ⟶ X) {F G : X ⟶ Y} (i : H F ≅ H G) :
    H (g ≫ F) ≅ H (g ≫ G) where
  hom := preArrow g i.hom
  inv := preArrow g i.inv
  hom_inv_id := by rw [← preArrow_comp, i.hom_inv_id, preArrow_id]
  inv_hom_id := by rw [← preArrow_comp, i.inv_hom_id, preArrow_id]

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
