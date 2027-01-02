module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalResolved_Criterion

/-!
# Identifications under restriction to constants

Paper: Complete I.3.5.5.1, pp. 107–108. The restriction of the marking and its presentation by conjugation in the homotopy category.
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


local notation "H" w:max => hm (ℒ w)
variable {x y z w : X _⦋0⦌}

theorem change_source (h : y = x) (a : Edge x z) (b : Edge y z)
    (q : a.edge = b.edge) : eqToHom (congrArg HomotopyCategory.mk h) ≫ homMk a = homMk b := by
  subst y
  rw [Edge.ext q, eqToHom_refl, Category.id_comp]

theorem change_both (h : w = x) (k : y = z) (a : Edge x y) (b : Edge w z)
    (q : a.edge = b.edge) :
    eqToHom (congrArg HomotopyCategory.mk h) ≫ homMk a ≫
      eqToHom (congrArg HomotopyCategory.mk k) = homMk b := by
  subst w z
  rw [Edge.ext q, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Transport from the evaluation of the internal hom to the vertex for the composite. -/
@[expose] def prePoint (r : K ⟶ X) (f : X ⟶ Y) :
    hm (((pre r).app Y).app _ (ℒ f)) ≅ H (r ≫ f) :=
  eqToIso (congrArg HomotopyCategory.mk (pre_app_app_ihomObj₀Equiv_symm r f))

private theorem move_formula [X.Quasicategory] (r : X ⟶ Y) {x y : X _⦋0⦌} {s t : Y _⦋0⦌}
    (h : r.app _ x = s) (k : r.app _ y = t) (a : hm x ⟶ hm y) :
    moveArrow r h k a = eqToHom (congrArg HomotopyCategory.mk h.symm) ≫
      (mapHomotopyCategory r).map a ≫ eqToHom (congrArg HomotopyCategory.mk k) := by
  obtain ⟨d, rfl⟩ := homMk_surjective a
  let b := (d.map r).ofEq h k
  erw [moveArrow_edge r h k d b rfl, mapHomotopyCategory_map_homMk]
  exact (change_both h.symm k (d.map r) b rfl).symm

theorem move_eq [X.Quasicategory] (r : X ⟶ Y) {x y : X _⦋0⦌} {s t : Y _⦋0⦌}
    (h : r.app _ x = s) (k : r.app _ y = t) (a : hm x ⟶ hm y)
    (b : hm (r.app _ x) ⟶ hm (r.app _ y)) (e : (mapHomotopyCategory r).map a = b) :
    moveArrow r h k a = eqToHom (congrArg HomotopyCategory.mk h.symm) ≫
      b ≫ eqToHom (congrArg HomotopyCategory.mk k) :=
  (move_formula r h k a).trans (congrArg (fun c => eqToHom _ ≫ c ≫ eqToHom _) e)

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
