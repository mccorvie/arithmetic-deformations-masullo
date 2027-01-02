module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraTaylor_Quotient
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Cones
public import Mathlib.Order.Category.Preord

/-!
# The tower of cosimplicial power quotients

Paper: Complete Theorem I.3.2.1.4, p. 85. This tower is strict in all
directions, including for natural transformations of input diagrams.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.PrincipalTower

open CategoryTheory Limits Opposite
variable {R : Type} [CommRing R] (t : R)
local notation "Alg" => (CommAlgCat R : Type 1)
local notation "Nerve" => SimplexCategory ⥤ Alg

/-- Reduction modulo a specified power, throughout the nerve. -/
@[expose] def level (X : Nerve) (n : ℕ) : Nerve where
  obj a := quotient t n (X.obj a)
  map u := change t le_rfl (X.map u)
  map_id a := by rw [X.map_id, change_id]
  map_comp u v := by rw [X.map_comp, change_comp]

/-- The inverse system of algebras. The term at zero is retained. -/
@[expose] def tower (X : Nerve) : ℕᵒᵖ ⥤ (Nerve) where
  obj n := level t X n.unop
  map {n m} u :=
    { app := fun a => change t (leOfHom u.unop) (𝟙 (X.obj a))
      naturality := by
        intro a b θ
        change change t le_rfl (X.map θ) ≫ change t (leOfHom u.unop) (𝟙 _) =
          change t (leOfHom u.unop) (𝟙 _) ≫ change t le_rfl (X.map θ)
        rw [change_comp, change_comp, Category.comp_id, Category.id_comp] }
  map_id n := NatTrans.ext (funext fun a => change_id t n.unop (X.obj a))
  map_comp {n m r} u v := by
    refine NatTrans.ext (funext fun a => ?_)
    exact ((change_comp t (leOfHom u.unop) (leOfHom v.unop) (𝟙 (X.obj a)) (𝟙 _)).trans
      (congrArg (change t _) (Category.id_comp _))).symm

/-- All the quotient maps out of the same algebra. -/
@[expose] def reductions (X : Nerve) : Cone (tower t X) where
  pt := X
  π :=
    { app := fun n => { app := fun a => project t n.unop (X.obj a)
                        naturality := fun _ _ θ => (project_change t le_rfl (X.map θ)).symm }
      naturality := by
        intro n m u
        rw [CategoryTheory.Functor.const_obj_map]
        erw [Category.id_comp] }

variable {X Y : SimplexCategory ⥤ CommAlgCat.{0} R}

/-- Functoriality in the original algebra, simultaneous for all powers. -/
@[expose] def changeTower (g : X ⟶ Y) : tower t X ⟶ tower t Y where
  app n :=
    { app := fun a => change t le_rfl (g.app a)
      naturality := by
        intro a b θ
        change change t le_rfl (X.map θ) ≫ change t (le_refl n.unop) (g.app b) =
          change t (le_refl n.unop) (g.app a) ≫ change t le_rfl (Y.map θ)
        rw [change_comp, change_comp, g.naturality] }
  naturality := by
    intro n m u
    refine NatTrans.ext (funext fun a => ?_)
    change change t (leOfHom u.unop) (𝟙 (X.obj a)) ≫ change t le_rfl (g.app a) =
      change t le_rfl (g.app a) ≫ change t (leOfHom u.unop) (𝟙 (Y.obj a))
    rw [change_comp, change_comp, Category.id_comp, Category.comp_id]

theorem reductions_natural (g : X ⟶ Y) (n : ℕᵒᵖ) :
    (reductions t X).π.app n ≫ (changeTower t g).app n =
      g ≫ (reductions t Y).π.app n :=
  NatTrans.ext (funext fun a => project_change t (le_refl n.unop) (g.app a))

end Masullo.Complete.EInfinity.PrincipalTower
