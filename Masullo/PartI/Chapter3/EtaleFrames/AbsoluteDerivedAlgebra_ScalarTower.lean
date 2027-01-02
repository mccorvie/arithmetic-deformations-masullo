module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_ScalarQuotients

/-!
# A simultaneous comparison in algebras at all powers

Paper: Complete I.3.5.1.1, p. 98. Keep the maps of algebras,
including the maps in the cosimplicial degree, in the inverse system
and in the input ring.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.PrincipalTower

open CategoryTheory Opposite Masullo.ADII.Hab Masullo.ADII.Scholze.RelativeTotal
open scoped Simplicial

variable {R B : Type} [CommRing R] [CommRing B] (ρ : R →+* B) (r : R)
  {X X' : SimplexCategory ⥤ CommAlgCat.{0} R} {Y Y' : SimplexCategory ⥤ CommAlgCat.{0} B}
  (f : X ⟶ Y ⋙ restrictAlgebras ρ)

local notation "U" => restrictAlgebras ρ
local notation "L" => algebraModules R
local notation "W" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) U


/-- Change scalars on the full inverse diagram. -/
@[expose] def scalarTower : tower r X ⟶ tower (ρ r) Y ⋙ W where
  app n :=
    { app := fun a => scalarMap ρ r (f.app a) n.unop
      naturality := fun a b θ =>
        scalarMap_natural ρ r (f.app a) (f.app b) (le_refl n.unop)
          (X.map θ) (Y.map θ) (f.naturality θ) }
  naturality := by
    intro n m u
    refine NatTrans.ext (funext fun a => ?_)
    exact scalarMap_natural ρ r (f.app a) (f.app a) (leOfHom u.unop)
      (𝟙 _) (𝟙 _) (by rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp])

theorem scalarTower_iso (e : ∀ a, Reduction r ((L).map (f.app a))) :
    IsIso (scalarTower ρ r f) := by
  have hi (n : ℕᵒᵖ) : IsIso ((scalarTower ρ r f).app n) := by
    have hj (a : SimplexCategory) : IsIso (((scalarTower ρ r f).app n).app a) :=
      scalarMap_iso ρ r (f.app a) (e a) n.unop
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

theorem scalarTower_projection (n : ℕᵒᵖ) :
    (reductions r X).π.app n ≫ (scalarTower ρ r f).app n =
      f ≫ (W).map ((reductions (ρ r) Y).π.app n) :=
  NatTrans.ext (funext fun a => scalarMap_project ρ r (f.app a) n.unop)

theorem scalarTower_natural (f' : X' ⟶ Y' ⋙ restrictAlgebras ρ)
    (u : X ⟶ X') (v : Y ⟶ Y') (w : u ≫ f' = f ≫ (W).map v) :
    changeTower r u ≫ scalarTower ρ r f' =
      scalarTower ρ r f ≫ Functor.whiskerRight (changeTower (ρ r) v) W :=
  NatTrans.ext (funext fun n => NatTrans.ext (funext fun a =>
    scalarMap_natural ρ r (f.app a) (f'.app a) (le_refl n.unop) (u.app a) (v.app a)
      (NatTrans.congr_app w a)))

end Masullo.Complete.EInfinity.PrincipalTower
