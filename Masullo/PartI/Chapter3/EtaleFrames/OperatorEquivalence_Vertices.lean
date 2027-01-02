module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCylinder_Applications

/-!
# Horizontal families of vertices

Keep the marked objects as a simplicial family, independently of how the vertical rows are presented.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite

variable (Q : SSet.{u}) {K L M T : SSet.{u}}

local notation "Maps(" K "," Q ")" => (SSet.core (Functor.obj (ihom K) Q) : SSet)

variable {S D : SSet.{u}} {X Y : SimplicialObject SSet.{u}}

/-- A horizontally natural choice of vertical vertex. -/
structure Marks (S : SSet.{u}) (X : SimplicialObject SSet.{u}) where
  atSimplex (m : SimplexCategoryᵒᵖ) (x : S.obj m) : (X.obj m) _⦋0⦌
  natural {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) (x : S.obj m) :
    (X.map f).app _ (atSimplex m x) = atSimplex n (S.map f x)

/-- Compose a natural family of vertices with a map. -/
@[expose] def Marks.post (a : Marks S X) (p : X ⟶ Y) : Marks S Y where
  atSimplex m x := (p.app m).app _ (a.atSimplex m x)
  natural f x := by
    rw [← a.natural]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (p.naturality f).symm _) _

/-- Pull a family back to a new set of indices. -/
@[expose] def Marks.pre (a : Marks D X) (p : S ⟶ D) : Marks S X where
  atSimplex m x := a.atSimplex m (p.app m x)
  natural f x := by
    rw [a.natural]
    exact congrArg (a.atSimplex _) (ConcreteCategory.congr_hom (p.naturality f).symm x)

theorem ihom_pre (f : K ⟶ L) (x : ((ihom L).obj Q) _⦋0⦌) :
    ihomObj₀Equiv K Q (((MonoidalClosed.pre f).app Q).app _ x) =
      f ≫ ihomObj₀Equiv L Q x := by
  obtain ⟨g,rfl⟩ := (ihomObj₀Equiv L Q).symm.surjective x
  rw [pre_app_app_ihomObj₀Equiv_symm,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

end Masullo.Complete.EInfinity.OperatorDescent
