module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorEquivalence_Read

/-!
# The vertical path on marked simplices

Evaluate the homotopy on the distinguished vertex of each row and transpose it to a single map.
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

variable (m : Marks S X) {a b : X ⟶ space Q}

/-- Path in the functor core determined by a marked simplex. -/
@[expose] def path (h : Vertical a b) (t : SimplexCategoryᵒᵖ) (x : S.obj t) :
    Δ[1] ⟶ Maps(stdSimplex.obj t.unop,Q) :=
  lift (const (m.atSimplex t x)) (𝟙 _) ≫ h.app t

theorem path_natural (h : Vertical a b) {s t : SimplexCategoryᵒᵖ} (f : s ⟶ t) (x : S.obj s) :
    path Q m h t (S.map f x) = path Q m h s x ≫ res Q (stdSimplex.map f.unop) := by
  have he : lift (const (m.atSimplex s x)) (𝟙 Δ[1]) ≫ X.map f ▷ Δ[1] =
      lift (const (m.atSimplex t (S.map f x))) (𝟙 Δ[1]) := by
    rw [lift_whiskerRight,const_comp,m.natural]
  unfold path
  erw [← he,Category.assoc,h.natural]
  exact (Category.assoc _ _ _).symm

/-- The family of edges over all horizontal simplices. -/
@[expose] def edgeFamily (h : Vertical a b) : S ⟶ (ihom Δ[1]).obj Q where
  app t := ↾fun x => yonedaEquiv (swap Q (path Q m h t x))
  naturality s t f := by
    ext x
    change yonedaEquiv (swap Q (path Q m h t (S.map f x))) =
      ((ihom Δ[1]).obj Q).map f (yonedaEquiv (swap Q (path Q m h s x)))
    rw [path_natural,swap_res]
    exact (SSet.yonedaEquiv_naturality f.unop _).symm

end Masullo.Complete.EInfinity.OperatorDescent
