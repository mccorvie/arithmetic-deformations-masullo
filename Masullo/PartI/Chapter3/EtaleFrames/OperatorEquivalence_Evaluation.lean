module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorEquivalence_Family
public import TauCeti.AlgebraicTopology.SimplicialSet.Vertex

/-!
# Reading the two endpoints of a path

The marked components of the cylinder restrict to the specified two families of objects.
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

local notation "v₀" => stdSimplex.obj₀Equiv.symm (0 : Fin 2)
local notation "v₁" => stdSimplex.obj₀Equiv.symm (1 : Fin 2)

theorem path_zero (h : Vertical a b) (t : SimplexCategoryᵒᵖ) (x : S.obj t) :
    (path Q m h t x).app _ v₀ = (a.app t).app _ (m.atSimplex t x) := by
  let z := m.atSimplex t x
  have e : (lift (const z) (𝟙 Δ[1])).app _ v₀ = (ι₀.app _ z) := by
    refine Eq.trans (b := (z,v₀)) ?_ (lift_id_const_app_zero _ _).symm
    exact Prod.ext (congrArg Prod.snd (lift_id_const_app_zero z v₀)) rfl
  exact (congrArg ((h.app t).app _) e).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (h.atZero t) _) z)

theorem path_one (h : Vertical a b) (t : SimplexCategoryᵒᵖ) (x : S.obj t) :
    (path Q m h t x).app _ v₁ = (b.app t).app _ (m.atSimplex t x) := by
  let z := m.atSimplex t x
  have e : (lift (const z) (𝟙 Δ[1])).app _ v₁ = (ι₁.app _ z) := by
    refine Eq.trans (b := (z,v₁)) ?_ (lift_id_const_app_zero _ _).symm
    exact Prod.ext (congrArg Prod.snd (lift_id_const_app_zero z v₁)) rfl
  exact (congrArg ((h.app t).app _) e).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (h.atOne t) _) z)

theorem edge_at (h : Vertical a b) (t : SimplexCategoryᵒᵖ) (x : S.obj t) (w : (Δ[1] : SSet.{u}) _⦋0⦌) :
    (edgeFamily Q m h ≫ evalAt w Q).app t x = readSimplex Q t ((path Q m h t x).app _ w) := by
  change (evalAt w Q).app t (yonedaEquiv (swap Q (path Q m h t x))) = _
  rw [← SSet.yonedaEquiv_comp,swap,ihomSwapEquiv_evalAt]
  rfl

end Masullo.Complete.EInfinity.OperatorDescent
