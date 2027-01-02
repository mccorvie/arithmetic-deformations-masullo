module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
public import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits

/-!
# Restriction of families of functors

The core of each functor quasicategory gives a contravariant functor of the domain, with restriction fibrations for monomorphisms.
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

/-- Restrict a family of functors, preserving its natural equivalences. -/
@[expose] def res (f : K ⟶ L) : Maps(L,Q) ⟶ Maps(K,Q) :=
  core.map ((pre f).app Q)

theorem res_id (K : SSet.{u}) : res Q (𝟙 K) = 𝟙 _ := by
  rw [res,pre_id,NatTrans.id_app,core.map_id]

theorem res_comp (f : K ⟶ L) (g : L ⟶ M) :
    res Q (f ≫ g) = res Q g ≫ res Q f := by
  rw [res,pre_map,NatTrans.comp_app,core.map_comp]
  rfl

theorem res_fibration [Quasicategory Q] (f : K ⟶ L) [Mono f] :
    Fibration (res Q f) := by
  unfold res
  infer_instance

/-- The simplicial space of simplices in Q and their equivalences. -/
@[expose] def space : SimplicialObject SSet.{u} where
  obj n := Maps(stdSimplex.obj n.unop,Q)
  map f := res Q (stdSimplex.map f.unop)
  map_id n := by rw [unop_id,CategoryTheory.Functor.map_id,res_id]
  map_comp f g := by rw [unop_comp,CategoryTheory.Functor.map_comp,res_comp]

end Masullo.Complete.EInfinity.OperatorDescent
