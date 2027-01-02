module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRigidity_Components

/-!
# Restriction to the discrete vertices

The vertex inclusion used in DerivedCAlgCategoricalFibration works in all universes.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed

open SSet.HomotopyCategory

namespace Rigid

variable {K X : SSet.{u}} {B : Type u} [SmallCategory B]

/-- Discrete simplicial set of vertices. -/
@[expose] def vertices (K : SSet.{u}) : SSet.{u} :=
  (CategoryTheory.Functor.const _).obj (K _⦋0⦌)

/-- Realize a family of vertices as a map on the discrete simplicial set. -/
@[expose] def onVertices (f : K _⦋0⦌ → X _⦋0⦌) : vertices K ⟶ X where
  app n := ↾fun x ↦ X.map (n.unop.const _ 0).op (f x)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    change X.map _ (f x) = X.map _ (X.map _ (f x))
    rw [← CategoryTheory.comp_apply, ← CategoryTheory.Functor.map_comp]
    rfl

theorem onVertices_comp (f : K _⦋0⦌ → X _⦋0⦌) {Y : SSet.{u}} (p : X ⟶ Y) :
    onVertices f ≫ p = onVertices (fun x ↦ p.app _ (f x)) := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  exact ConcreteCategory.congr_hom (p.naturality (n.unop.const ⦋0⦌ 0).op) (f x)

theorem onVertices_zero (f : K _⦋0⦌ → X _⦋0⦌) (x : K _⦋0⦌) :
    (onVertices f).app (.op ⦋0⦌) x = f x := by
  simp [onVertices, SimplexCategory.const_eq_id]

instance vertexMono : Mono (onVertices (K := K) (X := K) id) := by
  suffices ∀ n, Mono ((onVertices (K := K) (X := K) id).app n) from NatTrans.mono_of_mono_app _
  intro n
  apply (mono_iff_injective _).mpr
  intro x y h
  have a := congrArg (K.map (SimplexCategory.const ⦋0⦌ n.unop 0).op) h
  change K.map _ (K.map _ x) = K.map _ (K.map _ y) at a
  erw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply,
    ← CategoryTheory.Functor.map_comp] at a
  simpa only [← op_comp, SimplexCategory.const_comp, SimplexCategory.const_apply,
    SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id, types_id_apply] using! a

theorem post_eval {Y : SSet.{u}} (p : X ⟶ Y) (v : K _⦋0⦌) :
    (ihom K).map p ≫ evalAt v Y = evalAt v X ≫ p := by
  erw [evalAt_eq, evalAt_eq, Category.assoc, ← (ihom.ev K).naturality p]
  change _ = lift (SSet.const v) (𝟙 _) ≫ K ◁ (ihom K).map p ≫ (ihom.ev K).app Y
  rw [comp_lift_assoc, comp_const, Category.comp_id, lift_whiskerLeft_assoc, Category.id_comp]

end Rigid

end Masullo.Complete.EInfinity.OperatorDescent
