module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_Algebra

/-!
# Computing the specified algebra map in each arity

The equality is between simplices of the full functor category, so it
also computes the map on the underlying module family at arity one.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators SSet HomotopyCategory
open Masullo.ADII.Higher OperatorDescent OperatorLabels OperatorTuples
open scoped Simplicial CategoryTheory.Prod

attribute [local instance] CochainComplex.symmetricCategory
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "L" => positive.FullSubcategory
local notation "B" => (FinPointed : Type 1)
local notation "Ch" T:max => CochainComplex (ModuleCat T : Type 1) ℤ

variable {R S : CommRingCat.{0}} {J : Type 1} [SmallCategory J]

open MonoidalClosed CartesianMonoidalCategory CAlgEndpoint Arity

section

variable {K T X : SSet.{1}}

private theorem uncurry_pull (a : K ⟶ T) (e : ((ihom T).obj X) _⦋1⦌) :
    ihomObjEquiv K X (((MonoidalClosed.pre a).app X).app _ e) =
      a ▷ Δ[1] ≫ ihomObjEquiv T X e := by
  have h : SSet.yonedaEquiv.symm (((MonoidalClosed.pre a).app X).app _ e) =
      SSet.yonedaEquiv.symm e ≫ (MonoidalClosed.pre a).app X := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [ihomObjEquiv_apply, h, uncurry_pre_app, ihomObjEquiv_apply]

private theorem restricted_at {f g : K ⊗ T ⟶ X}
    (e : Edge pt(f) pt(g)) (v : K _⦋0⦌) :
    restrictedPath (𝟙 (K ⊗ T)) e ≫ evalAt v X =
      (lift (SSet.const v) (𝟙 T)) ▷ Δ[1] ≫ ihomObjEquiv (K ⊗ T) X e.edge := by
  rw [restrictedPath, curry_evalAt, ihomEdgeEquiv_apply_h, ihomObjEquiv_apply]
  rfl

end

namespace SemilinearFamily

variable {φ : R →+* S} {F : J ⥤ ChainAlgebra R} {G : J ⥤ ChainAlgebra S}
  (u : SemilinearFamily φ F G)

/-- Insert a fixed arity, keeping the entire parameter. -/
@[expose] def atLabel (J : Type 1) [SmallCategory J] (n : FinPointed.{1}) :
    nerve J ⟶ nerve (J × B) :=
  lift (SSet.const n.vertex) (𝟙 (nerve J)) ≫ OperatorRealization.pair

/-- The map on each underlying family is the restriction of the original
operator transformation to that arity. -/
theorem algebra_at (n : FinPointed.{1}) :
    ((ihom (nerve J)).map (atArity (derivedArity S) n ≫
      (fiber (derivedArity S) n.vertex).ι)).app _ u.algebra.edge =
    ((MonoidalClosed.pre (atLabel J n)).app (derivedOp S)).app _ u.operators.val.edge := by
  apply (ihomObjEquiv (nerve J) (derivedOp S) (n := 1)).injective
  erw [ihomObjEquiv_ihom_map_app, uncurry_pull, atArity_eval]
  erw [ihomObjEquiv_apply, ← ihomEdgeEquiv_apply_h _ _ u.algebra, ← Category.assoc (inertSections _).ι]
  change (ihomEdgeEquiv _ _ u.algebra).h ≫
    includeSections (derivedArity S) ≫ evalAt n.vertex (derivedOp S) = _
  erw [← Category.assoc,
    u.algebra_path, restricted_at, uncurried_edge, uncurry_pull,
    atLabel, MonoidalCategory.comp_whiskerRight]
  exact (Category.assoc _ _ _).symm

end SemilinearFamily

end Masullo.Complete.EInfinity.AlgebraScalar
