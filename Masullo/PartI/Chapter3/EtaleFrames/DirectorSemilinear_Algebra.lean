module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_Sections

/-!
# Realization of a semilinear transformation of operator families

The output is an edge of the derived algebra category. Its image on
the full diagram of operators is computed by the specified homotopy.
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

namespace SemilinearFamily

variable {φ : R →+* S} {F : J ⥤ ChainAlgebra R} {G : J ⥤ ChainAlgebra S}
  (u : SemilinearFamily φ F G)

local notation "src" => paramAlgebra F ≫ extend φ
local notation "tgt" => paramAlgebra G

/-- The uncurried operator edge, expressed over the product of nerves. -/
@[expose] def uncurried :
    OverIdentity (derivedArity S) (run (derivedArity S) (src)) (run (derivedArity S) tgt) :=
  (u.operators.pull OperatorRealization.pair).cast
    (paramAlgebra_extended φ F).symm (paramAlgebra_run G).symm

/-- The algebra transformation induced by the given semilinear operation map. -/
def algebra : Edge pt(src) pt(tgt) :=
  (lift_operator_edge u.uncurried).choose

/-- The full homotopy of the algebra map on the diagram of operators. -/
theorem algebra_path :
    (ihomEdgeEquiv (src) tgt u.algebra).h ≫ includeSections (derivedArity S) =
      restrictedPath (𝟙 (nerve B ⊗ nerve J)) u.uncurried.val :=
  (lift_operator_edge u.uncurried).choose_spec

theorem uncurried_edge :
    u.uncurried.val.edge =
      ((MonoidalClosed.pre (OperatorRealization.pair : nerve B ⊗ nerve J ⟶ nerve (J × B))).app (derivedOp S)).app _ u.operators.val.edge := by
  unfold uncurried
  rw [OverIdentity.cast_val]
  exact Edge.ofEq_edge (u.operators.val.map ((MonoidalClosed.pre (OperatorRealization.pair : nerve B ⊗ nerve J ⟶ nerve (J × B))).app (derivedOp S)))
    (pre_app_app_ihomObj₀Equiv_symm _ _) (pre_app_app_ihomObj₀Equiv_symm _ _)

end SemilinearFamily

end Masullo.Complete.EInfinity.AlgebraScalar
