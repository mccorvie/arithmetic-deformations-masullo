module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_Monoidal

/-!
# The algebra edge and the adjoint on each complex
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators SSet HomotopyCategory
open OperatorLevels
open Masullo.ADII.Higher OperatorDescent OperatorLabels OperatorTuples
open scoped Simplicial CategoryTheory.Prod

attribute [local instance] CochainComplex.symmetricCategory modAdditive
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "Ch" T:max => CochainComplex (ModuleCat T : Type 1) ℤ

variable {R S : CommRingCat.{0}} {J : Type 1} [SmallCategory J]

open MonoidalClosed CartesianMonoidalCategory CAlgEndpoint Arity DerivedCategory
attribute [local instance] HasDerivedCategory.standard

namespace SemilinearChains

variable {φ : R →+* S} {F : J ⥤ ChainAlgebra R} {G : J ⥤ ChainAlgebra S}
variable (u : SemilinearChains φ F G)

/-- A coherent algebra map after derived scalar extension. The given ordinary
map is allowed to fail to be a quasi-isomorphism. -/
@[expose] def algebra : Edge pt(paramAlgebra F ≫ extend φ) pt(paramAlgebra G) :=
  u.extended.family.algebra

/-- Evaluate the actual algebra edge at any arity, retaining all parameter maps. -/
theorem algebra_at (n : FinPointed.{1}) :
    ((ihom (nerve J)).map (atArity (derivedArity S) n ≫
      (fiber (derivedArity S) n.vertex).ι)).app _ u.algebra.edge =
    ((MonoidalClosed.pre (SemilinearFamily.atLabel J n)).app (derivedOp S)).app _
      u.extended.family.operators.val.edge :=
  u.extended.family.algebra_at n

/-- The transpose of ordinary linearization after derived-to-ordinary comparison
is exactly the localization of the specified semilinear cochain map. -/
theorem linear_mate (j : J) (I : FintypeCat.{0}) :
    (derived φ).adjunction.homEquiv _ _
      ((derived φ).comparison.app ((F.obj j).level I) ≫ Q.map (u.linear j I)) =
    Q.map (u.app j I) ≫
      (ModuleCat.restrictScalars.{0} φ).mapDerivedCategoryFactors.inv.app ((G.obj j).level I) := by
  rw [comparison_adjoint, u.linear_adjoint]

end SemilinearChains

end Masullo.Complete.EInfinity.AlgebraScalar
