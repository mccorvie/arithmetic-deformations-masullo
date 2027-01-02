module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSingleton_Weak
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSingleton_Read
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_SpecifiedMark

/-!
# The underlying functor in the derived category

The comparison is natural for every algebra map and uses the established equivalence of the singleton fibre.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.OperatorSingleton

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open Masullo.ADII.Higher OperatorLevels OperatorLabels OperatorDescent
open OperatorTuples SSet MonoidalClosed CartesianMonoidalCategory
open Series
open scoped Simplicial CategoryTheory.Prod
attribute [local instance] CochainComplex.symmetricCategory
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}}

open Masullo.ADII.Affine.DerivedPilot (intoNerve marking)
attribute [local instance] HasDerivedCategory.standard

variable (R : CommRingCat.{0})
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)
local notation "one" => (FinPointed.mk 1 : (FinPointed : Type 1))
local notation "One" => (fiber (derivedArity R) (FinPointed.vertex one) : SSet)

/-- The actual simplicial functor read in the homotopy category. -/
@[expose] def realize : ChainAlgebra R ⥤ (TotalLoc.derivedAlgebras R).obj.HomotopyCategory :=
  read (OperatorRealization.algebras R)

/-- Paper: Complete Theorem I.1.6.4.3, p. 46. The forgetful functor on
the coherent family is the localization of singleton evaluation. The
comparison uses the chosen K-flat resolution and the singleton labels. -/
def forgetIso :
    realize R ⋙ CAlgEndpoint.forgetDerived R (TotalLoc.endpoint R).1 (TotalLoc.endpoint R).2 ≅
      ChainAlgebra.evaluation R ⋙ DerivedCategory.Q :=
  (Explicit.identification R).symm

/-- Compute the inverse comparison before evaluating it on a parameter
diagram. The two underlying edges are specified by `Explicit.resolve` and
`Explicit.realize`. -/
theorem forgetIso_inv :
    (forgetIso R).inv = (Explicit.identification R).hom := by
  unfold forgetIso
  rfl

/-- The coherent algebra functor factors through any localization at
singleton quasi-isomorphisms. -/
theorem descends {B : SSet.{1}} [Quasicategory B] (q : nerve (ChainAlgebra R) ⟶ B)
    (hq : SSet.IsLocalization q
      (marking (fun _ _ f => QuasiIso ((ChainAlgebra.evaluation R).map f)))) :
    ∃ F : B ⟶ (TotalLoc.derivedAlgebras R).obj,
      ∃ e : Edge ((ihomObj₀Equiv _ _).symm (q ≫ F))
        ((ihomObj₀Equiv _ _).symm (OperatorRealization.algebras R)), e.IsEquivalence := by
  have := (TotalLoc.derivedAlgebras R).property
  apply hq.exists_factorization_up_to_equivalence
  rintro _ ⟨A,B,f,hf,rfl⟩
  exact (Edge.isEquivalence_iff_of_edge_eq
    (e := (Edge.mk' (nerve.edgeMk f).edge).map (OperatorRealization.algebras R)) (e' :=
    (nerve.edgeMk f).map (OperatorRealization.algebras R)) rfl).mpr (inverts R f hf)

end Masullo.Complete.EInfinity.OperatorSingleton
