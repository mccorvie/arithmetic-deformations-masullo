module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSingleton_Read
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_SpecifiedSingleton

/-!
# Reading the specified pair of singleton comparisons
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.OperatorSingleton.Explicit

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open Masullo.ADII.Higher OperatorLevels OperatorLabels OperatorDescent
open OperatorTuples SSet MonoidalClosed CartesianMonoidalCategory
open Series
open scoped Simplicial CategoryTheory.Prod
attribute [local instance] CochainComplex.symmetricCategory
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}}

variable (R : CommRingCat.{0})
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)
local notation "one" => (FinPointed.mk 1 : (FinPointed : Type 1))
local notation "One" => (fiber (derivedArity R) (FinPointed.vertex one) : SSet)

open Masullo.ADII.Affine.DerivedPilot (intoNerve)
attribute [local instance] HasDerivedCategory.standard

/-- The two edges are determined as simplices of the operator category
after inclusion of the arity-one fibre. -/
@[expose] def readSteps :
    read (lower (ChainAlgebra.evaluation R) ≫ CAlgEndpoint.toSingleton R) ≅
      read (underlying R) :=
  Functor.isoWhiskerLeft (intoNerve (ChainAlgebra R))
    (comparisonIso (resolve R).choose_spec.1 ≪≫ comparisonIso (realize R).choose_spec.1)

/-- Comparison of the homotopy categories before the equivalence with
the derived category of modules. -/
@[expose] def readFibre :
    ChainAlgebra.evaluation R ⋙ CAlgEndpoint.diagram (CAlgEndpoint.toSingleton R) ≅
      read (OperatorRealization.algebras R) ⋙ mapHomotopyCategory
        (CAlgEndpoint.forget R (TotalLoc.endpoint R).1 (TotalLoc.endpoint R).2) :=
  (eqToIso (read_lower (ChainAlgebra.evaluation R) (CAlgEndpoint.toSingleton R))).symm ≪≫
    readSteps R ≪≫ eqToIso (read_post _ _)

/-- Identification with the prescribed resolution and singleton labels.
All choices in the two edges satisfy the displayed image equations. -/
@[expose] def identification :
    ChainAlgebra.evaluation R ⋙ DerivedCategory.Q ≅
      read (OperatorRealization.algebras R) ⋙
        CAlgEndpoint.forgetDerived R (TotalLoc.endpoint R).1 (TotalLoc.endpoint R).2 :=
  Functor.isoWhiskerLeft (ChainAlgebra.evaluation R)
      (CAlgEndpoint.singletonIso R (TotalLoc.endpoint R).2).symm ≪≫
    Functor.isoWhiskerRight (readFibre R)
      (CAlgEndpoint.singletonEquivalence R (TotalLoc.endpoint R).2).functor

end Masullo.Complete.EInfinity.OperatorSingleton.Explicit
