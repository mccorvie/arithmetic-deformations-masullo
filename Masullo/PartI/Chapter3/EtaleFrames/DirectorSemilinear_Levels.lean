module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_Square
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_Evaluation

/-!
# Scalar extension of a diagram of positive chain algebras

The input is a monoidal transformation of the ordinary extended levels
with its naturality in the parameter. Ordered products and all composite
operators are then automatic.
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

local notation "extC" t:max => Functor.mapHomologicalComplex
  (ModuleCat.extendScalars t : (ModuleCat R : Type 1) ⥤ (ModuleCat S : Type 1)) (ComplexShape.up ℤ)

variable (φ : R →+* S) (F : J ⥤ ChainAlgebra R) (G : J ⥤ ChainAlgebra S)

/-- A family of monoidal transformations on the complexes of each label. -/
structure ExtendedLevels where
  app : ∀ j, levels (F.obj j) ⋙ extC φ ⟶ levels (G.obj j)
  monoidal : ∀ j, NatTrans.IsMonoidal (app j)
  param : ∀ {i j} (f : i ⟶ j) (a : Label),
    (extC φ).map ((F.map f).app a.val) ≫ (app j).app a =
      (app i).app a ≫ (G.map f).app a.val

namespace ExtendedLevels

variable {φ F G} (u : ExtendedLevels φ F G)

/-- The natural transformation on the labelled family of operators. -/
@[expose] def transformation : paramFamily F ⋙ ordinaryOperators φ ⟶ paramFamily G where
  app x := OperatorLax.entry (u.app x.1) x.2.obj
  naturality x y f := by
    have := u.monoidal y.1
    exact operation_square (extC φ)
      (OperatorLevels.transform (F.map f.1)) (OperatorLevels.transform (G.map f.1))
      (u.app x.1) (u.app y.1) (u.param f.1) f.2.hom

/-- The input to semilinear realization, with verticality proved on all operators. -/
@[expose] def family : SemilinearFamily φ F G where
  map := u.transformation
  arity _ := ⟨rfl, rfl⟩

end ExtendedLevels

end Masullo.Complete.EInfinity.AlgebraScalar
