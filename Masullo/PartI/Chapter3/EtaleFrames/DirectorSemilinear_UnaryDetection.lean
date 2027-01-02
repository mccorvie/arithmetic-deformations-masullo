module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_UnaryFibre
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_ReadingFibre

/-!
# Recovering the arrow in the singleton fibre
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory MonoidalCategory MonoidalClosed TauCeti CategoryOfOperators SSet HomotopyCategory
open Masullo.ADII.Higher Holim.OrdinalResolution
open scoped Simplicial CategoryTheory.Prod

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "H(" f ")" => HomotopyCategory.mk (pt(f))
variable {K X Y Z : SSet.{1}}

open OperatorLabels OperatorLevels OperatorTuples OperatorDescent OperatorSingleton
open CAlgEndpoint Arity
attribute [local instance] CochainComplex.symmetricCategory modAdditive
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R S : CommRingCat.{0}} {J : Type 1} [SmallCategory J]
variable {φ : R →+* S} {F : J ⥤ ChainAlgebra R} {G : J ⥤ ChainAlgebra S}

local notation "pr" => Union.withParam OperatorLabels.arity J
local notation "one" => (FinPointed.mk 1 : (FinPointed : Type 1))
local notation "s₁" C:max => nerveMap (fixed C (singles one))
local notation "inOne" T:max => Subcomplex.ι (fiber (derivedArity T) (FinPointed.vertex one))
local notation "U" T:max => TotalLoc.underlying T

open Series

local notation "choices₁" W:max => nerveMap (W ⋙ choices _ one)
local notation "ev" T:max => ChainAlgebra.evaluation T
local notation "res" T:max => goodSource (OperatorTuples.flat T) (weak T)
local notation "proj" T:max => Series.projection (OperatorTuples.flat T) (weak T)

local notation "Repl" T:max => flatReplacement T
local notation "Flat" T:max => ObjectProperty.FullSubcategory (flatCochains T)
local notation "row" T:max W:max => (W ⋙ ev T ⋙ Repl T)

local notation "Ch" T:max => CochainComplex (ModuleCat T : Type 1) ℤ
local notation "Ext" t:max => Functor.mapHomologicalComplex
  (ModuleCat.extendScalars t : (ModuleCat R : Type 1) ⥤ (ModuleCat S : Type 1)) (ComplexShape.up ℤ)
local notation "Tuple" T:max => diagonal (Ch T) one ⋙ ι (Ch T) one
local notation "DAll" T:max => OperatorSingleton.read (localizeAll T)
local notation "DFlat" T:max => OperatorSingleton.read (localizeFlat T)
local notation "at₀" x:max => nerveEquiv.symm x

open DiscreteResolution
local notation "One" T:max => (fiber (derivedArity T) (FinPointed.vertex one) : SSet)
local notation "j₁" T:max => mapHomotopyCategory (inOne T)
local notation "sFlat" T:max => CAlgEndpoint.diagram (onSingleton T)
local notation "sAll" T:max => CAlgEndpoint.diagram (CAlgEndpoint.toSingleton T)
namespace SemilinearChains

variable (t : SemilinearChains φ F G)

/-- Evaluation inside the arity-one fibre of the actual algebra
comparison, with no residual automorphism of the endpoints. -/
theorem fibre_value (j : J) :
    Reads (at₀ j) t.extended.family.onUnary
      (fibreArrow (S := S) ((row R F ⋙ flat φ).obj j) (t.atReplacement j)) := by
  have := TotalLoc.quasicategory_singleton S
  have hi := Reads.inclusion_faithful (derivedArity S) (FinPointed.vertex one)
  apply Reads.unpost (inOne S)
  · exact congrArg (fun W => W.obj j) (read_lower (row R F ⋙ flat φ) (onSingleton S))
  · have h : read (nerveMap G ≫ lower (ev S) ≫ CAlgEndpoint.toSingleton S) =
        G ⋙ ev S ⋙ Repl S ⋙ sFlat S := by
      rw [AlgebraRoof.Family.read_pre, read_lower, CAlgEndpoint.toSingleton, diagram_pre]
    exact congrArg (fun W => W.obj j) h
  · exact Eq.trans (t.unary_value j) (unaryArrow_fibre (S := S) _ _)

end SemilinearChains

end Masullo.Complete.EInfinity.AlgebraScalar
