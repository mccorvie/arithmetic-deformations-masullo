module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_UnaryInclusion
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_UnaryFormula

/-!
# A formula internal to the singleton fibre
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
local notation "sAll" T:max => CAlgEndpoint.diagram (toSingleton T)
theorem fibre_counit_iso (x : Flat S) :
    IsIso ((sFlat S).map ((flatCounit S).app x)) := by
  have h : ((nerve.edgeMk ((flatCounit S).app x)).map (onSingleton S)).IsEquivalence := by
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).mpr (isEquivalence_flatCounit S x)
    rfl
  exact h.isIso_homotopyCategoryHomMk

/-- A map from a K-flat complex, written in the singleton fibre.
The source counit reverses exactly the extra replacement. -/
@[expose] def fibreArrow (x : Flat S) {y : Ch S} (f : x.obj ⟶ y) :
    (sFlat S).obj x ⟶ (sFlat S).obj ((Repl S).obj y) :=
  have := fibre_counit_iso (S := S) x
  inv ((sFlat S).map ((flatCounit S).app x)) ≫ (sFlat S).map ((Repl S).map f)

theorem unaryArrow_fibre (x : Flat S) {y : Ch S} (f : x.obj ⟶ y) :
    Arrow.mk (unaryArrow (S := S) x f) = Arrow.mk ((j₁ S).map (fibreArrow (S := S) x f)) := by
  have hu := unary_counit_iso (S := S) x
  have hv := fibre_counit_iso (S := S) x
  unfold unaryArrow fibreArrow
  erw [Functor.map_comp, Functor.map_inv]
  exact Reads.trans (Reads.invert (flat_inclusion (S := S) ((flatCounit S).app x)))
    (flat_inclusion (S := S) ((Repl S).map f))

end Masullo.Complete.EInfinity.AlgebraScalar
