module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_ReadingChange
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_ModuleStep
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_Mate

/-!
# The augmentation and the linear map on a singleton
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
/-- A chain complex, read as a unary object in the localization of all tuples. -/
@[expose] def unaryAll (T : CommRingCat.{0}) : Ch T ⥤ (derivedOp T).HomotopyCategory :=
  (Tuple T) ⋙ DAll T

theorem reads_augmentation (φ : R →+* S) (F : J ⥤ ChainAlgebra R) (j : J) :
    Reads (at₀ j) (preArrow (choices₁ F) (homMk (ordinaryAugmentEdge φ).val))
      ((unaryAll S).map ((Ext φ).map ((flatAugmentation R).app ((ev R).obj (F.obj j))))) := by
  let c := (choices R one).obj (F.obj j)
  have e : (ordinaryAugment φ).app c =
      (Tuple S).map ((Ext φ).map ((flatAugmentation R).app ((ev R).obj (F.obj j)))) :=
    applyOp_family (Ext φ) ((diagonal (Ch R) one).map
      ((flatAugmentation R).app ((ev R).obj (F.obj j))))
  apply Reads.pre
  have h := Reads.transformation (localizeAll S) (ordinaryAugment φ) c
  rw [e] at h
  exact h

namespace SemilinearChains

variable (t : SemilinearChains φ F G)

theorem reads_linear (j : J) :
    Reads (at₀ j) (preArrow (s₁ J) (homMk t.extended.family.ordinary.val))
      ((unaryAll S).map (t.linear j Label.one.val)) := by
  apply Reads.pre
  exact Reads.transformation (localizeAll S) t.extended.family.map
    ((fixed J (singles one)).obj j)

end SemilinearChains

end Masullo.Complete.EInfinity.AlgebraScalar
