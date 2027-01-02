module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_TargetReading

/-!
# Identification with the fixed comparison of the target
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
open AlgebraRoof.Family
attribute [local instance] HasDerivedCategory.standard
local notation "lbl" T:max => CategoryTheory.Equivalence.functor (singletonEquivalence T (And.right (TotalLoc.endpoint T)))
local notation "inc" T:max => ObjectProperty.ι (flatCochains T)
local notation "dst" T:max W:max => nerveMap W ≫ lower (ev T) ≫ CAlgEndpoint.toSingleton T
local notation "src" T:max W:max => lower W ≫ onSingleton T
local notation "Z" t:max W:max => row R W ⋙ flat t
local notation "Q" => DerivedCategory.Q
theorem targetBridge_app (h : StepsFormula S) (G : J ⥤ ChainAlgebra S) (j : J) :
    Arrow.mk ((targetBridge G).hom.app j) =
      Arrow.mk ((lbl S).map ((Explicit.readFibre S).hom.app (G.obj j))) := by
  rw [targetBridge, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app]
  apply Reads.map
  rw [Reads.bridge, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app,
    Arrow.arrow_mk_comp_eqToHom]
  exact targetSteps_readFibre h G j

theorem targetDerived_app (G : J ⥤ ChainAlgebra S) (j : J) :
    Arrow.mk ((targetDerived G).hom.app j) =
      Arrow.mk ((CAlgEndpoint.singletonIso S (TotalLoc.endpoint S).2).inv.app
        ((ev S).obj (G.obj j))) := by
  rw [targetDerived, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, eqToIso.hom, eqToHom_app, eqToHom_map, Arrow.arrow_mk_comp_eqToHom]
  rfl

theorem targetIdentification (h : StepsFormula S) (G : J ⥤ ChainAlgebra S) (j : J) :
    Arrow.mk ((targetDerived G ≪≫ targetBridge G).hom.app j) =
      Arrow.mk ((Explicit.identification S).hom.app (G.obj j)) := by
  rw [Iso.trans_hom, NatTrans.comp_app]
  exact Reads.trans (targetDerived_app G j) (targetBridge_app h G j)

end Masullo.Complete.EInfinity.AlgebraScalar
