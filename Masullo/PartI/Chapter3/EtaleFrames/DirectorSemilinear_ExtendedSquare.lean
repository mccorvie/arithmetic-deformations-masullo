module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_ScalarBridges
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_DerivedSquare

/-!
# Derived comparison for a whole semilinear family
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
namespace SemilinearFamily

theorem scalar_bridge (u : SemilinearFamily φ F G) (j : J) :
    (sourceBridge φ F).hom.app j ≫ (CechLimit.Rows.readOver u.algebra).app j =
      (lbl S).map ((Reads.value u.onUnary).app j) ≫ (targetBridge G).hom.app j := by
  have h := NatTrans.congr_app u.fibre_bridge j
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app] at h
  have hh := congrArg (lbl S).map h
  rw [Functor.map_comp, Functor.map_comp] at hh
  exact hh

end SemilinearFamily

/-- Presentation of the source in terms of the chosen replacement over
the ground ring, extended to the new ring. -/
@[expose] def extendedMark (φ : R →+* S) (F : J ⥤ ChainAlgebra R) :
    (Z φ F) ⋙ inc S ⋙ Q ≅ read (paramAlgebra F ≫ extend φ) ⋙ AlgebraRoof.forget S :=
  flatDerived S (Z φ F) ≪≫ sourceBridge φ F

/-- Together the two computations determine the arrow of the ordinary
derived category, including its dependence on the parameter. -/
theorem SemilinearChains.extended_square (t : SemilinearChains φ F G) (j : J) :
    (extendedMark φ F).hom.app j ≫ (CechLimit.Rows.readOver t.extended.family.algebra).app j =
      (Q).map (t.atReplacement j) ≫ (targetDerived G ≪≫ targetBridge G).hom.app j := by
  erw [extendedMark, Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app,
    Category.assoc, t.extended.family.scalar_bridge, ← Category.assoc, t.derived_square,
    Category.assoc]
  rfl

end Masullo.Complete.EInfinity.AlgebraScalar
