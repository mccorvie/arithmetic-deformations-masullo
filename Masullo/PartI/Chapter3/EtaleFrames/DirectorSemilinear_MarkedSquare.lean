module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_TargetIdentification
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_Mate
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_AlgebraUnits

/-!
# Comparison with the specified target mark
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
open Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

/-- The comparison on the target is the inverse of the very mark used
to read cochains on a strict family. -/
theorem targetMark_inv (h : StepsFormula S) (G : J ⥤ ChainAlgebra S) (j : J) :
    (targetDerived G ≪≫ targetBridge G).hom.app j = (realizationMark G).inv.app j := by
  apply Arrow.mk_injective
  refine (targetIdentification h G j).trans ?_
  symm
  erw [realizationMark, Iso.trans_inv, NatTrans.comp_app,
      Functor.isoWhiskerRight_inv, Functor.whiskerRight_app, eqToIso.inv,
      eqToHom_app, eqToHom_map, Arrow.arrow_mk_comp_eqToHom,
      Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app, forgetIso_inv]
  rfl

theorem SemilinearChains.marked_square (h : StepsFormula S) (t : SemilinearChains φ F G) (j : J) :
    (extendedMark φ F).hom.app j ≫ (CechLimit.Rows.readOver t.algebra).app j ≫
        (realizationMark G).hom.app j = (Q).map (t.atReplacement j) := by
  erw [← Category.assoc, t.extended_square j, targetMark_inv h G j, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id]

end Masullo.Complete.EInfinity.AlgebraScalar
