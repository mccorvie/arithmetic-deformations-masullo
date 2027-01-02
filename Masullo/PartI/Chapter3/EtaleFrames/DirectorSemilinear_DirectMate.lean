module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_FlatEvaluation
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_MarkedSquare

/-!
# Derived adjunction mate of the realized semilinear arrow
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

/-- Fix the identification of the source once, independently of the
target algebra and of the semilinear maps to it. -/
@[expose] def directMark (φ : R →+* S) (F : J ⥤ ChainAlgebra R) :
    F ⋙ ev R ⋙ Q ⋙ (derived φ).functor ≅
      read (paramAlgebra F ≫ extend φ) ⋙ AlgebraRoof.forget S :=
  Functor.isoWhiskerLeft (F ⋙ ev R) (flatComparison φ) ≪≫ extendedMark φ F

namespace SemilinearChains

variable (t : SemilinearChains φ F G)

theorem direct_square (h : StepsFormula S) (j : J) :
    (directMark φ F).hom.app j ≫ (CechLimit.Rows.readOver t.algebra).app j ≫
        (realizationMark G).hom.app j =
      (derived φ).comparison.app ((ev R).obj (F.obj j)) ≫ (Q).map (t.linear j Label.one.val) := by
  erw [directMark, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Category.assoc, t.marked_square h j]
  exact flatComparison_apply φ ((ev R).obj (F.obj j)) (t.linear j Label.one.val)

theorem direct_mate (h : StepsFormula S) (j : J) :
    (derived φ).adjunction.homEquiv _ _
      ((directMark φ F).hom.app j ≫ (CechLimit.Rows.readOver t.algebra).app j ≫
        (realizationMark G).hom.app j) =
      (Q).map (t.app j Label.one.val) ≫
        (ModuleCat.restrictScalars.{0} φ).mapDerivedCategoryFactors.inv.app ((ev S).obj (G.obj j)) := by
  rw [t.direct_square h j]
  exact t.linear_mate j Label.one.val

end SemilinearChains

end Masullo.Complete.EInfinity.AlgebraScalar
