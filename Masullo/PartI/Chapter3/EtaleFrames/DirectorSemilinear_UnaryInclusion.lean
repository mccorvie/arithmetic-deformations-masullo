module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_UnaryChoice
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSmoothPeriod_Universe

/-!
# The restriction to K-flat unary operators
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
open CechLimit

theorem unaryTuple_pack (S : CommRingCat.{0}) :
    unaryTuple S ⋙ toFlatOp S = diagonal (Flat S) one ⋙ ι (Flat S) one := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  erw [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact OperatorRestriction.restrict_family (P := flatCochains S) (m := one)
    (A := fun _ => x) (B := fun _ => y) (fun _ => f.hom)

theorem include_singleton_as_nerve (S : CommRingCat.{0}) :
    includeSingleton S = raiseNerve (diagonal (Flat S) one ⋙ ι (Flat S) one) := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
  have h : nerveMap (diagonal (Flat S) one) ≫ (nerveFiberIso (Flat S) one).hom =
      (nerveFiberOneIso (Flat S)).inv := by
    rw [← cancel_mono (nerveFiberOneIso (Flat S)).hom, Iso.inv_hom_id, nerveFiberOneIso_hom,
      Category.assoc, nerveFiberIso_hom_eval]
    rfl
  rw [includeSingleton, ← h]
  exact nerveFiberIso_hom_app_coe (Flat S) one n (x ⋙ diagonal (Flat S) one)

/-- Restrict the full tuple construction to the singleton fibre, on
objects and arrows. -/
theorem unaryFlat_eq (S : CommRingCat.{0}) :
    unaryFlat S = sFlat S ⋙ j₁ S := by
  rw [← diagram_post, ← includeSingleton_localize, include_singleton_as_nerve,
    diagram_raise, unaryFlat, localizeFlat, AlgebraRoof.Family.read_pre, ← Functor.assoc,
    unaryTuple_pack]

theorem flat_inclusion {x y : Flat S} (f : x ⟶ y) :
    Arrow.mk ((unaryFlat S).map f) =
      Arrow.mk ((j₁ S).map ((sFlat S).map f)) := by
  rw [unaryFlat_eq]
  rfl

end Masullo.Complete.EInfinity.AlgebraScalar
