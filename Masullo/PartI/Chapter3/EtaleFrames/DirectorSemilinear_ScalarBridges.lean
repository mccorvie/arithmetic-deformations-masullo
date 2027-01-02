module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_PresentationBridge
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_UnaryArrow
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTotalRoof_Mark

/-!
# The source and target of a semilinear arrow in the derived category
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
attribute [local instance] targetSteps_iso

/-- Source identification for the whole algebra diagram after forgetting
to the derived category. It is independent of the scalar-linear arrow. -/
@[expose] def sourceBridge (φ : R →+* S) (F : J ⥤ ChainAlgebra R) :
    read (src S (Z φ F)) ⋙ lbl S ≅ read (paramAlgebra F ≫ extend φ) ⋙ AlgebraRoof.forget S :=
  Functor.isoWhiskerRight
    (Reads.bridge (U S) (paramAlgebra F ≫ extend φ) (sourceIdentification φ F)) (lbl S)

/-- The corresponding target identification using the specified two steps. -/
@[expose] def targetBridge (G : J ⥤ ChainAlgebra S) :
    read (dst S G) ⋙ lbl S ≅ read (paramAlgebra G) ⋙ AlgebraRoof.forget S :=
  Functor.isoWhiskerRight (Reads.bridge (U S) (paramAlgebra G) (asIso (targetSteps G))) (lbl S)

namespace SemilinearFamily

variable (u : SemilinearFamily φ F G)

private theorem transport_cancel {C : Type*} [Category* C] {a b c d : C}
    (i : a ≅ b) (f : b ⟶ c) (j : d ≅ c) :
    i.hom ≫ f = (i.hom ≫ f ≫ j.inv) ≫ j.hom := by
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem unary_bridge :
    (sourceIdentification φ F).hom ≫ postArrow (U S) (homMk u.algebra) =
      u.onUnary ≫ (asIso (targetSteps G)).hom :=
  transport_cancel (sourceIdentification φ F) (postArrow (U S) (homMk u.algebra)) (asIso (targetSteps G))

theorem fibre_bridge :
    (Reads.bridge (U S) (paramAlgebra F ≫ extend φ) (sourceIdentification φ F)).hom ≫
      Functor.whiskerRight (Strings.readMap u.algebra) (mapHomotopyCategory (U S)) =
      Reads.value u.onUnary ≫
        (Reads.bridge (U S) (paramAlgebra G) (asIso (targetSteps G))).hom := by
  have := TotalLoc.quasicategory_singleton S
  have := (TotalLoc.derivedAlgebras S).property
  exact Reads.bridge_square (U S) u.algebra _ _ _ u.unary_bridge

end SemilinearFamily

end Masullo.Complete.EInfinity.AlgebraScalar
