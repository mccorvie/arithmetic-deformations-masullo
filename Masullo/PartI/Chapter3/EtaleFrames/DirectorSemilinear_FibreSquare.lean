module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_FlatPresentation
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_UnaryDetection
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_ReadingFunctor

/-!
# The square of the actual singleton cochain map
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
theorem fibreArrow_counit (x : Flat S) {y : Ch S} (f : x.obj ⟶ y) :
    Arrow.mk ((sFlat S).map ((flatCounit S).app x) ≫ fibreArrow (S := S) x f) =
      Arrow.mk ((sAll S).map f) := by
  have := fibre_counit_iso (S := S) x
  rw [fibreArrow, IsIso.hom_inv_id_assoc, replacement_read]
  rfl

namespace SemilinearChains

variable (t : SemilinearChains φ F G)

/-- After inserting the extra replacement at the source the formula is
simply localization of the given cochain map. -/
theorem fibre_square (j : J) :
    (flatPresentation S (Z φ F)).hom.app j ≫ (Reads.value t.extended.family.onUnary).app j =
      (sAll S).map (t.atReplacement j) ≫ (eqToHom (target_read G)).app j := by
  have := TotalLoc.quasicategory_singleton S
  apply Arrow.mk_injective
  erw [eqToHom_app, Arrow.arrow_mk_comp_eqToHom]
  exact (Reads.trans (flatPresentation_app S (Z φ F) j)
    ((Reads.value_app t.extended.family.onUnary j).symm.trans (t.fibre_value j))).trans
      (fibreArrow_counit (S := S) _ _)

end SemilinearChains

end Masullo.Complete.EInfinity.AlgebraScalar
