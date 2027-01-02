module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_ModuleEdge
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_ResolutionFactors

/-!
# The first factor over K-flat scalar extension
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

theorem resolved_include (F : J ⥤ ChainAlgebra R) :
    lower (row R F) ≫ includeSingleton R =
      choices₁ F ≫ nerveMap (res R) ≫ nerveMap (toFlatOp R) := by
  rw [include_nerve]
  exact congrArg (fun D => nerveMap (F ⋙ D)) (choices_source R one).symm

theorem resolved_descent {T V : Type} [CommRing T] [CommRing V] (f : T →+* V) :
    Matches (preArrow (nerveMap (toFlatOp T)) (homMk (descentEdge f).val))
      (homMk (resolvedEdge f).val) := by
  apply Matches.pre
  unfold resolvedEdge
  erw [OverIdentity.cast_val]
  rfl

variable (φ F)

/-- The K-flat scalar comparison for this family, with values in the
arity-one fibre of the target. -/
@[expose] def moduleStep :
    H((nerveMap F ≫ lower (ev R) ≫ toSingleton R) ≫ modules φ) ⟶
      H(lower (row R F ⋙ flat φ) ≫ onSingleton S) :=
  preArrow (lower (row R F)) (homMk (module_edge φ).choose)

theorem moduleStep_project :
    Matches (postArrow (inOne S) (moduleStep φ F))
      (preArrow (choices₁ F) (preArrow (nerveMap (res R)) (homMk (resolvedEdge φ).val))) := by
  have := TotalLoc.quasicategory_singleton S
  have e := Matches.post_pre_edge (inOne S) (includeSingleton R)
    (module_edge φ).choose (descentEdge φ).val (module_edge φ).choose_spec.2
  change Matches (postArrow (inOne S)
    (preArrow (lower (row R F)) (homMk (module_edge φ).choose))) _
  rw [post_pre]
  refine (e.pull (lower (row R F))).trans ?_
  refine Matches.trans ?_ (((resolved_descent φ).pull (nerveMap (res R))).pull (choices₁ F))
  rw [pre_pre, pre_pre, pre_pre]
  exact Matches.change_pre (resolved_include F) _

end Masullo.Complete.EInfinity.AlgebraScalar
