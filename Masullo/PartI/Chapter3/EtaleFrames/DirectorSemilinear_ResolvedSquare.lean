module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_ResolutionLabels

/-!
# The scalar comparison on the resolution category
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

variable (φ F)
attribute [local instance] startEdge_iso

/-- At singleton labels the operator tuple is exactly the target of the
resolution chosen for singleton evaluation. -/
theorem labels_projection :
    s₁ J ≫ nerveMap (paramFamily F) = choices₁ F ≫ nerveMap (proj R) :=
  congrArg (fun T => nerveMap (F ⋙ T)) ((at_labels R one).trans (choices_target R one).symm)

theorem comparison_at_labels :
    Matches (preArrow (s₁ J) (preArrow (nerveMap (paramFamily F))
      (homMk (ordinaryComparison φ).val)))
      (preArrow (choices₁ F) (preArrow (nerveMap (proj R)) (homMk (ordinaryComparison φ).val))) := by
  rw [pre_pre, pre_pre]
  exact Matches.change_pre (labels_projection F) _

section

variable {D : SSet.{1}} {q : X ⟶ D} {a b : K ⟶ X}

theorem pull_over (d : OverIdentity q a b) (p : Y ⟶ K) :
    preArrow p (homMk d.val) = homMk (d.pull p).val :=
  preArrow_edge p d.val (d.pull p).val rfl

end

/-- Cancel the inverse of the source comparison on the whole category of
resolutions. This calculation also applies to non-flat inputs. -/
theorem resolved_square {T V : Type} [CommRing T] [CommRing V] (f : T →+* V) :
    homMk (startEdge f).val ≫ preArrow (nerveMap (proj T)) (homMk (ordinaryComparison f).val) =
      preArrow (nerveMap (res T)) (homMk (resolvedEdge f).val) ≫
        preArrow (nerveMap (res T) ≫ nerveMap (goodOperators f)) (homMk (flatEdge V).val) ≫
          homMk (ordinaryAugmentEdge f).val := by
  rw [pull_over, pull_over, pull_over, ordinaryComparison_formula, IsIso.hom_inv_id_assoc]

end Masullo.Complete.EInfinity.AlgebraScalar
