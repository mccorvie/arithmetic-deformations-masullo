module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_UnaryMiddle
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_UnaryChoice

/-!
# The projected algebra map on the chosen K-flat source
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
open SSet.modelCategoryQuillen

theorem reads_first (φ : R →+* S) (F : J ⥤ ChainAlgebra R) (j : J) :
    Reads (at₀ j) (preArrow (choices₁ F)
      (preArrow (nerveMap (res R) ≫ nerveMap (goodOperators φ)) (homMk (flatEdge S).val)))
      (unaryTrivial (S := S) ((row R F ⋙ flat φ).obj j)) := by
  rw [← pre_pre (nerveMap (res R)) (nerveMap (goodOperators φ))]
  apply Reads.pre
  apply Reads.pre
  apply Reads.pre
  exact reads_flat S _

theorem reads_last (G : J ⥤ ChainAlgebra S) (j : J) :
    Reads (at₀ j) (postArrow (inOne S) (resolveMap G))
      (unaryResolution (S := S) ((ev S).obj (G.obj j))) := by
  refine Reads.of_matches (resolveMap_project G) ?_
  apply Reads.pre
  exact reads_resolution S _

namespace SemilinearChains

variable (t : SemilinearChains φ F G)

/-- The linear map on the chosen K-flat replacement. -/
@[expose] def atReplacement (j : J) :
    ((row R F ⋙ flat φ).obj j).obj ⟶ (ev S).obj (G.obj j) :=
  (Ext φ).map ((flatAugmentation R).app ((ev R).obj (F.obj j))) ≫ t.linear j Label.one.val

/-- Evaluate the projected algebra morphism on a parameter. The
resolution comparison on the target is still present. -/
theorem projected_value (j : J) :
    Reads (at₀ j)
      (postArrow (inOne S) (t.extended.family.onUnary ≫ resolveMap G))
      (unaryTrivial (S := S) ((row R F ⋙ flat φ).obj j) ≫
        (unaryAll S).map (t.atReplacement j)) := by
  obtain ⟨z, h, hz⟩ := t.extended.family.unary_middle
  refine Reads.of_matches h ?_
  erw [preArrow_comp, atReplacement, (unaryAll S).map_comp, ← Category.assoc (unaryTrivial _)]
  exact ((reads_first φ F j).comp (reads_augmentation φ F j)).comp
    (Reads.of_matches hz (t.reads_linear j))

end SemilinearChains

end Masullo.Complete.EInfinity.AlgebraScalar
