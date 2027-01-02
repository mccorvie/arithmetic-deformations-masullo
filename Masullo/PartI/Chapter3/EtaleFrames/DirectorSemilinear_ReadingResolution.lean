module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_ReadingLinear
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUnmarked_Markings

/-!
# Naturality of the chosen localization in a resolution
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
open AlgebraRoof.Family

theorem Reads.readMap {C : Type 1} [SmallCategory C] {p q : nerve C ⟶ X}
    (e : Edge pt(p) pt(q)) (i : C) :
    Reads (at₀ i) (homMk e) ((Strings.readMap e).app i) := by
  unfold Reads
  erw [Strings.readMap, Functor.whiskerLeft_app, CAlgEndpoint.transform_app]
  exact Reads.edge e (CAlgEndpoint.component e (at₀ i))
    (CAlgEndpoint.component_edge e (at₀ i)).symm

/-- The tuple comparison as a natural transformation on the category of
resolutions. Its components retain the original chosen edges. -/
@[expose] def tupleComparison (S : CommRingCat.{0}) :
    res S ⋙ DFlat S ⟶ proj S ⋙ DAll S :=
  eqToHom (read_pre _ _).symm ≫ Strings.readMap (resolutionEdge S).val ≫
    eqToHom (read_pre _ _)

theorem reads_resolution (S : CommRingCat.{0}) (c : Choice (OperatorTuples.flat S) (weak S)) :
    Reads (at₀ c) (homMk (resolutionEdge S).val) ((tupleComparison S).app c) := by
  unfold Reads
  rw [tupleComparison, NatTrans.comp_app, NatTrans.comp_app, eqToHom_app,
    eqToHom_app, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
  exact Reads.readMap _ _

theorem reads_flat (S : CommRingCat.{0}) (c : (OperatorTuples.flat S).FullSubcategory) :
    Reads (at₀ c) (homMk (flatEdge S).val)
      ((tupleComparison S).app ((trivialResolution S).obj c)) := by
  refine Reads.of_matches ?_ (Reads.pre (trivialResolution S) c
    (reads_resolution S ((trivialResolution S).obj c)))
  apply Matches.symm
  apply Matches.pre
  unfold flatEdge
  erw [OverIdentity.cast_val]
  rfl

end Masullo.Complete.EInfinity.AlgebraScalar
