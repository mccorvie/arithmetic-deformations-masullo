module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_UnaryChoice
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUnmarked_Marked

/-!
# Removing the target resolution via the K-flat counit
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
theorem tupleComparison_iso (S : CommRingCat.{0}) : IsIso (tupleComparison S) := by
  have h := Strings.readMap_iso (resolutionEdge S).val (resolutionEdge_equiv S)
  unfold tupleComparison
  infer_instance

theorem unaryResolution_iso (x : Ch S) : IsIso (unaryResolution (S := S) x) := by
  have h := tupleComparison_iso S
  exact NatIso.isIso_app_of_isIso _ _

theorem unaryTrivial_iso (x : Flat S) : IsIso (unaryTrivial (S := S) x) := by
  have h := tupleComparison_iso S
  exact NatIso.isIso_app_of_isIso _ _

theorem unary_counit_iso (x : Flat S) :
    IsIso ((unaryFlat S).map ((flatCounit S).app x)) := by
  have ht := unaryTrivial_iso (S := S) x
  have hu := unaryResolution_iso (S := S) x.obj
  have he := unaryResolution_counit (S := S) x
  have eqn : (unaryFlat S).map ((flatCounit S).app x) =
      unaryResolution (S := S) x.obj ≫ inv (unaryTrivial (S := S) x) := by
    rw [← he, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [eqn]
  infer_instance

/-- The arrow on localized K-flat tuples associated to a map from
a K-flat complex to an arbitrary complex. -/
@[expose] def unaryArrow (x : Flat S) {y : Ch S} (f : x.obj ⟶ y) :
    (unaryFlat S).obj x ⟶ (unaryFlat S).obj ((Repl S).obj y) :=
  have := unary_counit_iso (S := S) x
  inv ((unaryFlat S).map ((flatCounit S).app x)) ≫ (unaryFlat S).map ((Repl S).map f)

private theorem unary_cancel_right {B : Type*} [Category* B] {a b c d e : B}
    {p : a ⟶ b} [IsIso p] {v : b ⟶ c} {q : a ⟶ d} {w : d ⟶ e}
    {t : c ⟶ e} {r : a ⟶ c} (h : q ≫ w = r ≫ t) (l : p ≫ v = r) :
    (inv p ≫ q) ≫ w = v ≫ t := by
  rw [Category.assoc, h, ← l, Category.assoc p, IsIso.inv_hom_id_assoc]

theorem unaryArrow_resolve (x : Flat S) {y : Ch S} (f : x.obj ⟶ y) :
    unaryArrow (S := S) x f ≫ unaryResolution (S := S) y =
      unaryTrivial (S := S) x ≫ (unaryAll S).map f := by
  have := unary_counit_iso (S := S) x
  exact unary_cancel_right (unaryResolution_natural (S := S) f)
    (unaryResolution_counit (S := S) x)

end Masullo.Complete.EInfinity.AlgebraScalar
