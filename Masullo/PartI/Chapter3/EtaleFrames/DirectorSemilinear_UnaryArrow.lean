module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_ModuleStep
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalTuple_Change

/-!
# The underlying coherent arrow with fixed source and target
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

theorem preArrow_iso (p : Y ⟶ K) {a b : K ⟶ X} (f : H(a) ⟶ H(b)) (h : IsIso f) :
    IsIso (preArrow p f) :=
  (preIso p (asIso f)).isIso_hom

theorem postArrow_iso (p : X ⟶ Y) {a b : K ⟶ X} (f : H(a) ⟶ H(b)) (h : IsIso f) :
    IsIso (postArrow p f) :=
  (postIso p (asIso f)).isIso_hom

theorem labelMap_iso (F : J ⥤ ChainAlgebra R) : IsIso (labelMap F) :=
  preArrow_iso _ _ (Explicit.realize R).choose_spec.1.isIso_homotopyCategoryHomMk

theorem resolveMap_iso (F : J ⥤ ChainAlgebra R) : IsIso (resolveMap F) :=
  preArrow_iso _ _ (Explicit.resolve R).choose_spec.1.isIso_homotopyCategoryHomMk

theorem moduleStep_iso (φ : R →+* S) (F : J ⥤ ChainAlgebra R) : IsIso (moduleStep φ F) :=
  preArrow_iso _ _ (module_edge φ).choose_spec.1.isIso_homotopyCategoryHomMk

theorem sourceSteps_iso (φ : R →+* S) (F : J ⥤ ChainAlgebra R) : IsIso (sourceSteps φ F) := by
  have := postArrow_iso (modules φ) _ (resolveMap_iso F)
  have := postArrow_iso (modules φ) _ (labelMap_iso F)
  unfold sourceSteps labelExtended
  infer_instance

theorem targetSteps_iso (G : J ⥤ ChainAlgebra S) : IsIso (targetSteps G) := by
  have hr := resolveMap_iso G
  have hl := labelMap_iso G
  exact (asIso (resolveMap G) ≪≫ asIso (labelMap G)).isIso_hom

attribute [local instance] moduleStep_iso targetSteps_iso sourceSteps_iso

/-- The two choices of presentation at the source agree by the
restricted descent equivalence. -/
@[expose] def sourceIdentification (φ : R →+* S) (F : J ⥤ ChainAlgebra R) :
    H(lower (row R F ⋙ flat φ) ≫ onSingleton S) ≅
      H((paramAlgebra F ≫ extend φ) ≫ U S) :=
  (asIso (moduleStep φ F)).symm ≪≫ asIso (sourceSteps φ F)

namespace SemilinearFamily

variable (u : SemilinearFamily φ F G)

/-- The algebra arrow on the underlying singleton diagrams, in the
resolution of the source and functorial replacement of the target. -/
@[expose] def onUnary :
    H(lower (row R F ⋙ flat φ) ≫ onSingleton S) ⟶
      H(nerveMap G ≫ lower (ev S) ≫ toSingleton S) :=
  (sourceIdentification φ F).hom ≫ postArrow (U S) (homMk u.algebra) ≫
    (asIso (targetSteps G)).inv

private theorem unary_cancel {B : Type*} [Category* B] {a b c d e : B}
    (l : a ⟶ b) (m : a ⟶ c) (n : c ⟶ d) (r : e ⟶ d) [IsIso l] [IsIso r] :
    l ≫ (((asIso l).inv ≫ m) ≫ n ≫ (asIso r).inv) ≫ r = m ≫ n := by
  simp only [asIso_inv, Category.assoc, IsIso.inv_hom_id, Category.comp_id, IsIso.hom_inv_id_assoc]

theorem unary_relation :
    moduleStep φ F ≫ u.onUnary ≫ resolveMap G ≫ labelMap G =
      sourceSteps φ F ≫ postArrow (U S) (homMk u.algebra) := by
  change moduleStep φ F ≫ u.onUnary ≫ targetSteps G = _
  exact unary_cancel _ _ _ _

end SemilinearFamily

end Masullo.Complete.EInfinity.AlgebraScalar
