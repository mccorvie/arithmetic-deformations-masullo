module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_Labels
import Masullo.PartI.Chapter3.EtaleFrames.OperatorPositive

/-!
# Descent of a semilinear family

Start with the actual ordinary operator transformation, over the
identity on the underlying finite pointed sets. Descend its composite
with the derived comparison over the entire category of labels.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators SSet HomotopyCategory
open Masullo.ADII.Higher OperatorDescent OperatorLabels OperatorTuples
open scoped Simplicial CategoryTheory.Prod

attribute [local instance] CochainComplex.symmetricCategory
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "L" => positive.FullSubcategory
local notation "B" => (FinPointed : Type 1)
local notation "Ch" T:max => CochainComplex (ModuleCat T : Type 1) ℤ

variable {R S : CommRingCat.{0}} {J : Type 1} [SmallCategory J]

variable (φ : R →+* S) (F : J ⥤ ChainAlgebra R) (G : J ⥤ ChainAlgebra S)
local notation "pr" => Union.withParam OperatorLabels.arity J

/-- Semilinearity on the ordinary diagram, at every positive label. -/
structure SemilinearFamily where
  map : paramFamily F ⋙ ordinaryOperators φ ⟶ paramFamily G
  arity : ∀ c, OverId (project S) (map.app c)

namespace SemilinearFamily

variable {φ F G} (u : SemilinearFamily φ F G)

attribute [local instance] paramExtended_iso

/-- First localize the given ordinary transformation on operator families. -/
@[expose] def ordinary :
    OverIdentity (derivedArity S)
      (nerveMap (paramFamily F) ≫ nerveMap (ordinaryOperators φ) ≫ localizeAll S)
      (nerveMap (paramFamily G) ≫ localizeAll S) :=
  OverIdentity.ofTransformation (localizeAll S) (project S) (localizeAll_over S)
    u.map u.arity

/-- The transformation after pullback to the category of labels. -/
@[expose] def labelled :
    OverIdentity (derivedArity S)
      (nerveMap (pr) ≫ paramRealize F ≫ (descent φ).map)
      (nerveMap (pr) ≫ paramRealize G) :=
  (paramExtended F φ).reverse.comp
    (((ordinaryComparison φ).pull (nerveMap (paramFamily F))).comp
      (u.ordinary.comp (paramEdge G)))

/-- Every such transformation lifts to the realized families. -/
theorem exists_operators :
    ∃ d : OverIdentity (derivedArity S)
      (paramRealize F ≫ (descent φ).map) (paramRealize G),
      homMk (d.pull (nerveMap (pr))).val = homMk u.labelled.val := by
  obtain ⟨d, hd, he⟩ := Strings.lift_vertical (pr)
    (paramRealize F ≫ (descent φ).map) (paramRealize G)
    (OperatorLabels.contractions_param J) (derivedArity S) u.labelled.val u.labelled.over
  exact ⟨⟨d, he⟩, hd⟩

/-- The transformation on the realized operators without auxiliary labels. -/
def operators : OverIdentity (derivedArity S)
    (paramRealize F ≫ (descent φ).map) (paramRealize G) :=
  u.exists_operators.choose

/-- Calculation in the homotopy category with the specified ordinary
transformation, simultaneously for the whole diagram. -/
theorem operators_formula :
    homMk (u.operators.pull (nerveMap (pr))).val =
      inv (homMk (paramExtended F φ).val) ≫
      homMk ((ordinaryComparison φ).pull (nerveMap (paramFamily F))).val ≫
      homMk u.ordinary.val ≫ homMk (paramEdge G).val := by
  rw [show homMk (u.operators.pull (nerveMap (pr))).val =
    homMk u.labelled.val from u.exists_operators.choose_spec]
  unfold labelled
  rw [OverIdentity.comp_map, OverIdentity.reverse_map,
    OverIdentity.comp_map, OverIdentity.comp_map]

end SemilinearFamily

end Masullo.Complete.EInfinity.AlgebraScalar
