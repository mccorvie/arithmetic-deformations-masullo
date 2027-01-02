module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_Augmentation
import Masullo.PartI.Chapter3.EtaleFrames.OperatorChoice_Contraction

/-!
# From derived to ordinary scalar extension

The comparison is defined on the whole category of operators of
complexes. Its pullback has the prescribed class for all resolutions
simultaneously. In particular this construction makes no flatness
assumption on the change of coefficients.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators SSet HomotopyCategory
open OperatorDescent Series OperatorRestriction OperatorTuples
open scoped Simplicial

attribute [local instance] CochainComplex.symmetricCategory

local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "good" T:max => OperatorTuples.flat T
local notation "res" T:max => goodSource (good T) (weak T)
local notation "pr" T:max => Series.projection (good T) (weak T)

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)

/-- The comparison can be chosen to give the specified transformation
on the resolution category. -/
theorem ordinaryComparison_exists :
    ∃ d : OverIdentity (derivedArity S)
      (localizeAll R ≫ (descent φ).map) (nerveMap (ordinaryOperators φ) ≫ localizeAll S),
      homMk (d.pull (nerveMap (pr R))).val = homMk (onResolutions φ).val := by
  obtain ⟨d, hd, he⟩ := Strings.lift_vertical (pr R)
    (localizeAll R ≫ (descent φ).map) (nerveMap (ordinaryOperators φ) ≫ localizeAll S)
    (Series.contractions (project R) (G := good R) (weak_laws R) (fun _ => steps R))
    (derivedArity S) (onResolutions φ).val (onResolutions φ).over
  exact ⟨⟨d, he⟩, hd⟩

/-- The natural map from derived to ordinary scalar extension on the
original complexes, respecting every arity and operation. -/
def ordinaryComparison : OverIdentity (derivedArity S)
    (localizeAll R ≫ (descent φ).map) (nerveMap (ordinaryOperators φ) ≫ localizeAll S) :=
  (ordinaryComparison_exists φ).choose

theorem ordinaryComparison_pull :
    homMk ((ordinaryComparison φ).pull (nerveMap (pr R))).val =
      homMk (onResolutions φ).val :=
  (ordinaryComparison_exists φ).choose_spec

attribute [local instance] startEdge_iso

/-- The precise composite after pulling back to all resolutions. Only
the resolution comparison at the source is inverted. -/
theorem ordinaryComparison_formula :
    homMk ((ordinaryComparison φ).pull (nerveMap (pr R))).val =
      inv (homMk (startEdge φ).val) ≫
      homMk ((resolvedEdge φ).pull (nerveMap (res R))).val ≫
      homMk ((flatEdge S).pull (nerveMap (res R) ≫ nerveMap (goodOperators φ))).val ≫
      homMk (ordinaryAugmentEdge φ).val := by
  rw [ordinaryComparison_pull]
  unfold onResolutions
  rw [OverIdentity.comp_map, OverIdentity.reverse_map, OverIdentity.comp_map,
    OverIdentity.comp_map]

end Masullo.Complete.EInfinity.AlgebraScalar
