module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_Resolutions
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_Transformation

/-!
# The comparison over all choices of resolution

The last step is the scalar extension of each augmentation. No flatness
is required of the change of rings, so this step is used as a map.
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

/-- The scalar extension of the chosen resolution comparison. -/
@[expose] def startEdge :
    OverIdentity (derivedArity S)
      (nerveMap (res R) ≫ localizeFlat R ≫ (descent φ).map)
      (nerveMap (pr R) ≫ localizeAll R ≫ (descent φ).map) :=
  (resolutionEdge R).push (descent φ).map (descent φ).over

theorem startEdge_iso : IsIso (homMk (startEdge φ).val) := by
  apply (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).mp
  exact (Edge.isEquivalence_ofEq_iff
      (Rigid.post_vertex (descent φ).map (nerveMap (res R) ≫ localizeFlat R))
      (Rigid.post_vertex (descent φ).map (nerveMap (pr R) ≫ localizeAll R))).mpr
    ((resolutionEdge_equiv R).map ((ihom _).map (descent φ).map))

/-- The natural transformation on ordinary operators given by the
scalar extensions of the resolution arrows. -/
@[expose] def ordinaryAugment :
    (res R) ⋙ goodOperators φ ⋙ (good S).ι ⟶ (pr R) ⋙ ordinaryOperators φ :=
  CategoryTheory.Functor.whiskerRight (Series.augment (good R) (weak R)) (ordinaryOperators φ)

theorem ordinaryAugment_over (c : Choice (good R) (weak R)) :
    OverId (project S) ((ordinaryAugment φ).app c) :=
  over_weak R c.weak

/-- Localizing the ordinary augmentations keeps all the simplices of
the strict natural transformation. -/
@[expose] def ordinaryAugmentEdge :
    OverIdentity (derivedArity S)
      (nerveMap (res R) ≫ nerveMap (goodOperators φ) ≫ nerveMap (good S).ι ≫ localizeAll S)
      (nerveMap (pr R) ≫ nerveMap (ordinaryOperators φ) ≫ localizeAll S) :=
  OverIdentity.ofTransformation (localizeAll S) (project S) (localizeAll_over S)
    (ordinaryAugment φ) (ordinaryAugment_over φ)

attribute [local instance] startEdge_iso

/-- Compute the comparison first on the category of resolutions. -/
@[expose] def onResolutions :
    OverIdentity (derivedArity S)
      (nerveMap (pr R) ≫ localizeAll R ≫ (descent φ).map)
      (nerveMap (pr R) ≫ nerveMap (ordinaryOperators φ) ≫ localizeAll S) :=
  (startEdge φ).reverse.comp (((resolvedEdge φ).pull (nerveMap (res R))).comp
    (((flatEdge S).pull (nerveMap (res R) ≫ nerveMap (goodOperators φ))).comp
      (ordinaryAugmentEdge φ)))

end Masullo.Complete.EInfinity.AlgebraScalar
