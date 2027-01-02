module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFactor_Cochains

/-!
# A functor on the arrow category

The map from the source and the projection to the target are both natural in arbitrary commutative squares.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.RelativeFlat

open CategoryTheory Limits CochainComplex HomologicalComplex Pretriangulated
open CochainComplex.HomComplex

variable (R : Type) [CommRing R]
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

variable {X Y X' Y' X'' Y'' : CochainComplex (ModuleCat.{0} R) ℤ}


/-- Functorial interpolating complex. -/
@[expose] def functor : Arrow Ch ⥤ Ch where
  obj t := object R t.hom
  map a := square R _ _ a.left a.right (Arrow.w a).symm
  map_id t := square_id R t.hom
  map_comp a b := (square_comp R _ _ _ _ _ (Arrow.w a).symm _ _ (Arrow.w b).symm).symm

/-- Include the source. -/
@[expose] def inclusion : Arrow.leftFunc ⟶ functor R where
  app t := left R t.hom
  naturality _ _ a := (left_natural R _ _ _ _ (Arrow.w a).symm).symm

/-- Project to the original target. -/
@[expose] def projection : functor R ⟶ Arrow.rightFunc where
  app t := proj R t.hom
  naturality _ _ a := proj_natural R _ _ _ _ (Arrow.w a).symm

end Masullo.Complete.EInfinity.RelativeFlat
