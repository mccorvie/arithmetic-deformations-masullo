module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFactor_Functor

/-!
# K-flatness of the interpolating complex

Both direct sums and the mapping cone give degreewise split sequences. Only the source of the original map is required to be K-flat.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.RelativeFlat

open CategoryTheory Limits CochainComplex HomologicalComplex Pretriangulated
open CochainComplex.HomComplex

variable (R : Type) [CommRing R]
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

variable {X Y X' Y' X'' Y'' : CochainComplex (ModuleCat.{0} R) ℤ}

theorem biprod_flat (hX : X.KFlat) (hY : Y.KFlat) : (X ⊞ Y).KFlat := by
  let s := ShortComplex.Splitting.ofHasBinaryBiproduct X Y
  exact (KFlat.kFlat_two_out_of_three_of_degreewiseSplit _
    (fun n => s.map (HomologicalComplex.eval _ _ n))).2.1 hX hY

theorem cone_flat (f : X ⟶ Y) (hX : X.KFlat) (hY : Y.KFlat) :
    (mappingCone f).KFlat := by
  exact (KFlat.kFlat_two_out_of_three_of_degreewiseSplit
    (mappingCone.triangleRotateShortComplex f)
    (mappingCone.triangleRotateShortComplexSplitting f)).2.1 hY
      (KFlat.kFlat_shift X hX (1 : ℤ))

theorem object_flat (f : X ⟶ Y) (hX : X.KFlat) : (object R f).KFlat :=
  cone_flat R _ (resolution_flat R X) (biprod_flat R hX (resolution_flat R Y))

end Masullo.Complete.EInfinity.RelativeFlat
