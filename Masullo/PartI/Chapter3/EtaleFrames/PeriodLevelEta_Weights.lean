module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelEta_Algebra
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodWeight_Relative

/-!
# The weighted algebra of the actual cosimplicial diagram

Paper: Complete I.3.5.3.1, pp. 102–103. The weights are supported in nonpositive degrees. Their Hom complexes into a discrete diagram are nonnegative at every level.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Levels

open CategoryTheory Limits HomologicalComplex Masullo.ADII.Higher
open Masullo.ADII.Scholze RelativeAlgebra Masullo.ADII.Higher.Weighted

variable {R : Type} [CommRing R]
attribute [local instance] FintypeCat.fintype

local notation "F" => RelativeAlgebra.functor R
local notation "evalL" I:arg => (RelativeAlgebra.functor R) ⋙ SimplexWeights.coefficients I

theorem relative_nonnegative (A : SimplexCategory ⥤ CommAlgCat.{0} R)
    (I : FintypeCat.{0}) (i : ℤ) (hi : i < 0) :
    Subsingleton ((((F).obj A).level I).X i) := by
  obtain ⟨o,ho⟩ := levelPresentation R
  change Subsingleton ((((evalL I).obj A).X i))
  rw [ho I]
  let L := Cell.cellWeight R (o I)
  refine ⟨fun x y =>
    (singletonComponentEquiv ((RelativeAlgebra.modules R).obj A) L i).injective ?_⟩
  exact (L.isZero_of_isStrictlyLE 0 (-i) (by omega)).eq_of_src _ _

theorem relative_ready (μ : R) (A : SimplexCategory ⥤ CommAlgCat.{0} R)
    (hr : ∀ a, IsSMulRegular (A.obj a) μ) :
    Ready (R := CommRingCat.of R) μ ((F).obj A) :=
  fun I => ⟨level_regular A μ hr I,relative_nonnegative A I⟩

end Masullo.Complete.EInfinity.Levels
