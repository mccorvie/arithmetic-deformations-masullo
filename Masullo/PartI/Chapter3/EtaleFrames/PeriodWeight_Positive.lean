module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodWeight_Relative
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodImage_Bar

/-!
# From a cosimplicial image quotient to the positive image test

Paper: Complete I.3.5.3.1, pp. 102–103. A degreewise algebra quotient that detects divisibility passes to the strict Barratt–Eccles comparison.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage.Residue

open CategoryTheory Limits HomologicalComplex

variable {R : Type} [CommRing R]

open Masullo.ADII.Higher Masullo.ADII.Higher.Weighted Masullo.ADII.Scholze
open RelativeAlgebra
attribute [local instance] FintypeCat.fintype

variable {A B D : SimplexCategory ⥤ CommAlgCat.{0} R}
local notation "F" => RelativeAlgebra.functor R
local notation "U" => RelativeAlgebra.modules R
local notation "bR" => CommRingCat.of R
local notation "Real" => realizationBEFunctor (CommRingCat.of R)

/-- The exactness hypothesis concerns the realization of the image quotient,
not exactness of the degreewise image of the realized comparison. -/
theorem positive_of_quotient (μ : R) (f : A ⟶ B) (π : A ⟶ D) (n : ℤ) (hn : 0 < n+1)
    (h : ∀ s, Detect (μ^(n+1).toNat) (((U).map f).app s) (((U).map π).app s))
    (hπ : ∀ s, Function.Surjective (((U).map π).app s).hom)
    (hv : ((InjectionBar.realization (bR)).obj ((F).obj D)).ExactAt (n+1)) :
    Nonempty (PositiveImage (S := bR) μ (((F) ⋙ Real).map f) n) := by
  exact ⟨barPositive μ ((F).map f) ((F).map π) n hn
    (fun I i hi => level_detect h I i hi)
    (fun I i hi => level_onto hπ I i hi)
    (fun I => level_lift hπ I n hn) hv⟩
end Masullo.Complete.EInfinity.BEDecalage.Residue
