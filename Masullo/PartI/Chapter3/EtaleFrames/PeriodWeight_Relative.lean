module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodWeight_Cells
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeAlgebra

/-!
# Level tests on the relative algebra

Paper: Complete I.3.5.3.1, pp. 102–103. The weight presentation is used simultaneously for both maps and the target differential.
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
local notation "evalL" I:arg => (RelativeAlgebra.functor R) ⋙
  SimplexWeights.coefficients I

theorem level_detect {r : R} {f : A ⟶ B} {π : A ⟶ D}
    (h : ∀ s, Detect r (((U).map f).app s) (((U).map π).app s))
    (I : FintypeCat.{0}) (n : ℤ) (hn : 0 < n) :
    Detect r ((((F).map f).app I).f n) ((((F).map π).app I).f n) := by
  obtain ⟨o,ho⟩ := levelPresentation R
  change Detect r (((evalL I).map f).f n) (((evalL I).map π).f n)
  rw [ho I]
  exact cell_detect (o I) h n hn

theorem level_onto {π : A ⟶ D} (hπ : ∀ s, Function.Surjective (((U).map π).app s).hom)
    (I : FintypeCat.{0}) (n : ℤ) (hn : 0 < n) :
    Function.Surjective ((((F).map π).app I).f n).hom := by
  obtain ⟨o,ho⟩ := levelPresentation R
  change Function.Surjective (((evalL I).map π).f n).hom
  rw [ho I]
  exact cell_onto (o I) hπ n hn

theorem level_lift {π : A ⟶ D} (hπ : ∀ s, Function.Surjective (((U).map π).app s).hom)
    (I : FintypeCat.{0}) (n : ℤ) (hn : 0 < n+1) :
    LiftBoundaries ((((F).map π).app I).f n) ((((F).obj D).level I).d n (n+1)) := by
  obtain ⟨o,ho⟩ := levelPresentation R
  change LiftBoundaries (((evalL I).map π).f n) (((evalL I).obj D).d n (n+1))
  rw [ho I]
  exact cell_lift (o I) hπ n hn
end Masullo.Complete.EInfinity.BEDecalage.Residue
