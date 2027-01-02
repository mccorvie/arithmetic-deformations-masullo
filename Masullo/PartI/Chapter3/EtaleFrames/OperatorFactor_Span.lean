module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import StacksFrontier.Homology.KFlat.Closure

public import Masullo.PartI.Chapter3.EtaleFrames.DerivedCAlgEndpoint_Operators

/-!
# A span comparing a map with the functorial flat resolution

Mapping cones on these spans give functorial relative K-flat resolutions.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.RelativeFlat

open CategoryTheory Limits CochainComplex HomologicalComplex Pretriangulated
open CochainComplex.HomComplex

variable (R : Type) [CommRing R]
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ


/-- The chosen functorial replacement on ordinary complexes. -/
@[expose] def resolution : Ch ⥤ Ch := flatReplacement R ⋙ (flatCochains R).ι

/-- The augmentation on ordinary complexes. -/
@[expose] def aug : resolution R ⟶ 𝟭 Ch := flatAugmentation R

theorem resolution_flat (X : Ch) : ((resolution R).obj X).KFlat :=
  ((flatReplacement R).obj X).property

theorem aug_quasi (X : Ch) : QuasiIso ((aug R).app X) :=
  flatAugmentation_quasiIso R X

variable {X Y : CochainComplex (ModuleCat.{0} R) ℤ}

/-- Relation equating the resolution of the source on the two legs of the span. -/
@[expose] def relation (f : X ⟶ Y) :
    (resolution R).obj X ⟶ X ⊞ (resolution R).obj Y :=
  biprod.lift ((aug R).app X) (- (resolution R).map f)

/-- The map to the original target agrees on the span. -/
@[expose] def cofork (f : X ⟶ Y) : X ⊞ (resolution R).obj Y ⟶ Y :=
  biprod.desc f ((aug R).app Y)

theorem relation_fst (f : X ⟶ Y) : relation R f ≫ biprod.fst = (aug R).app X :=
  biprod.lift_fst _ _

theorem relation_snd (f : X ⟶ Y) : relation R f ≫ biprod.snd = - (resolution R).map f :=
  biprod.lift_snd _ _

end Masullo.Complete.EInfinity.RelativeFlat
