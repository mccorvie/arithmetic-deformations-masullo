module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFibreLimit_Evaluation

/-!
# The two methods of taking the limit

Paper: Complete I.3.5.3.1, pp. 102–103. The projection map on derived limits has the
ordinary limit comparison as its map on the units.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations.PrismaticSite
attribute [local instance] HasDerivedCategory.standard

namespace Labelled

variable {C : Type} [SmallCategory C] (P : Cᵒᵖ ⥤ Type)

variable (R : Type) [CommRing R]

local notation "I" => P.Elementsᵒᵖ
local notation "N" => (ModuleCat R : Type 2)
local notation "Z" => ComplexShape.up ℤ
local notation "B" => push P (D := (ModuleCat R : Type 2))
local notation "V" => Restriction.along R (projection P)
local notation "T(" J ")" => Restriction.total R J

attribute [local instance] additive limits
open Restriction

/-- Passage from product diagrams to the labelled factors. -/
@[expose] def compare (K : CochainComplex (I ⥤ N) ℤ) :
    (T(C)).obj ((gatherDegrees P R).obj K) ⟶ (T(I)).obj K :=
  Restriction.pull R (projection P) ((gatherDegrees P R).obj K) ≫
    (T(I)).map ((select P R).app K)

theorem compare_natural {K E : CochainComplex (I ⥤ N) ℤ} (f : K ⟶ E) :
    (T(C)).map ((gatherDegrees P R).map f) ≫ compare P R E =
      compare P R K ≫ (T(I)).map f := by
  unfold compare
  rw [← Category.assoc, pull_natural, Category.assoc, ← Functor.map_comp]
  exact (congrArg (_ ≫ ·) ((congrArg (T(I)).map ((select P R).naturality f)).trans
    ((T(I)).map_comp _ _))).trans (Category.assoc _ _ _).symm

/-- The ordinary comparison on complexes. -/
@[expose] def compareOrdinary (K : CochainComplex (I ⥤ N) ℤ) :
    (Restriction.ordinary R C).obj ((gatherDegrees P R).obj K) ⟶ (Restriction.ordinary R I).obj K :=
  Restriction.restrict R (projection P) ((gatherDegrees P R).obj K) ≫
    (Restriction.ordinary R I).map ((select P R).app K)

theorem compareOrdinary_inv (K : CochainComplex (I ⥤ N) ℤ) :
    IsIso (compareOrdinary P R K) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ fun n => ?_
  exact fromProducts_inv P (K.X n)

theorem unit_compare (K : CochainComplex (I ⥤ N) ℤ) :
    Restriction.unit R ((gatherDegrees P R).obj K) ≫ compare P R K =
      (Restriction.localize R).map (compareOrdinary P R K) ≫ Restriction.unit R K := by
  erw [compare, ← Category.assoc, unit_pull, Category.assoc, unit_natural, ← Category.assoc,
    ← Functor.map_comp]
  rfl

end Labelled

end Masullo.Complete.EInfinity.CechLimit
