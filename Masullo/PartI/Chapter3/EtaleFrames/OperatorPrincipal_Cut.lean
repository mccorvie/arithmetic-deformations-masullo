module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPrincipal_Restriction
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCharts_Pair

/-!
# Refining a marked chart by a denominator or by extra units

Paper: Complete I.3.5.3.1, pp. 102–103. A principal restriction of a very small chart remains very small.
Enlarging the list of integral units leaves the localization unchanged.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal

open CategoryTheory
open scoped Classical
open VerySmallFrame

open Masullo.Foundations.ChartSite

variable {R S T : smoothZ.FullSubcategory}

namespace Piece
variable {X : Piece R} {Y : Piece S} {Z : Piece T} {f : R ⟶ S} {g : S ⟶ T}

variable (X) (t : R.obj)

/-- Further principal restriction. -/
@[expose] def cut : Piece R :=
  ⟨X.a * t, VerySmallFrame.intersection (f := X.a) X.frame t⟩

theorem cut_over : Over (𝟙 R) X (X.cut t) := by
  refine ⟨smoothIntersectionMap R X.a t,
    (smoothPrincipalMap_intersection R X.a t).trans (Category.id_comp _).symm, ?_⟩
  intro u hu
  exact VerySmallFrame.intersection_units (f := X.a) X.frame t (unitImage_mem _ hu)

/-- Enlarge the selected units without changing the principal open. -/
@[expose] def add (U : Finset X.ring.objˣ) : Piece R :=
  ⟨X.a, Marked.enlargeFrame (E := X.ring) X.frame U⟩

theorem add_over (U : Finset X.ring.objˣ) : Over (𝟙 R) X (X.add U) := by
  refine ⟨𝟙 _, (Category.comp_id _).trans (Category.id_comp _).symm, ?_⟩
  intro _ h
  exact Finset.mem_union_left _ h

theorem add_image (u : Y.ring ⟶ X.ring) :
    IntegralImages u Y.frame (X.add (unitImage u.hom.hom Y.frame.units)).frame :=
  fun _ h => Finset.mem_union_right _ (unitImage_mem _ h)

end Piece

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
