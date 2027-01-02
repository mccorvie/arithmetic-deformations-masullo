module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorIntersections_Category
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCovers_Projection

/-!
# The actual ring diagram of framed intersections

Paper: Complete I.3.5.3.1, pp. 102–103. Maps are restrictions of the given base ring map to principal localizations, and preserve the listed integral units.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal

open CategoryTheory
open scoped Classical
open VerySmallFrame

open Masullo.Foundations.ChartSite
open scoped Simplicial

namespace Tuple
variable {D E F : Atlas × SimplexCategory}

namespace Factor
variable {X Y Z : Factor}

/-- Localizations associated with the intersections and their canonical transition maps. -/
@[expose] def rings : Factor ⥤ smoothZ.FullSubcategory where
  obj X := (openPiece X.label).ring
  map f := (selected f).map
  map_id X := Piece.map_ident (openPiece X.label)
  map_comp f g := (selected f).map_comp (selected g)

/-- Every intersection is framed, even if its completion is zero. -/
@[expose] def frames (X : Factor) : VerySmallFrame (rings.obj X).obj :=
  (openPiece X.label).frame

theorem images (f : X ⟶ Y) :
    IntegralImages (rings.map f) (frames X) (frames Y) :=
  (selected f).images

/-- The smooth base underneath each labelled intersection. -/
@[expose] def bases : Factor ⥤ smoothZ.FullSubcategory :=
  project ⋙ CategoryTheory.Prod.fst _ _ ⋙ Atlas.underlying

/-- Augmentation, using the actual principal localization maps. -/
@[expose] def baseMap : bases ⟶ rings where
  app X := (openPiece X.label).base
  naturality _ _ f := (selected f).square.symm

end Factor

end Tuple

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
