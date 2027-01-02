module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorIntersections_Restrict

/-!
# The category of Čech factors

Paper: Complete I.3.5.3.1, pp. 102–103. Elements of the contravariant family of label sets form a category in the direction of restriction on rings.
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

instance : SmallCategory Factor where
  Hom := Change
  id X := ⟨𝟙 X.index, rfl⟩
  comp f g := ⟨f.move ≫ g.move, by rw [pull_comp, g.selects, f.selects]⟩
  id_comp f := Change.ext (Category.id_comp f.move)
  comp_id f := Change.ext (Category.comp_id f.move)
  assoc f g h := Change.ext (Category.assoc f.move g.move h.move)

/-- Forget only the label of an intersection. -/
@[expose] def project : Factor ⥤ Atlas × SimplexCategory where
  obj X := X.index
  map f := f.move
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Distinguished arrow ending at a prescribed factor in the target. -/
@[expose] def arrow (f : D ⟶ E) (y : Label E) :
    (⟨D, pull f y⟩ : Factor) ⟶ ⟨E, y⟩ :=
  ⟨f, rfl⟩

theorem selected (f : X ⟶ Y) :
    Piece.Over f.move.1.ring (openPiece X.label) (openPiece Y.label) :=
  of_selects f.selects

end Factor

end Tuple

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
