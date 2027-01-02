module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorIntersections_Morphism

/-!
# Every change of an intersection is an admissible framed map

Paper: Complete I.3.5.3.1, pp. 102–103. The monotone indexing map can skip or repeat entries. No distinctness or nonemptiness of the open subsets is needed.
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

theorem restrict (f : D ⟶ E) (y : Label E) :
    Piece.Over f.1.ring (openPiece (pull f y)) (openPiece y) := by
  apply (D.1.cover.inter_iff D.2.len (pull f y)).mpr
  intro a
  exact (f.1.restricts _).after (E.1.cover.component E.2.len y (f.2.toOrderHom a))

theorem of_selects {x : Label D} {y : Label E} {f : D ⟶ E} (h : pull f y = x) :
    Piece.Over f.1.ring (openPiece x) (openPiece y) := by
  subst x
  exact restrict f y

/-- One of the factors in a specified Čech degree of a specified cover. -/
structure Factor where
  index : Atlas × SimplexCategory
  label : Label index

namespace Factor

/-- The choice of a parent in each coordinate of a term. -/
@[ext] structure Change (X Y : Factor) where
  move : X.index ⟶ Y.index
  selects : pull move Y.label = X.label

end Factor

end Tuple

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
