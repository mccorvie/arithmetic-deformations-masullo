module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorIntersections_Tuple

/-!
# The label sets of Čech intersections

Paper: Complete I.3.5.3.1, pp. 102–103. A change of frames and a monotone map of ordinals act contravariantly on the finite label sets.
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

/-- Index set of the product of the terms of one Čech degree. -/
@[expose] def Label (D : Atlas × SimplexCategory) :=
  Fin (D.2.len + 1) → D.1.cover.ι

instance (D : Atlas × SimplexCategory) : Finite (Label D) :=
  inferInstanceAs (Finite (Fin (D.2.len + 1) → D.1.cover.ι))

/-- Parent tuple in the source of a change of cover and degree. -/
@[expose] def pull (f : D ⟶ E) (y : Label E) : Label D :=
  fun a => f.1.pick (y (f.2.toOrderHom a))

theorem pull_id (x : Label D) : pull (𝟙 D) x = x := rfl

theorem pull_comp (f : D ⟶ E) (g : E ⟶ F) (z : Label F) :
    pull (f ≫ g) z = pull f (pull g z) := rfl

/-- The actual principal open attached to a label. -/
@[expose] def openPiece (x : Label D) : Piece D.1.base :=
  D.1.cover.inter D.2.len x

end Tuple

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
