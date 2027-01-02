module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPrincipal_Projections

/-!
# Universal property of marked intersections

Paper: Complete I.3.5.3.1, pp. 102–103. A target restricts from the intersection precisely when it
restricts from both charts over the same ring homomorphism. This
statement allows repetitions in the Čech diagram.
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

variable {L M : Piece R}

theorem meet_images (u : (L.meet M).ring ⟶ Y.ring)
    (h : IntegralImages (left L M ≫ u) L.frame Y.frame)
    (k : IntegralImages (right L M ≫ u) M.frame Y.frame) :
    IntegralImages u (L.meet M).frame Y.frame :=
  pair_unit (a := L.a) (b := M.a) L.frame M.frame u.hom.hom Y.frame.units h k

theorem meet_lift (h : Over f L Y) (k : Over f M Y) : Over f (L.meet M) Y := by
  have hu : IsUnit ((f ≫ Y.base).hom.hom (L.meet M).a) := by
    change IsUnit ((f ≫ Y.base).hom.hom (L.a * M.a))
    rw [map_mul]
    exact h.unit.mul k.unit
  let u := (L.meet M).factor (f ≫ Y.base) hu
  have e : (L.meet M).base ≫ u = f ≫ Y.base := factor_base _ _ _
  refine ⟨u, e, meet_images u ?_ ?_⟩
  · have a : left L M ≫ u = h.map := by
      apply L.cancel
      rw [← Category.assoc, left_base, e, h.square]
    rw [a]
    exact h.images
  · have a : right L M ≫ u = k.map := by
      apply M.cancel
      rw [← Category.assoc, right_base, e, k.square]
    rw [a]
    exact k.images

theorem meet_iff : Over f (L.meet M) Y ↔ Over f L Y ∧ Over f M Y :=
  ⟨fun h => ⟨(meet_left L M).before h, (meet_right L M).before h⟩, fun h => meet_lift h.1 h.2⟩

end Piece

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
