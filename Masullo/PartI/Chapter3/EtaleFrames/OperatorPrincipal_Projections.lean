module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPrincipal_Coordinates
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPrincipal_Product

/-!
# Projection maps on both factors of a marked intersection

Paper: Complete I.3.5.3.1, pp. 102–103. The ring maps are the two localization maps and the marking
is exactly the union of their images.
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

variable (L M : Piece R)

/-- The intersection with the common marking. -/
@[expose] def meet : Piece R :=
  ⟨L.a * M.a, pairFrame (a := L.a) (b := M.a) L.frame M.frame⟩

/-- Restriction to the intersection from the left. -/
@[expose] def left : L.ring ⟶ (L.meet M).ring :=
  ObjectProperty.homMk (CommRingCat.ofHom (fst L.a M.a))

/-- Restriction to the intersection from the right. -/
@[expose] def right : M.ring ⟶ (L.meet M).ring :=
  ObjectProperty.homMk (CommRingCat.ofHom (snd L.a M.a))

theorem left_base : L.base ≫ left L M = (L.meet M).base :=
  smoothPrincipalMap_intersection R L.a M.a

theorem right_base : M.base ≫ right L M = (L.meet M).base := by
  apply ObjectProperty.hom_ext
  apply CommRingCat.hom_ext
  exact RingHom.ext (fun x => snd_base (a := L.a) (b := M.a) x)

theorem meet_left : Over (𝟙 R) L (L.meet M) := by
  refine ⟨left L M, (left_base L M).trans (Category.id_comp _).symm, ?_⟩
  intro u hu
  exact first_mem (a := L.a) (b := M.a) L.frame M.frame (unitImage_mem _ hu)

theorem meet_right : Over (𝟙 R) M (L.meet M) := by
  refine ⟨right L M, (right_base L M).trans (Category.id_comp _).symm, ?_⟩
  intro u hu
  exact second_mem (a := L.a) (b := M.a) L.frame M.frame (unitImage_mem _ hu)

end Piece

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
