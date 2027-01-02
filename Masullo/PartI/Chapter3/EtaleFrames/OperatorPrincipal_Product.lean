module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPrincipal_Restriction

/-!
# The universal property over a base ring map

Paper: Complete I.3.5.3.1, pp. 102–103. We express restriction to a principal open as the invertibility
of the source denominator on the target. The condition is stable under
multiplication and repeated labels.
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

/-- The ring map from a principal open defined by inversion in the target. -/
@[expose] def factor (X : Piece R) (u : R ⟶ S) (h : IsUnit (u.hom.hom X.a)) :
    X.ring ⟶ S :=
  ObjectProperty.homMk (CommRingCat.ofHom
    (IsLocalization.Away.lift X.a h : Localization.Away X.a →+* S.obj))

theorem factor_base (X : Piece R) (u : R ⟶ S) (h : IsUnit (u.hom.hom X.a)) :
    X.base ≫ X.factor u h = u := by
  apply ObjectProperty.hom_ext
  apply CommRingCat.hom_ext
  exact IsLocalization.Away.lift_comp (S := Localization.Away X.a) X.a h

theorem base_unit (X : Piece R) : IsUnit (X.base.hom.hom X.a) :=
  IsLocalization.Away.algebraMap_isUnit (S := Localization.Away X.a) X.a

theorem Over.unit (h : Over f X Y) : IsUnit ((f ≫ Y.base).hom.hom X.a) := by
  rw [← h.square]
  exact X.base_unit.map h.map.hom.hom

theorem unit_of_dvd (f : R ⟶ S) (a : R.obj) (Y : Piece S) (h : f.hom.hom a ∣ Y.a) :
    IsUnit ((f ≫ Y.base).hom.hom a) :=
  isUnit_of_dvd_unit (map_dvd Y.base.hom.hom h) Y.base_unit

end Piece

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
