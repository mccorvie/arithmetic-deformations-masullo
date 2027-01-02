module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPrincipal_Product
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPrincipal_Cut

/-!
# Lifting a ring map after cutting the target

Paper: Complete I.3.5.3.1, pp. 102–103. Whenever the image of the source denominator divides the target
denominator, adding the images of the marked units suffices.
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

theorem simultaneous (f : R ⟶ S) (X : Piece R) (Y : Piece S) (h : f.hom.hom X.a ∣ Y.a) :
    ∃ P : Piece S, P.a = Y.a ∧ Over f X P ∧ Over (𝟙 S) Y P := by
  let u := X.factor (f ≫ Y.base) (unit_of_dvd f X.a Y h)
  refine ⟨Y.add (unitImage u.hom.hom X.frame.units), rfl, ⟨u, factor_base X _ _,
    Y.add_image (Y := X) u⟩, Y.add_over _⟩

theorem refinement (f : R ⟶ S) (X : Piece R) (Y : Piece S) :
    ∃ P : Piece S, P.a = Y.a * f.hom.hom X.a ∧ Over f X P ∧ Over (𝟙 S) Y P := by
  obtain ⟨P, e, hx, hy⟩ := simultaneous f X (Y.cut (f.hom.hom X.a)) (dvd_mul_left _ _)
  exact ⟨P, e, hx, (Y.cut_over _).before hy⟩

end Piece

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
