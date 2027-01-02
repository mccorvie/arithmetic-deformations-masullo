module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCovers_Joint

/-!
# Lifting a homomorphism from any prescribed cover

Paper: Complete I.3.5.3.1, pp. 102–103. After base change the marked covers need not be very small.
Intersect with a very small cover at the target and retain the original
integral units by adjoining their images.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal

open CategoryTheory
open scoped Classical
open VerySmallFrame

open Masullo.Foundations.ChartSite

variable {R S T : smoothZ.FullSubcategory}

namespace Cover

variable (f : R ⟶ S) (P : Cover R) (Q : Cover S)

/-- A common refinement of the given cover on the target and the inverse
image of a prescribed cover on the source. -/
@[expose] def change : Cover S where
  ι := Q.ι × P.ι
  piece k := Piece.change f (P.piece k.2) (Q.piece k.1)
  spans := by
    have h := span_product (fun i => (Q.piece i).a)
      (fun j => f.hom.hom (P.piece j).a) Q.spans (P.image_spans f)
    simp only [Piece.change_denominator]
    exact h

theorem change_source (k : (change f P Q).ι) :
    Piece.Over f (P.piece k.2) ((change f P Q).piece k) :=
  Piece.change_source

theorem change_target (k : (change f P Q).ι) :
    Piece.Over (𝟙 S) (Q.piece k.1) ((change f P Q).piece k) :=
  Piece.change_target

end Cover

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
