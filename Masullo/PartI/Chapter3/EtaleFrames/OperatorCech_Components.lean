module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorIntersections_Ring
public import Masullo.PartI.Chapter1.TaylorModel.Totalization.Products

/-!
# Strict products of the Čech factors

Paper: Complete I.3.5.3.1, pp. 102–103. Form a product of positive commutative chain algebras over the labels. Evaluation at any injection index is the product of the underlying complexes.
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

open Masullo.ADII.Higher
variable {R : CommRingCat.{0}} {D E F : Atlas × SimplexCategory}
variable (A : Factor ⥤ ChainAlgebra R)

/-- One factor of the product at a cover and Čech degree. -/
@[expose] def factor (D : Atlas × SimplexCategory) (x : Label D) : ChainAlgebra R :=
  A.obj ⟨D, x⟩

/-- The product over the finite set of all tuples. -/
@[expose] def term (D : Atlas × SimplexCategory) : ChainAlgebra R :=
  ChainAlgebra.product (factor A D)

/-- Projection onto one labelled intersection. -/
@[expose] def project (D : Atlas × SimplexCategory) (x : Label D) :
    term A D ⟶ factor A D x :=
  ChainAlgebra.productπ (factor A D) x

theorem term_ext {B : ChainAlgebra R} {f g : B ⟶ term A D}
    (e : ∀ x, f ≫ project A D x = g ≫ project A D x) : f = g :=
  ChainAlgebra.product_hom_ext (factor A D) e

/-- The projections form an ordinary limiting fan. -/
def term_isLimit (D : Atlas × SimplexCategory) :
    Limits.IsLimit (Limits.Fan.mk _ (project A D)) :=
  ChainAlgebra.productIsLimit (factor A D)

end Tuple

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
