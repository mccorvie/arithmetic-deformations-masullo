module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCech_Coordinates

/-!
# Products of integral comparison maps

Paper: Complete I.3.5.3.1, pp. 102–103. Perform the two maps of the span before totalization. The right side uses the divided complexes at every factor.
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
variable {A B C : Factor ⥤ ChainAlgebra R}

open Masullo.Complete.EInfinity AlgebraRoof AlgebraRoof.Family
open Masullo.ADII.Higher SSet SSet.HomotopyCategory
open scoped Simplicial

namespace ProductComparison
variable (R : CommRingCat.{0}) (μ : R) (U : Factor ⥤ (allowed μ).FullSubcategory)
local notation "Src" => U ⋙ sources μ
local notation "Tgt" => U ⋙ targets μ
local notation "v" => Functor.whiskerLeft U (universal μ)
local notation "q" => fun X => ready μ (U.obj X)
local notation "hp" => fun X => positive μ (U.obj X)
local notation "w" => fun X => AlgebraRoof.Family.weak μ (U.obj X)

/-- The comparison on all Čech diagrams at once. -/
@[expose] def arrow :
    Edge (point (terms (Src))) (point (terms (OperatorEmpty.target R μ U))) :=
  edge (AlgebraRoof.Family.left μ (v) (hp)) (AlgebraRoof.Family.right μ (v) (hp) (q)) (w)

theorem equivalence (h : ∀ X, OperatorEmpty.works R μ (U.obj X)) :
    (arrow R μ U).IsEquivalence :=
  edge_equivalence (AlgebraRoof.Family.left μ (v) (hp)) (AlgebraRoof.Family.right μ (v) (hp) (q)) (w) h

end ProductComparison

end Tuple

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
