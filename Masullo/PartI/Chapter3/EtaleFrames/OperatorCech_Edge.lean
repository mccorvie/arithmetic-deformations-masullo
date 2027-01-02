module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCech_Evaluation

/-!
# A comparison edge on the entire Čech diagram

Paper: Complete I.3.5.3.1, pp. 102–103. The equivalence test only uses the two families of singleton quasi-isomorphisms.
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

open Masullo.Complete.EInfinity OperatorSingleton AlgebraRoof AlgebraRoof.Family
open SSet SSet.HomotopyCategory
open scoped Simplicial
variable (l : C ⟶ A) (r : C ⟶ B)

/-- The single comparison edge from the two product transformations. -/
@[expose] def edge (h : ∀ X, QuasiIso ((ChainAlgebra.evaluation R).map (l.app X))) :
    Edge (point (terms A)) (point (terms B)) :=
  AlgebraRoof.Family.comparison (transform l) (transform r) (transform_quasiIso l h)

theorem edge_equivalence
    (h : ∀ X, QuasiIso ((ChainAlgebra.evaluation R).map (l.app X)))
    (k : ∀ X, QuasiIso ((ChainAlgebra.evaluation R).map (r.app X))) :
    (edge l r h).IsEquivalence :=
  (comparison_equiv (transform l) (transform r) (transform_quasiIso l h)).mpr
    (transform_quasiIso r k)

end Tuple

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
