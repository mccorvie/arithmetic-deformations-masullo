module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCech_Functor

/-!
# Levelwise quasi-isomorphisms and finite products

Paper: Complete I.3.5.3.1, pp. 102–103. The positive equivalence criterion is preserved under formation of all the Čech terms, including empty products.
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

theorem action_quasiIso (v : A ⟶ B) (I : FintypeCat.{0})
    (hv : ∀ X, QuasiIso ((v.app X).app I)) (D : Atlas × SimplexCategory) :
    QuasiIso ((action v D).app I) :=
  ChainAlgebra.quasiIso_productMap_app (A := factor A D) (B := factor B D)
    (fun x => v.app ⟨D, x⟩) I fun x => hv ⟨D, x⟩

theorem transform_quasiIso (v : A ⟶ B)
    (hv : ∀ X, QuasiIso ((ChainAlgebra.evaluation R).map (v.app X)))
    (D : Atlas × SimplexCategory) :
    QuasiIso ((ChainAlgebra.evaluation R).map ((transform v).app D)) :=
  action_quasiIso v (FintypeCat.of (Fin 1)) hv D

end Tuple

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
