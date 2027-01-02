module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCech_QuasiIso
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorIntersections_Terminal

/-!
# Compatibility of comparison maps with each Čech projection

Paper: Complete I.3.5.3.1, pp. 102–103. In the homotopy category of derived commutative algebras the projection square commutes before passing to a totalization.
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

private theorem span_square {X Y M X' Y' M' : ChainAlgebra R}
    {a : M ⟶ X} {b : M ⟶ Y} {a' : M' ⟶ X'} {b' : M' ⟶ Y'}
    {p : M ⟶ M'} {u : X ⟶ X'} {v : Y ⟶ Y'}
    (ha : QuasiIso ((ChainAlgebra.evaluation R).map a))
    (ha' : QuasiIso ((ChainAlgebra.evaluation R).map a'))
    (h : a ≫ u = p ≫ a') (k : b ≫ v = p ≫ b') :
    span a b ha ≫ (realize R).map v = (realize R).map u ≫ span a' b' ha' := by
  have := (map_iso_iff a).mpr ha
  apply (cancel_epi ((realize R).map a)).mp
  rw [← Category.assoc, span_left, ← Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, h, k, Functor.map_comp, Functor.map_comp, Category.assoc, span_left]

/-- Every projection recovers the individual comparison in the homotopy category. -/
theorem span_project
    (h : ∀ X, QuasiIso ((ChainAlgebra.evaluation R).map (l.app X)))
    (D : Atlas × SimplexCategory) (x : Label D) :
    span (action l D) (action r D) (transform_quasiIso l h D) ≫
      (realize R).map (project B D x) =
      (realize R).map (project A D x) ≫
        span (l.app ⟨D, x⟩) (r.app ⟨D, x⟩) (h ⟨D, x⟩) := by
  exact span_square (transform_quasiIso l h D) (h ⟨D, x⟩)
    (action_project l D x) (action_project r D x)

end Tuple

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
