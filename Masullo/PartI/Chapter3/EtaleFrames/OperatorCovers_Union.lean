module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCovers_Fibres

/-!
# Common refinements on the fibres of the projection

Paper: Complete I.3.5.3.1, pp. 102–103. The operation pairs any two covers after transporting across their base equality.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal

open CategoryTheory
open scoped Classical
open VerySmallFrame

open Masullo.Foundations.ChartSite
namespace Atlas
variable {X Y Z : Atlas}


open Masullo.Complete.EInfinity OperatorDescent OperatorDescent.Union


/-- Pair of covers in one fibre, with possibly different terms for the base ring. -/
@[expose] def pairAbove {x y : Atlas} (e : projection.obj x = projection.obj y) :
    Pair projection x y := by
  obtain ⟨A, P⟩ := x
  obtain ⟨B, Q⟩ := y
  have r : A = B := congrArg ULiftHom.objDown e
  subst B
  exact pairAt P Q

/-- Chosen pairs and their functorial extensions over a common arrow. -/
@[expose] def addition : Addition projection where
  pair e := pairAbove e
  lift {x y x' y'} e e' u v h := by
    obtain ⟨A, P⟩ := x
    obtain ⟨B, Q⟩ := y
    obtain ⟨A', P'⟩ := x'
    obtain ⟨B', Q'⟩ := y'
    have r : A = B := congrArg ULiftHom.objDown e
    have r' : A' = B' := congrArg ULiftHom.objDown e'
    subst B
    subst B'
    have hu : projection.map u = projection.map v :=
      h.trans ((Category.id_comp _).trans (Category.comp_id _))
    exact pairAt_lift P Q P' Q' u v (congrArg ULift.down hu)

end Atlas

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
