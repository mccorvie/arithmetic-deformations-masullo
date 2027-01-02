module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCovers_Union
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCharts_Descent
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorKummer_Inversion

/-!
# Independence of covers, frames and refinements

Paper: Complete I.3.5.3.1, pp. 102–103. A comparison in a quasicategory that inverts changes over one ring at each endpoint descends along the projection to all smooth rings. This uses a contraction for every string of refinements.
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


theorem contractions (n : ℕ) :
    Nonempty (Strings.Contraction projection n) :=
  Union.contractions _ reachable addition n

theorem contractions_param (T : Type 1) [SmallCategory T] (n : ℕ) :
    Nonempty (Strings.Contraction (withParam projection T) n) :=
  Union.contractions_param _ _ reachable addition n

open SSet MonoidalClosed
open scoped Simplicial
local notation "point(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
variable {Q : SSet.{1}} [Quasicategory Q] {F G : nerve Atlas ⟶ Q}

theorem descend (e : Edge point(F) point(G)) (hF : Strings.Inverts projection F)
    (hG : Strings.Inverts projection G) :
    ∃ (A B : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ Q) (z : Edge point(A) point(B)),
      Equivalent _ (Strings.arrows e) (nerveMap projection ≫ Strings.arrows z) :=
  Strings.descend_comparison projection contractions e hF hG

theorem descend_equivalence (e : Edge point(F) point(G)) (hF : Strings.Inverts projection F)
    (hG : Strings.Inverts projection G) (he : e.IsEquivalence) :
    ∃ (A B : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ Q) (z : Edge point(A) point(B)),
      Equivalent _ (Strings.arrows e) (nerveMap projection ≫ Strings.arrows z) ∧
      z.IsEquivalence := by
  obtain ⟨A, B, z, h⟩ := descend e hF hG
  exact ⟨A, B, z, h, Strings.reflect_arrow projection hits he h⟩

theorem unique {A B A' B' : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ Q}
    (z : Edge point(A) point(B)) (z' : Edge point(A') point(B'))
    (h : Equivalent _ (nerveMap projection ≫ Strings.arrows z)
      (nerveMap projection ≫ Strings.arrows z')) :
    Equivalent _ (Strings.arrows z) (Strings.arrows z') :=
  Strings.detect_equivalence projection contractions h

end Atlas

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
