module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCovers_Products

/-!
# Functorial refinement above a common base map

Paper: Complete I.3.5.3.1, pp. 102–103. The two choices of a parent label determine a choice on the intersection.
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


variable {R S : smoothZ.FullSubcategory} (P Q : Cover R) (P' Q' : Cover S)

theorem pairAt_lift (u : (⟨R, P⟩ : Atlas) ⟶ ⟨S, P'⟩)
    (v : (⟨R, Q⟩ : Atlas) ⟶ ⟨S, Q'⟩) (h : u.ring = v.ring) :
    ∃ k : (pairAt P Q).obj ⟶ (pairAt P' Q').obj,
      (pairAt P Q).l ≫ k = u ≫ (pairAt P' Q').l ∧
      (pairAt P Q).r ≫ k = v ≫ (pairAt P' Q').r := by
  refine ⟨⟨u.ring, fun i => (u.pick i.1, v.pick i.2), fun i =>
    Piece.meet_change (u.restricts i.1) ?_⟩, ?_, ?_⟩
  · rw [h]
    exact v.restricts i.2
  · exact ext ((Category.id_comp u.ring).trans (Category.comp_id u.ring).symm) (fun _ => rfl)
  · exact ext ((Category.id_comp u.ring).trans (h.trans (Category.comp_id v.ring).symm))
      (fun _ => rfl)

end Atlas

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
