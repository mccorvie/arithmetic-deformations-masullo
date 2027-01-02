module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCovers_Extension

/-!
# Refining two covers at once

Paper: Complete I.3.5.3.1, pp. 102–103. The projection to a smooth ring forgets the labels and the choices of frame.
The labels of the product cover remember both projections.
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


variable {R S : smoothZ.FullSubcategory} (P Q : Cover R)

/-- Common refinement by pairwise intersections over the very same base. -/
@[expose] def pairAt : Pair projection ⟨R, P⟩ ⟨R, Q⟩ where
  obj := ⟨R, P.pair Q⟩
  l := ⟨𝟙 R, Prod.fst, fun i => Piece.meet_left _ _⟩
  r := ⟨𝟙 R, Prod.snd, fun i => Piece.meet_right _ _⟩
  left := ⟨rfl, rfl⟩
  right := ⟨rfl, rfl⟩
  joint {Z} f g hl hr := by
    apply ext
    · have h := congrArg (fun k : (⟨R, P⟩ : Atlas) ⟶ Z => k.ring) hl
      change 𝟙 R ≫ f.ring = 𝟙 R ≫ g.ring at h
      simpa only [Category.id_comp] using h
    · intro i
      exact Prod.ext (congrArg (fun k : (⟨R, P⟩ : Atlas) ⟶ Z => k.pick i) hl)
        (congrArg (fun k : (⟨R, Q⟩ : Atlas) ⟶ Z => k.pick i) hr)

end Atlas

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
