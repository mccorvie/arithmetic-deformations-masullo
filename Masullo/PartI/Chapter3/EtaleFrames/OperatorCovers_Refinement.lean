module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCovers_Change

/-!
# Refinements over arbitrary homomorphisms of smooth rings

Paper: Complete I.3.5.3.1, pp. 102–103. Refinement data include a map of the finite index sets in
the reverse direction and a compatible map of each selected marked
principal chart.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal

open CategoryTheory
open scoped Classical
open VerySmallFrame

open Masullo.Foundations.ChartSite

/-- A smooth ring equipped with a finite marked principal cover. -/
structure Atlas where
  base : smoothZ.FullSubcategory
  cover : Cover base

namespace Atlas

/-- A map of covers with the selected refinement of labels. -/
@[ext] structure Change (X Y : Atlas) : Type 1 where
  ring : X.base ⟶ Y.base
  pick : Y.cover.ι → X.cover.ι
  restricts (i : Y.cover.ι) : Piece.Over ring (X.cover.piece (pick i)) (Y.cover.piece i)

variable {X Y Z : Atlas}

/-- The identity refinement of each chosen chart. -/
@[expose] def ident (X : Atlas) : Change X X :=
  ⟨𝟙 _, id, fun i => (X.cover.piece i).ident⟩

/-- Composite refinement of marked principal charts. -/
@[expose] def compose (f : Change X Y) (g : Change Y Z) : Change X Z :=
  ⟨f.ring ≫ g.ring, f.pick ∘ g.pick, fun i => (f.restricts _).comp (g.restricts i)⟩

end Atlas

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
