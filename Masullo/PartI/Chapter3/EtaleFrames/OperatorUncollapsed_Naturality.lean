module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUncollapsed_Components

/-!
# Naturality of the comparison to the collapsed diagram

Paper: Complete I.3.5.3.1, pp. 102–103. The source of a map to a live
chart is live. This gives the naturality square for the original frame maps. At
a target with empty completion, uniqueness of the map to zero suffices.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open scoped NormedField Valued nonZeroDivisors Classical

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

open Masullo.Foundations.ChartSite

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
local notation "Qb" => QBase.period c


open Masullo.ADII.Scholze Masullo.ADII.Higher Masullo.Complete.EInfinity
open Masullo.ADI.Scholze
open scoped Simplicial
attribute [local instance] SplitEnvelope.frameEnvelopes

namespace Principal

local notation "RW" => CommRingCat.of (Ainf c)
local notation "Rel" => RelativeAlgebra.functor (Ainf c)
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of (Ainf c))

universe v u
namespace Frames

variable {J : Type 1} [SmallCategory J] (P : Frames J)
open FramedDiagram
local notation "Bdy" => (Marked.Boundary.source c ⋙ (Ev))
local notation "node₀" x:max => node c (Frames.rings P) (Frames.frame P) x

theorem atNode_naturality {x y : J} (f : x ⟶ y) :
    (P.complexes c).map f ≫ P.atNode c y = P.atNode c x ≫ (P.collapsed c).map f := by
  by_cases hy : Nontrivial ((qTarget Qb).obj (P.rings.obj y))
  · have hx := SmallCharts.pull c P.rings f hy
    change _ = P.atNode c x ≫ (Bdy).map (collapseMap c P.rings P.frame P.images f)
    erw [atNode_live c P y hy, atNode_live c P x hx,
      collapseMap_of c P.rings P.frame P.images f hx hy, ← CategoryTheory.Functor.map_comp,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, CategoryTheory.Functor.map_comp]
    rfl
  · exact (P.vanishing c y hy).eq_of_tgt _ _

/-- A single strict transformation to the diagram with the zero value adjoined. -/
@[expose] def collapseComparison : P.complexes c ⟶ P.collapsed c where
  app := P.atNode c
  naturality _ _ f := P.atNode_naturality c f

end Frames

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
