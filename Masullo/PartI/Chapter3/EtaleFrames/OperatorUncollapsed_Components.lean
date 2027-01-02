module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUncollapsed_Collapse

/-!
# Comparison on every labelled intersection

Paper: Complete I.3.5.3.1, pp. 102–103. On a nonempty intersection use
the given identification. On an empty intersection use the unique map to zero.
Both maps are quasi-isomorphisms.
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

/-- Component of the map to the diagram used by the integral comparison. -/
@[expose] def atNode (j : J) : (P.complexes c).obj j ⟶ (P.collapsed c).obj j :=
  if h : Nontrivial ((qTarget Qb).obj (P.rings.obj j)) then (P.inclusion c j h).hom else 0

theorem atNode_live (j : J) (h : Nontrivial ((qTarget Qb).obj (P.rings.obj j))) :
    P.atNode c j = (Bdy).map (eqToHom (node_of c P.rings P.frame j h).symm) :=
  dite_eq_left h

theorem atNode_quasiIso (j : J) : QuasiIso (P.atNode c j) := by
  by_cases h : Nontrivial ((qTarget Qb).obj (P.rings.obj j))
  · rw [atNode, dite_eq_left h]
    infer_instance
  · exact P.quasiIso_empty c j h _ (P.vanishing c j h)

end Frames

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
