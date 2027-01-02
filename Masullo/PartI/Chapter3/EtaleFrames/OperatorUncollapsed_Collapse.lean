module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUncollapsed_Null

/-!
# The collapsed diagram of complexes

Paper: Complete I.3.5.3.1, pp. 102–103. The target of the map of diagrams
retains the framed algebra on nonempty completions. Its extra value is the zero
complex, strictly at chain level.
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

/-- The exact complex used in the Čech products, including the zero value. -/
@[expose] def collapsed : J ⥤ CochainComplex (ModuleCat.{0} (Ainf c)) ℤ :=
  collapse c P.rings P.frame P.images ⋙ Bdy

theorem vanishing (j : J) (h : ¬Nontrivial ((qTarget Qb).obj (P.rings.obj j))) :
    IsZero ((P.collapsed c).obj j) := by
  change IsZero ((Bdy).obj (node₀ j))
  rw [node_empty c P.rings P.frame j h]
  exact OperatorEmpty.blank_zero RW

/-- The comparison is the identity on the unaltered diagram, up to the node equality. -/
@[expose] def inclusion (j : J) (h : Nontrivial ((qTarget Qb).obj (P.rings.obj j))) :
    (P.complexes c).obj j ≅ (P.collapsed c).obj j :=
  (Bdy).mapIso (eqToIso (node_of c P.rings P.frame j h).symm)

end Frames

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
