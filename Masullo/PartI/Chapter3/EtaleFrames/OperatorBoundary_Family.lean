module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorEmpty_Restriction
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUnmarked_Equivalence

/-!
# The marked comparison including the zero ring

Paper: Complete I.3.5.3.1, pp. 102–103. Extend the actual chart evaluations to the empty completed chart.
Both endpoints are computed in chain algebras before passing to the
quasicategory.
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

namespace Marked

open Masullo.ADII.Scholze Masullo.ADII.Higher Masullo.Complete.EInfinity
open SSet SSet.HomotopyCategory AlgebraRoof.Family
open scoped Simplicial

attribute [local instance] good modelNonunit SplitEnvelope.frameEnvelopes
local notation "RW" => CommRingCat.of (Ainf c)
local notation "Rel" => RelativeAlgebra.functor (Ainf c)
local notation "μ" => BEPeriods.parameter c
local notation "ok" => allowed («R» := RW) μ

open AlgebraRoof OperatorSingleton
open Masullo.ADI.Scholze BEDecalage.Residue
open CategoryTheory.MonoidalClosed
open NormalizedLimit

local notation "Rf" => OperatorSingleton.realize (CommRingCat.of (Ainf c))
local notation "Ug" => AlgebraRoof.forget (CommRingCat.of (Ainf c))
local notation "L" => CategoryTheory.Functor.mapDerivedCategory (ModuleCat.uliftFunctor (Ainf c) :
  (ModuleCat (Ainf c) : Type 1) ⥤ (ModuleCat (Ainf c) : Type 2))
local notation "Base" => (forgetLists c ⋙ Unmarked.baseFunctor c)
local notation "Q₀" => DerivedCategory.Q

open OperatorDescent

namespace Boundary
local notation "pr" => WithTerminal.map (forgetLists c)
local notation "D₀" => TotalLoc.derivedAlgebras RW
local notation "Al" => OperatorRealization.algebras RW
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "Mk" => WithTerminal (Marked c)
local notation "Um" => WithTerminal (Unmarked c)
local notation "ι" => WithTerminal.incl

/-- Add the identity of the zero algebra to the evaluations. -/
@[expose] def inputs : Mk ⥤ (ok).FullSubcategory :=
  OperatorEmpty.extend RW μ (evaluations c)

/-- The family of envelopes, zero at the extra point. -/
@[expose] def source : Mk ⥤ ChainAlgebra RW :=
  inputs c ⋙ sources (R := RW) μ

/-- The divided family of integral Witt complexes. -/
@[expose] def target : Mk ⥤ ChainAlgebra RW :=
  OperatorEmpty.target RW μ (inputs c)

/-- The edge on all marked charts. -/
@[expose] def integral : Edge (point (source c)) (point (target c)) :=
  OperatorEmpty.edge RW μ (inputs c)

theorem integral_iff :
    (integral c).IsEquivalence ↔ (Marked.integral c).IsEquivalence :=
  OperatorEmpty.extend_iff RW μ (evaluations c)

theorem restrict_class :
    Functor.whiskerLeft (ι) (readEdge (integral c)) = integralClass c :=
  OperatorEmpty.edge_restrict RW μ (evaluations c)

end Boundary

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
