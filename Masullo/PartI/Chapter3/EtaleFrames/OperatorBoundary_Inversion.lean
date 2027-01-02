module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorBoundary_Descent
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorBoundary_Family

/-!
# Inversion of changes of markings including empty charts

Paper: Complete I.3.5.3.1, pp. 102–103. On nonempty charts use the established envelope test for arbitrary
lists. At the adjoined empty chart there is only an identity.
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

/-- The source diagram as commutative derived algebras. -/
@[expose] def sourceAlg : nerve (Mk) ⟶ (D₀).obj :=
  nerveMap (source c) ≫ (Al)

/-- The target diagram as commutative derived algebras. -/
@[expose] def targetAlg : nerve (Mk) ⟶ (D₀).obj :=
  nerveMap (target c) ≫ (Al)

theorem source_weak {X Y : WithTerminal (Marked c)} (f : X ⟶ Y)
    (hf : OverId (pr) f) :
    QuasiIso ((ChainAlgebra.evaluation RW).map ((source c).map f)) := by
  refine Union.terminal_test (forgetLists c) (fun {_ _} k =>
    QuasiIso ((ChainAlgebra.evaluation RW).map ((source c).map k))) ?_ ?_ f hf
  · exact fun g hg => envelopes_weak c g hg
  · rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    infer_instance

theorem source_inverts : Strings.Inverts (pr) (sourceAlg c) := by
  intro X Y f hf
  have h := OperatorSingleton.inverts (RW) ((source c).map f) (source_weak c f hf)
  apply (Edge.isEquivalence_iff_of_edge_eq (e' := _) ?_).mpr h
  exact congrArg (fun u => (Al).app (op ⦋1⦌) u) (nerveMap_app_mk₁ (source c) f)

end Boundary

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
