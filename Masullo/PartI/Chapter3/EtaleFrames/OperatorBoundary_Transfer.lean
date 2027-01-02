module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorBoundary_Sections

/-!
# Comparison on the boundary and both identifications

Paper: Complete I.3.5.3.1, pp. 102–103. The marked diagram computes the integral natural transformation,
including morphisms into the empty chart.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorEmpty.Boundary

open CategoryTheory CategoryTheory.Limits WithTerminal

variable {C : Type*} [Category* C] {E : Type*} [Category* E]
  {F G : WithTerminal C ⥤ E}

theorem square {X Y : WithTerminal C ⥤ E} (k : IsZero (G.obj .star))
    (s : F ⟶ X) (w : X ⟶ Y) (t : Y ⟶ G) (u : F ⟶ G) (v : incl ⋙ X ⟶ incl ⋙ Y)
    (hv : Functor.whiskerLeft incl w = v)
    (h : Functor.whiskerLeft incl s ≫ v ≫ Functor.whiskerLeft incl t =
      Functor.whiskerLeft incl u) : s ≫ w ≫ t = u := by
  apply restrict_injective k
  subst v
  exact h

end Masullo.Complete.EInfinity.OperatorEmpty.Boundary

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

theorem sectionMap_eq :
    sourceMap c ≫ integralModules c ≫ targetMap c = Functor.whiskerLeft (pr) (sectionMap c) :=
  OperatorEmpty.Boundary.square (formal_at_star c) _ _ _ _ (Marked.integralModules c)
    (modules_restrict c) ((chartComparison_eq c).trans (unmarked_restrict c).symm)

end Boundary

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
