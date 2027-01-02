module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorBoundary_Inversion

/-!
# One coherent equivalence across the boundary

Paper: Complete I.3.5.3.1, pp. 102–103. Descend the comparison itself, preserving the marked diagram
as a diagram of arrows. No extra analytic hypothesis is introduced by
the adjoined chart.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorEmpty.Boundary

open CategoryTheory CategoryTheory.Limits WithTerminal

variable {C : Type*} [Category* C] {E : Type*} [Category* E]
  {F G : WithTerminal C ⥤ E}

/-- Whiskering a prescribed restriction along the forgetful functor. -/
theorem read_restriction {D : Type*} [Category* D] (U : E ⥤ D) (w : F ⟶ G)
    (v : incl ⋙ F ⟶ incl ⋙ G) (h : Functor.whiskerLeft incl w = v) :
    Functor.whiskerLeft incl (Functor.whiskerRight w U) = Functor.whiskerRight v U := by
  subst v
  rfl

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

theorem descend (h : (Marked.integral c).IsEquivalence) :
    ∃ (A B : nerve (Um) ⟶ (D₀).obj) (z : Edge pt(A) pt(B)),
      z.IsEquivalence ∧ Equivalent _
        (Strings.arrows (F := sourceAlg c) (G := targetAlg c) (integral c))
        (nerveMap (pr) ≫ Strings.arrows z) := by
  have := (D₀).property
  exact Union.terminal_equivalence (forgetLists c) (reachable c) (unionOperation c)
    (F := sourceAlg c) (G := targetAlg c) (integral c) ((integral_iff c).mpr h)
    (source_inverts c)

/-- Modules underlying the extended source. -/
@[expose] def sourceModules := (source c ⋙ (Rf)) ⋙ readModules c

/-- Modules underlying the extended target. -/
@[expose] def targetModules := (target c ⋙ (Rf)) ⋙ readModules c

/-- The underlying comparison, before analyzing either endpoint. -/
@[expose] def integralModules : sourceModules c ⟶ targetModules c :=
  Functor.whiskerRight (readEdge (integral c)) (readModules c)

theorem modules_restrict :
    Functor.whiskerLeft (ι) (integralModules c) = Marked.integralModules c :=
  OperatorEmpty.Boundary.read_restriction (readModules c) (readEdge (integral c))
    (integralClass c) (restrict_class c)

end Boundary

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
