module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorBoundary_Transfer

/-!
# The comparison square on all charts with the terminal object

Paper: Complete I.3.5.3.1, pp. 102–103. The extension by zero and the descended algebra-valued diagram
give the same integral comparison, under the prescribed endpoint
markings.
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

variable {A B : nerve (WithTerminal (Unmarked c)) ⟶ (TotalLoc.derivedAlgebras (CommRingCat.of (Ainf c))).obj}

/-- The underlying ordinary diagram of complexes, with the same universe lift as
the integral q-crystalline and formal complexes. -/
@[expose] def modules (A : nerve (Um) ⟶ (D₀).obj) :=
  OperatorSingleton.read A ⋙ readModules c

/-- The actual underlying comparison of complexes on unmarked charts. -/
@[expose] def comparison (z : Edge pt(A) pt(B)) : modules c A ⟶ modules c B :=
  Functor.whiskerRight (Strings.readMap z) (readModules c)

theorem comparison_square (z : Edge pt(A) pt(B))
    (h : Equivalent _ (Strings.arrows (F := sourceAlg c) (G := targetAlg c) (integral c))
      (nerveMap (pr) ≫ Strings.arrows z)) :
    Nonempty (Arrow.mk (integralModules c) ≅ Arrow.mk
      (Functor.whiskerLeft (pr) (comparison c z))) := by
  obtain ⟨i⟩ := Strings.marked_square (pr) (A := source c) (B := target c)
    (integral c) z h
  exact ⟨OperatorDescent.Union.under_functor (pr) (readModules c) (readEdge (integral c))
    (Strings.readMap z) i⟩

theorem comparison_transfer (z : Edge pt(A) pt(B))
    (h : Equivalent _ (Strings.arrows (F := sourceAlg c) (G := targetAlg c) (integral c))
      (nerveMap (pr) ≫ Strings.arrows z)) (ht : IsIso (targetComparison c)) :
    ∃ (i : Arrow.mk (integralModules c) ≅ Arrow.mk (Functor.whiskerLeft (pr) (comparison c z)))
      (l : qFamily c ≅ modules c A)
      (m : modules c B ≅ formalFamily c),
      l.hom ≫ comparison c z ≫ m.hom = sectionMap c ∧
      Functor.whiskerLeft (pr) l.hom = sourceMap c ≫ i.hom.left ∧
      Functor.whiskerLeft (pr) m.hom = i.inv.right ≫ targetMap c := by
  obtain ⟨i⟩ := comparison_square c z h
  exact ⟨i, OperatorDescent.Union.transfer (pr)
    (Union.terminal_reach _ (reachable c)) (Union.terminal_addition _ (unionOperation c))
    (sectionMap c) (comparison c z) (integralModules c)
    (@asIso _ _ _ _ (sourceMap c) (source_isIso c))
    (@asIso _ _ _ _ (targetMap c) (target_isIso c ht))
    (sectionMap_eq c) i⟩

end Boundary

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
