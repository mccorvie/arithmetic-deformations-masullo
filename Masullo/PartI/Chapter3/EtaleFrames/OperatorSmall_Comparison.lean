module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSmall_Charts

/-!
# The integral comparison on all very small rings

Paper: Complete I.3.5.3.1, pp. 102–103. The same boundary equivalence, with the two actual marked
identifications, works for every diagram of very small rings. The
vanishing conditions are discharged unconditionally on all zero
completions.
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

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
local notation "Qb" => QBase.period c


open Masullo.Complete.EInfinity

namespace SmallCharts

variable {J : Type 1} [SmallCategory J] (V : J ⥤ smoothZ.FullSubcategory)
  (H : ∀ j, VerySmallFrame (V.obj j).obj)
local notation "Um" => WithTerminal (Unmarked c)
local notation "inc" => WithTerminal.incl

open Marked.Boundary

local notation "qs" => qSections Qb
local notation "fs" => IntegralLift.formalFunctor c
local notation "col" => collapse c V H

open SSet SSet.HomotopyCategory OperatorDescent CategoryTheory.MonoidalClosed
open scoped Simplicial
local notation "RW" => CommRingCat.of (Ainf c)
local notation "D₀" => TotalLoc.derivedAlgebras RW
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "U" => Marked.readModules c

local notation "pr" => WithTerminal.map (Marked.forgetLists c)

theorem all_small (h : ∀ X, Marked.CoverCriterion c X)
    (g : ∀ X, Marked.formalCriterion c X) :
    ∃ (A B : nerve (Um) ⟶ (D₀).obj) (z : Edge pt(A) pt(B)),
      z.IsEquivalence ∧
      Equivalent _ (Strings.arrows (F := sourceAlg c) (G := targetAlg c) (Marked.Boundary.integral c))
        (nerveMap (pr) ≫ Strings.arrows z) ∧
      ∃ (i : Arrow.mk (integralModules c) ≅ Arrow.mk (Functor.whiskerLeft (pr) (Marked.Boundary.comparison c z)))
      (l : qFamily c ≅ modules c A)
      (m : modules c B ≅ formalFamily c),
      l.hom ≫ Marked.Boundary.comparison c z ≫ m.hom = sectionMap c ∧
      Functor.whiskerLeft (pr) l.hom = sourceMap c ≫ i.hom.left ∧
      Functor.whiskerLeft (pr) m.hom = i.inv.right ≫ targetMap c ∧
      ∀ (I : Type 1) [SmallCategory I] (W : I ⥤ smoothZ.FullSubcategory)
        (K : ∀ i, VerySmallFrame (W.obj i).obj), OnDiagram c W K z l m := by
  obtain ⟨A, B, z, hz, he, i, l, m, ht, hl, hm⟩ := Marked.Boundary.algebra_comparison c h g
  exact ⟨A, B, z, hz, he, i, l, m, ht, hl, hm, fun _ _ W K =>
    restrict_to_diagram c W K z hz l m ht⟩

end SmallCharts

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
