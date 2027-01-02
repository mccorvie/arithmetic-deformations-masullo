module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSmall_Transport
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorBoundary_Realization

/-!
# The actual geometric values on empty completions

Paper: Complete I.3.5.3.1, pp. 102–103. Apply the two vanishing theorems to q-crystalline and formal
sections separately. The resulting identifications work for arbitrary
homomorphisms between the smooth rings of the diagram.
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

theorem q_vanishes : Vanishes c (qs) := by
  intro X h
  have := h
  exact zeroModel_qSections Qb X

theorem formal_vanishes : Vanishes c (fs) := by
  intro X h
  have := h
  exact FixedAssembly.zeroFormalSections c X (smoothModel c X)

/-- The geometric identification on the q-crystalline side. -/
@[expose] def qIso : V ⋙ (qs) ≅ (col) ⋙ qFamily c :=
  valueIso c V H (qs) (q_vanishes c)

/-- The geometric identification on the formal side. -/
@[expose] def formalIso : V ⋙ (fs) ≅ (col) ⋙ formalFamily c :=
  valueIso c V H (fs) (formal_vanishes c)

theorem section_live (x : J) (h : Nontrivial ((qTarget Qb).obj (V.obj x))) :
    (sectionMap c).app (.of (live c V H x h)) = (IntegralLift.family c V H).app x :=
  IntegralLift.family_app c (Unmarked.baseFunctor c) (fun X => X.frames.some)
    (live c V H x h) (H x)

end SmallCharts

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
