module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSmall_Ordinary

/-!
# All components give the prescribed integral comparison

Paper: Complete I.3.5.3.1, pp. 102–103. At a nonempty chart use naturality of the extension with
respect to the identification of the collapsed chart. At an empty
chart the two maps have zero source.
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

theorem geometric_square :
    (qIso c V H).hom ≫ Functor.whiskerLeft (col) (sectionMap c) =
      IntegralLift.family c V H ≫ (formalIso c V H).hom := by
  apply NatTrans.ext
  funext x
  by_cases h : Nontrivial ((qTarget Qb).obj (V.obj x))
  · change (value c V H (qs) (q_vanishes c) x).hom ≫ (sectionMap c).app (node c V H x) =
      (IntegralLift.family c V H).app x ≫ (value c V H (fs) (formal_vanishes c) x).hom
    erw [value_live c V H (qs) _ x h, value_live c V H (fs) _ x h, ← section_live c V H x h]
    exact (sectionMap c).naturality (eqToHom (node_of c V H x h).symm)
  · exact (q_vanishes c (V.obj x) (not_nontrivial_iff_subsingleton.mp h)).eq_of_src _ _

theorem geometric_comparison :
    (qIso c V H).hom ≫ Functor.whiskerLeft (col) (sectionMap c) ≫ (formalIso c V H).inv =
      IntegralLift.family c V H := by
  erw [← Category.assoc, geometric_square, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end SmallCharts

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
