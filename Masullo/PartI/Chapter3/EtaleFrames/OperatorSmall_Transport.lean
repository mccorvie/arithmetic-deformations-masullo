module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSmall_Values

/-!
# Naturality of the value comparison

Paper: Complete I.3.5.3.1, pp. 102–103. On nonempty completions this is functoriality of the geometric
diagram. The empty targets admit a unique map from any source.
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

open OperatorEmpty.Boundary

variable {E : Type*} [Category* E] [HasZeroObject E] (F : smoothZ.FullSubcategory ⥤ E)
local notation "Pad" => padded (Unmarked.baseFunctor c ⋙ F)

theorem value_naturality (k : Vanishes c F) {x y : J} (f : x ⟶ y) :
    F.map (V.map f) ≫ (value c V H F k y).hom =
      (value c V H F k x).hom ≫ (Pad).map (collapseMap c V H f) := by
  by_cases hy : Nontrivial ((qTarget Qb).obj (V.obj y))
  · have hx := pull c V f hy
    erw [value_live c V H F k y hy, value_live c V H F k x hx,
      collapseMap_of c V H f hx hy, ← CategoryTheory.Functor.map_comp,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, CategoryTheory.Functor.map_comp]
    rfl
  · exact (pad_vanishes c V H F y hy).eq_of_tgt _ _

/-- Extension followed by pullback computes the given diagram on all charts. -/
@[expose] def valueIso (k : Vanishes c F) : V ⋙ F ≅ collapse c V H ⋙ (Pad) :=
  NatIso.ofComponents (value c V H F k) (fun f => value_naturality c V H F k f)

end SmallCharts

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
