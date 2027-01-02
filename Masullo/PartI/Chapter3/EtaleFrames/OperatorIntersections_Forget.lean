module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorIntersections_Ring
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCharts_Images
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSmall_Functor

/-!
# Completion of the markings on a framed diagram

Paper: Complete I.3.5.3.1, pp. 102–103. If the integral units already transport, the lists of their images under completion suffice.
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

namespace Principal.FramedDiagram

variable {J : Type 1} [SmallCategory J] (V : J ⥤ smoothZ.FullSubcategory)
  (H : ∀ j, VerySmallFrame (V.obj j).obj)
local notation "Um" => WithTerminal (Marked c)
local notation "inc" => WithTerminal.incl

open VerySmallFrame

theorem carries {A B : smoothZ.FullSubcategory} (f : A ⟶ B)
    (F : VerySmallFrame A.obj) (G : VerySmallFrame B.obj)
    (h : IntegralImages f F G) : Carries c f F G ⊥ ⊥ := by
  apply (Marked.completed_iff c f F G ⊥ ⊥).mpr
  have hi : unitImage f.hom.hom F.units ⊆ G.units := by
    intro u hu
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    exact h a ha
  have hj : unitImage ((qTarget Qb).map f).hom.toRingHom (F.completedUnits Qb) ⊆
      G.completedUnits Qb := by
    rw [completedUnits_map]
    exact unitImage_mono (integralInput Qb B) hi
  exact fun _ ha => hj (unitImage_mem _ ha)

/-- The marked ring on the nonempty locus. -/
@[expose] def live (x : J) (h : Nontrivial ((qTarget Qb).obj (V.obj x))) : Marked c :=
  ⟨V.obj x, H x, ⊥, h⟩

end Principal.FramedDiagram

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
