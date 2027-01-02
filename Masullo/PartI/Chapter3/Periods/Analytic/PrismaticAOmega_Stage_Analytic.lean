module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Stage_Extend
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Stage_Criterion
public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleConstantsAcyclicity_Affinoids

/-!
# Reduction of the tilted input to ordinary finite covers and towers

Paper: Complete I.3.5.3.1, pp. 102–103. Work over strongly noetherian affinoid stages. More general admissible objects may enter via a single almost exact cover by objects of this collection. The finite covering test is carried out at an ordinary stage of one chosen presentation.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech

open CategoryTheory CategoryTheory.Limits Opposite Stacks.CechSite

open ProEtaleAcyclicity
open ProEtale TauCeti TauCeti.Perfectoid AnalyticSite Analytification
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) {X : AdicSpace.{0}}

/-- The relative test takes place on ordinary affinoid stages only. -/
@[expose] def AffinoidStageTest
    (hX : X.IsLocallyNoetherianAnalytic) (u : X ⟶ (Analytification.ground c.C).space)
    (B : Set (AnalyticProEtale X hX)) : Prop :=
  let _ := AnalyticEtale.finiteLimits hX
  StageTest (ProEtale.analyticData X hX) (affinoids X) (exactCovers c hX u B)

theorem data_of_stage_and_tower
    (hX : X.IsLocallyNoetherianAnalytic) (u : X ⟶ (Analytification.ground c.C).space)
    (B : Set (AnalyticProEtale X hX))
    (h₀ : ∀ Y ∈ B, IsIntegralPerfectoid p.val (analyticPlusRing hX p.val Y))
    (stable : TowerStable (ProEtale.analyticData X hX) B)
    (finite : AffinoidStageTest c hX u B)
    (test : TowerTest c hX u stable) :
    PerfectoidCechData c hX u B := by
  let _ := AnalyticEtale.finiteLimits hX
  refine ⟨h₀, reached_of_separate (ProEtale.analyticData X hX)
    (analyticFibreProducts X hX) ?_ ?_⟩
  · exact relative_of_stage _ (analyticGeometry X hX) (analytic_charts X hX) finite
  rintro U hU R ⟨V, t, hr, ht⟩
  refine reached_tower (ProEtale.analyticData X hX) (analyticFibreProducts X hX)
    stable hU t ht ?_ hr
  exact @Amitsur.mem_exactCovers_of_faithful p hp c X hX u B U _
    (inferInstanceAs (Subsingleton PUnit.{2})) PUnit.unit (test hU t ht)

theorem obligation_of_stage_and_tower
    (hX : X.IsLocallyNoetherianAnalytic) (u : X ⟶ (Analytification.ground c.C).space)
    (B : Set (AnalyticProEtale X hX))
    (h₀ : ∀ Y ∈ B, IsIntegralPerfectoid p.val (analyticPlusRing hX p.val Y))
    (stable : TowerStable (ProEtale.analyticData X hX) B)
    (finite : AffinoidStageTest c hX u B)
    (test : TowerTest c hX u stable)
    (first : ∀ Y, AdmissibleAffinoidPerfectoid hX p.val Y →
      Y ∈ B ∨ ∃ E : CartanCover (ProEtale.analyticTopology X hX) B Y,
        E ∈ exactCovers c hX u B Y) : PerfectoidCechObligation c hX u :=
  obligation_of_initial_covers c hX u
    (data_of_stage_and_tower c hX u B h₀ stable finite test) first


end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
