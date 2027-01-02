module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Refine_Cartan
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Refine_Analytic
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AlmostDescent_Analytic

/-!
# The geometric and algebraic tests for the tilted input

Paper: Complete I.3.5.3.1, pp. 102–103. The transfinite part is a single cover. Apply almost faithfully flat descent to the actual mod-p presheaf on its fibre powers. What remains is stability of the collection, those algebraic tests, and refinement of the relative étale families.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech

open CategoryTheory CategoryTheory.Limits Opposite Stacks.CechSite

open ProEtale TauCeti TauCeti.Perfectoid AnalyticSite Analytification
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {X : AdicSpace.{0}}

/-- The family is fixed by the tower. This test is on the residue algebra
and on the comparison with tensor powers in all finite degrees. -/
@[expose] def TowerTest
    (hX : X.IsLocallyNoetherianAnalytic) (u : X ⟶ (Analytification.ground c.C).space)
    {B : Set (AnalyticProEtale X hX)} (hB : TowerStable (ProEtale.analyticData X hX) B) : Prop :=
  let _ := AnalyticEtale.finiteLimits hX
  ∀ {U V : AnalyticProEtale X hX} (hu : U ∈ B) (t : V ⟶ U) (ht : FiniteEtaleTower (ProEtale.analyticData X hX) t.hom),
    @Amitsur.analyticFaithfulTests p hp c X hX u B U
      (towerCartan (ProEtale.analyticData X hX) (analyticFibreProducts X hX) hB hu t ht) (inferInstanceAs (Subsingleton PUnit.{2})) PUnit.unit

theorem obligation_of_tower_test
    (hX : X.IsLocallyNoetherianAnalytic) (u : X ⟶ (Analytification.ground c.C).space)
    (B : Set (AnalyticProEtale X hX))
    (hB : ∀ Y, AdmissibleAffinoidPerfectoid hX p.val Y → Y ∈ B)
    (h₀ : ∀ Y ∈ B, IsIntegralPerfectoid p.val (analyticPlusRing hX p.val Y))
    (stable : TowerStable (ProEtale.analyticData X hX) B)
    (relative : ∀ U ∈ B, ∀ R : Sieve U, RelativeFamily (ProEtale.analyticData X hX) R →
      Reached (exactCovers c hX u B) U R)
    (test : TowerTest c hX u stable) :
    PerfectoidCechObligation c hX u := by
  let _ := AnalyticEtale.finiteLimits hX
  refine ⟨B, hB, h₀, reached_of_separate (ProEtale.analyticData X hX) (analyticFibreProducts X hX) relative ?_⟩
  rintro U hU R ⟨V, t, hr, ht⟩
  refine reached_tower (ProEtale.analyticData X hX) (analyticFibreProducts X hX) stable hU t ht ?_ hr
  exact @Amitsur.mem_exactCovers_of_faithful p hp c X hX u B U _
    (inferInstanceAs (Subsingleton PUnit.{2})) PUnit.unit (test hU t ht)


end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
