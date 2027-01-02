module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerGeometry

/-!
# Finite étale transitions and composition at an ordinary stage

Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1 Lemma 4.5 and BMS Lemma 5.6.
A finite étale surjection gives a single tower after pullback to a perfectoid
chart. Successive refinements can then be composed over any ordinary arrow.
-/

public section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech

open CategoryTheory CategoryTheory.Limits ProEtale TauCeti AnalyticSite TowerGeometry

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) {X : AdicSpace.{0}}

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Under the two single-step tests,
the singleton of an ordinary transition is reached by almost exact covers
after pullback to every perfectoid chart. -/
theorem reached_stagePull_transition (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Analytification.ground c.C).space)
    (preserve : StepPerfectoid hX p.val) (step : StepExact c hX u)
    {Y Z : AnalyticEtale X} (d₀ : Z ⟶ Y) (hd : (ProEtale.analyticData X hX).transition d₀) :
    letI := AnalyticEtale.finiteLimits hX
    let S := ProEtale.analyticData X hX
    let B := perfectoidCharts hX p.val
    let P := exactCovers c hX u B
    ∀ V ∈ B, ∀ b : V ⟶ (ν S).obj Y,
      Reached P V (stagePull S b (Z := fun _ : Unit => Z) (fun _ => d₀)) := by
  let _ := AnalyticEtale.finiteLimits hX
  intro S B P V hV b
  have ht : FiniteEtaleTower S ((ν S).map d₀).hom :=
    singleTower S ((relative_iff _ _).mpr ⟨Z, Y, d₀, 𝟙 _, 𝟙 _, hd, IsPullback.of_id_fst⟩)
  let R := stagePull S (𝟙 ((ν S).obj Y)) (Z := fun _ : Unit => Z) (fun _ => d₀)
  have hr : R ((ν S).map d₀) := ⟨(), 𝟙 _, by rw [Category.id_comp, Category.comp_id]⟩
  obtain ⟨U, t, ⟨i, g, hg⟩, hTower⟩ :=
    finite_refines_pullback S (analyticFibreProducts X hX) (R := R) b ⟨_, _, hr, ht⟩
  have stable : TowerStable S B := charts_stable c hX u preserve
  exact reached_tower S (analyticFibreProducts X hX) stable hV t hTower
    (tower_exact c hX u stable step hV t hTower) ⟨i, g, hg.trans (Category.comp_id _)⟩

/-- Paper: Complete I.3.5.3.1, pp. 102–103. To reach the pullback of a family
along an ordinary arrow, it suffices to reach a family over its source and
then reach the original family along each composite. -/
theorem reached_stagePull_bind (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Analytification.ground c.C).space)
    {Y W : AnalyticEtale X} (w : W ⟶ Y)
    {ι κ : Type} {Z : ι → AnalyticEtale X} {A : κ → AnalyticEtale X}
    (d : ∀ j, Z j ⟶ Y) (a : ∀ i, A i ⟶ W) :
    letI := AnalyticEtale.finiteLimits hX
    let S := ProEtale.analyticData X hX
    let B := perfectoidCharts hX p.val
    let P := exactCovers c hX u B
    (∀ V ∈ B, ∀ b : V ⟶ (ν S).obj W, Reached P V (stagePull S b a)) →
    (∀ i, ∀ V ∈ B, ∀ b : V ⟶ (ν S).obj (A i),
      Reached P V (stagePull S (b ≫ (ν S).map (a i ≫ w)) d)) →
    ∀ V ∈ B, ∀ b : V ⟶ (ν S).obj W,
      Reached P V (stagePull S (b ≫ (ν S).map w) d) := by
  let _ := AnalyticEtale.finiteLimits hX
  intro S B P ha hd V hV b
  refine (ha V hV b).bind hV ?_
  rintro U hU f ⟨i, g, hg⟩
  refine (hd i U hU g).mono ?_
  rintro T t ⟨j, k, hk⟩
  refine ⟨j, k, ?_⟩
  rw [hk, Functor.map_comp, ← Category.assoc g, hg]
  erw [Category.assoc f, Category.assoc t]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
