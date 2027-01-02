module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_WholeInduction
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerGeometry
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_StageEmpty
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_StageFiniteTower
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndrePermanence
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticLocalRootsLift_Approximation

/-!
# From binary Laurent covers to the full ordinary stage test

Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1 Lemma 4.10. The
sieve is tested after every map from a perfectoid chart. This allows
the splitting cover and the two open refinements to be composed.
-/

public section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech

open CategoryTheory CategoryTheory.Limits ProEtale TauCeti Huber AdicSpace
open AnalyticSite AnalyticEtale Refinement TowerGeometry ProEtaleAcyclicity
open Masullo.Complete.BettiLattices.FormalGluing.AnalyticLocalRoots (chart_noetherian)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) {X : AdicSpace.{0}}

/-- The ordinary site arrow of an open subchart. -/
@[expose] noncomputable def openArrow {A B : TateChart.{0}} {π : A.space ⟶ X}
    (hπ : IsEtaleLocalDescription π) (i : B.space ⟶ A.space)
    (hi : PreAdicSpace.IsOpenImmersion i.hom) :
    AnalyticEtale.mk (i ≫ π) (hπ.isOpenImmersion_comp i) ⟶ AnalyticEtale.mk π hπ :=
  homMk i rfl

/-- The binary test uses precisely the two Laurent subdomains. It must hold
after pullback by any pro-étale arrow from a perfectoid chart. -/
@[expose] def LaurentStageTest (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Analytification.ground c.C).space) : Prop :=
  let S := ProEtale.analyticData X hX
  let B := perfectoidCharts hX p.val
  ∀ (A : TateChart.{0}), IsStronglyNoetherian A.R → ∀ (π : A.space ⟶ X)
    (hπ : IsEtaleLocalDescription π) (f : A.R) (D : Bool → TateChart.{0})
    (i : ∀ k, (D k).space ⟶ A.space) (hi : ∀ k, IsLaurentSide f k (i k)),
    ∀ V ∈ B, ∀ b : V ⟶ (ν S).obj (AnalyticEtale.mk π hπ),
      Reached (exactCovers c hX u B) V
        (stagePull S b (fun k ↦ openArrow hπ (i k) (hi k).2.1))

section

variable {Y : AnalyticEtale X} {ι : Type} {Z : ι → AnalyticEtale X}
  {c} {u : X ⟶ (Analytification.ground c.C).space}

private def Along (c : Cyclo p) (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Analytification.ground c.C).space)
    (d : ∀ j, Z j ⟶ Y) {W : AnalyticEtale X} (w : W ⟶ Y) : Prop :=
  let S := ProEtale.analyticData X hX
  let B := perfectoidCharts hX p.val
  ∀ V ∈ B, ∀ b : V ⟶ (ν S).obj W,
    Reached (exactCovers c hX u B) V (stagePull S (b ≫ (ν S).map w) d)

private theorem along_factor {hX : X.IsLocallyNoetherianAnalytic}
    (d : ∀ j, Z j ⟶ Y) {W : AnalyticEtale X} (w : W ⟶ Y)
    (j : ι) (b : (toAdic X).obj W ⟶ (toAdic X).obj (Z j))
    (e : (toAdic X).map w = b ≫ (toAdic X).map (d j)) :
    Along c hX u d w := by
  let S := ProEtale.analyticData X hX
  let a : W ⟶ Z j := homMk b (by rw [← AnalyticEtale.w (d j), ← Category.assoc, ← e,
    AnalyticEtale.w])
  have ha : a ≫ d j = w := (toAdic X).map_injective
    (by rw [Functor.map_comp, map_homMk, ← e])
  intro V hV t
  refine (Reached.top V).mono (le_of_eq (Sieve.id_mem_iff_eq_top.mp ?_).symm)
  exact ⟨j, t ≫ (ν S).map a, by erw [Category.assoc, ← Functor.map_comp, ha, Category.id_comp]⟩

private theorem along_finite {hX : X.IsLocallyNoetherianAnalytic}
    (d : ∀ j, Z j ⟶ Y) {W L : AnalyticEtale X} (w : W ⟶ Y)
    (l : L ⟶ W) (hl : (ProEtale.analyticData X hX).transition l)
    (h : Along c hX u d (l ≫ w)) : Along c hX u d w := by
  obtain ⟨preserve, step⟩ := TowerTrace.stepPerfectoid_and_stepExact c u hX
  exact reached_stagePull_bind c hX u w d (A := fun _ : Unit ↦ L) (fun _ ↦ l)
    (reached_stagePull_transition c hX u preserve step l hl) (fun _ ↦ h)

private theorem along_chart {hX : X.IsLocallyNoetherianAnalytic}
    (H : LaurentStageTest c hX u)
    (d : ∀ j, Z j ⟶ Y) (hc : ∀ x : ((toAdic X).obj Y).obj,
      ∃ j, x ∈ Set.range ((toAdic X).map (d j)).hom.base)
    {A : TateChart.{0}} [IsStronglyNoetherian A.R] (e : A.space ≅ (toAdic X).obj Y) :
    ∀ (π : A.space ⟶ X) (hπ : IsEtaleLocalDescription π)
      (w : AnalyticEtale.mk π hπ ⟶ Y), (toAdic X).map w = e.hom → Along c hX u d w := by
  let m := e.hom ≫ Y.π
  have hm : IsEtaleLocalDescription m := Y.etale.isOpenImmersion_comp e.hom
  let a (j : ι) := (toAdic X).map (d j) ≫ e.inv
  have ha (j : ι) : IsEtaleLocalDescription (a j) :=
    (etale_map hX (d j)).comp_isOpenImmersion e.inv (chart_noetherian A).isAnalytic
  have ham (j : ι) : IsEtaleLocalDescription (a j ≫ m) := by
    dsimp only [a, m]
    rw [Category.assoc, e.inv_hom_id_assoc, AnalyticEtale.w]
    exact (Z j).etale
  have cov (x : A.space.obj) : ∃ j, x ∈ Set.range (a j).hom.base := by
    obtain ⟨j, y, hy⟩ := hc (e.hom.hom.base x)
    refine ⟨j, y, ?_⟩
    dsimp only [a]
    rw [comp_hom_base_apply, hy, ← comp_hom_base_apply, e.hom_inv_id]
    rfl
  let P := fun (B : TateChart.{0}) (g : B.space ⟶ A.space) ↦
    ∀ (π : B.space ⟶ X) (hπ : IsEtaleLocalDescription π)
      (w : AnalyticEtale.mk π hπ ⟶ Y), (toAdic X).map w = g ≫ e.hom → Along c hX u d w
  suffices P A (𝟙 _) by simpa only [P, Category.id_comp] using this
  apply etaleStageInduction hX hm a ha ham cov
  · intro B g _ _ he π hπ w hw V hV b
    exact (reached_bot_of_empty_stage c hX u (Y := AnalyticEtale.mk π hπ) he hV b).mono bot_le
  · intro B g _ _ j b hb π hπ w hw
    apply along_factor d w j b
    dsimp only [a] at hb
    erw [hw, hb, Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id]
    rfl
  · intro B g hB _ f D i hi ih π hπ w hw
    refine reached_stagePull_bind c hX u w d (fun k ↦ openArrow hπ (i k) (hi k).2.1)
      (H B hB π hπ f D i hi) ?_
    intro k
    apply ih k
    rw [Functor.map_comp, hw, Category.assoc]
    rfl
  · intro B g _ _ T l _ hl hs he ih π hπ w hw
    have eq : π = g ≫ m := by
      have hwπ := AnalyticEtale.w w
      erw [hw, Category.assoc] at hwπ
      exact hwπ.symm
    have hπl : IsEtaleLocalDescription (l ≫ π) := by rw [eq]; exact he
    let t : AnalyticEtale.mk (l ≫ π) hπl ⟶ AnalyticEtale.mk π hπ := homMk l rfl
    refine along_finite d w t ⟨affinoidFiniteEtale_of_chart hl, hs⟩ (ih _ _ _ ?_)
    rw [Functor.map_comp, hw, Category.assoc]
    rfl

end

section

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Every ordinary finite covering
test follows from the binary Laurent test. The original presentation and
the original covering sieve are used, including for the empty family. -/
theorem affinoidStageTest_of_laurent (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Analytification.ground c.C).space) (H : LaurentStageTest c hX u) :
    AffinoidStageTest c hX u (perfectoidCharts hX p.val) := by
  let _ := AnalyticEtale.finiteLimits hX
  let S := ProEtale.analyticData X hX
  intro U hU
  obtain ⟨I, hI, hf, B, ht, ha⟩ := hU.1
  refine ⟨I, hI, hf, B, ht, ha, ?_⟩
  intro i ι _ Z d _ hc
  obtain ⟨A, hA, ⟨e⟩⟩ := ha i
  let Y := B.F.obj i
  let π := e.hom ≫ Y.π
  have hπ : IsEtaleLocalDescription π := Y.etale.isOpenImmersion_comp e.hom
  let W := AnalyticEtale.mk π hπ
  let w : W ⟶ Y := homMk e.hom rfl
  let v : Y ⟶ W := homMk e.inv (e.inv_hom_id_assoc Y.π)
  have eq : v ≫ w = 𝟙 _ := (toAdic X).map_injective (by
    rw [Functor.map_comp, CategoryTheory.Functor.map_id]
    exact e.inv_hom_id)
  have test := along_chart H d hc e π hπ w rfl U hU (leg S B i ≫ (ν S).map v)
  erw [Category.assoc, ← Functor.map_comp, eq, CategoryTheory.Functor.map_id, Category.comp_id] at test
  exact test

/-- The single-step theorems and the ordinary stage test give the full
Čech data on the fixed strong chart collection. -/
theorem data_of_laurent (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Analytification.ground c.C).space) (H : LaurentStageTest c hX u) :
    PerfectoidCechData c hX u (perfectoidCharts hX p.val) := by
  obtain ⟨preserve, step⟩ := TowerTrace.stepPerfectoid_and_stepExact c u hX
  exact data_of_steps c hX u preserve step (affinoidStageTest_of_laurent c hX u H)

end

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
