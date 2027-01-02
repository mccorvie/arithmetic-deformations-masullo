module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_WholeStage
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_WholeRow
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_WholeCut
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndrePermanence

/-!
# The covering test on the perfectoid chart collection

Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1 Lemmas 4.5 and 4.10.
Factor a pro-arrow through a finite stage and take the two ordinary
pullbacks at that stage. The right inverse and both memberships in
the original covering sieve use the same two pullback squares.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ProEtaleAcyclicity
open TauCeti Huber AdicSpace AnalyticSite AnalyticEtale Refinement TowerGeometry
open RationalGeometry Ordinary LaurentDetection
open scoped NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
  {U V : (objects S).FullSubcategory} {A Y Z W : C}

private theorem lift_square {m : V ⟶ (ν S).obj W} {v : V ⟶ U} {b : U ⟶ (ν S).obj Y}
    {d : W ⟶ Y} {g : W ⟶ Z} {k : Z ⟶ A} {a : Y ⟶ A} (sq : IsPullback m v ((ν S).map d) b)
    (pb : IsPullback g d k a) :
    (m ≫ (ν S).map g) ≫ (ν S).map k = v ≫ b ≫ (ν S).map a := by
  rw [Category.assoc, ← Functor.map_comp, pb.w, Functor.map_comp, ← Category.assoc, sq.w,
    Category.assoc]

private theorem inverse_of_factor (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) {b : U ⟶ (ν S).obj Y}
    {v : V ⟶ U} {m : V ⟶ (ν S).obj Z} {k : Z ⟶ A} {a : Y ⟶ A}
    (sq : m ≫ (ν S).map k = v ≫ b ≫ (ν S).map a)
    {q : ℕ} {x : Γ.obj (op A)} (hi : ClearedInverse q (Γ.map k.op x)) :
    ClearedInverse q ((integralPresheaf S Γ).map v.op (stageMap S Γ b (Γ.map a.op x))) := by
  have h := hi.map (stageMap S Γ m).hom
  rw [stageMap_target_apply, stageMap_source_apply, ← sq]
  rw [stageMap_target_apply] at h
  exact h

end

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) {X : AdicSpace.{0}}

private theorem mono_openArrow {A B : TateChart.{0}} {π : A.space ⟶ X}
    (hπ : IsEtaleLocalDescription π) (i : B.space ⟶ A.space)
    (hi : PreAdicSpace.IsOpenImmersion i.hom) : Mono (openArrow hπ i hi) := by
  apply (toAdic X).mono_of_mono_map
  exact inferInstanceAs (Mono i)

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Every ordinary binary Laurent
cover passes the mod p Čech test after arbitrary pullback from a perfectoid
chart, with the scalar action from the given geometric map. -/
theorem laurentStageTest (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Analytification.ground c.C).space) : LaurentStageTest c hX u := by
  let := AnalyticEtale.finiteLimits hX
  have := AnalyticEtale.toAdic_preservesPullbacks hX
  let S := ProEtale.analyticData X hX
  intro A _ π hπ f D i hi V hV b
  obtain ⟨I, hI, co, T, ht, ha⟩ := hV.1
  obtain ⟨j, w, rfl⟩ := factor S T b
  let k := fun z ↦ openArrow hπ (i z) (hi z).2.1
  have mk (z) : Mono (k z) := mono_openArrow hπ (i z) (hi z).2.1
  let d := pullback.snd (k true) w
  let e := pullback.snd (k false) w
  have pbL : IsPullback (pullback.fst (k true) w) d (k true) w := IsPullback.of_hasPullback _ _
  have pbR : IsPullback (pullback.fst (k false) w) e (k false) w := IsPullback.of_hasPullback _ _
  let a : (toAdic X).obj (T.F.obj j) ⟶ A.space := (toAdic X).map w
  have hl : Presents ((toAdic X).map d) (a.hom.base ⁻¹' Side.left.domain A f) :=
    (presentsLeft (hi true)).baseChange (pbL.map (toAdic X))
  have hr : Presents ((toAdic X).map e) (a.hom.base ⁻¹' Side.right.domain A f) :=
    (presentsRight (hi false)).baseChange (pbR.map (toAdic X))
  have cov (x : (ProEtale.points S).obj (T.F.obj j)) :
      x ∈ Set.range ((ProEtale.points S).map d) ∨ x ∈ Set.range ((ProEtale.points S).map e) := by
    obtain ⟨z, y, hy⟩ := IsLaurentSide.covers hi (a.hom.base x)
    cases z with
    | true =>
      obtain ⟨t, _, he⟩ := analyticLift X hX pbL y x hy
      exact Or.inl ⟨t, he⟩
    | false =>
      obtain ⟨t, _, he⟩ := analyticLift X hX pbR y x hy
      exact Or.inr ⟨t, he⟩
  obtain ⟨Q⟩ := binaryStages (S := S) T j d e (analyticGeometry X hX) ht cov
  have l := lift_square Q.openLeft pbL
  have r := lift_square Q.openRight pbR
  have hp := pseudoOver c (π ≫ u)
  obtain ⟨n, x, hx⟩ := exists_numerator hp f
  have hiR : ClearedInverse p.val ((analyticPlus X).map (k false).op x) :=
    cleared_right (hi false) hp hx
  have inv := inverse_of_factor (analyticPlus X) r hiR
  obtain ⟨cut⟩ := Q.cut_of_domains hX ha a f hl hr hp hx inv (chart_detector c u hX)
  obtain ⟨O⟩ := exists_stageChart c hX u hV (T.reindex (Over.forget j))
  let μ := analyticScalars c (geometricScalars c u) hX
  have row := Q.rows_of_cut c μ O cut
  obtain ⟨cl, cr, ct⟩ := Q.laurent_charts hX ha a f hl hr
  have stable : TowerStable S (perfectoidCharts hX p.val) :=
    charts_stable c hX u (TowerTrace.stepPerfectoid_and_stepExact c u hX).1
  exact Q.reached_of_row (analyticGeometry X hX) c μ stable
    ⟨cl, row.left⟩ ⟨cr, row.right⟩ ⟨ct, row.meet⟩ row.middle row.difference
    (fun _ h ↦ h) ⟨true, _, l⟩ ⟨false, _, r⟩

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Arbitrary jointly surjective
étale families satisfy the stage test on perfectoid charts. -/
theorem perfectoidAffinoidStageTest (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Analytification.ground c.C).space) : AffinoidStageTest c hX u (perfectoidCharts hX p.val) :=
  affinoidStageTest_of_laurent c hX u (laurentStageTest c hX u)

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The entire perfectoid chart
collection satisfies the Čech condition for every covering sieve. -/
theorem perfectoidChartData (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Analytification.ground c.C).space) : PerfectoidCechData c hX u (perfectoidCharts hX p.val) :=
  data_of_laurent c hX u (laurentStageTest c hX u)

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
