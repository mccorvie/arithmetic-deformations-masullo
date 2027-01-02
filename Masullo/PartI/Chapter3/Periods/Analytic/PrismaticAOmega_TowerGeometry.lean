module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerGeometry_Induction
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerGeometry_Exact
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerGeometry_Perfectoid
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Stage_Analytic
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Reduction of the tower argument to a single relative finite étale step

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6.
The fixed target is unchanged throughout the tower. The two tests
on single steps are independent. One concerns the completed integral
ring and the other is on the actual uncompleted functions modulo p.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerGeometry

open CategoryTheory CategoryTheory.Limits Opposite ProEtale Stacks.CechSite

open ProEtaleAcyclicity TauCeti TauCeti.Perfectoid AnalyticSite Analytification
open scoped NormedField Valued nonZeroDivisors
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Towers

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
local notation "T" => FiniteEtaleTower S
local notation "copies" X:max n:max => fun _ : Fin (n + 1) => X

/-- A single relative transition is a tower. -/
theorem singleTower {V W : Pro C} {f : V ⟶ W} (h : Relative S.transition f) :
    T f :=
  MorphismProperty.le_multiplicativeClosure _ f.unop
    (MorphismProperty.le_transfiniteCompositions _ _ h)

/-- Integral perfectoidness on the source of every finite étale tower follows
from the same assertion for one relative transition over the original base. -/
theorem perfectoid_tower (G : FibreProducts S) (Γ : Cᵒᵖ ⥤ CommRingCat.{0})
    {U : (objects S).FullSubcategory} {p : ℕ} [Fact p.Prime]
    (r : Γ.obj (op (⊤_ C))) (hr : r ^ p = p) (reg : ∀ i, (p : Γ.obj i) ∈ (Γ.obj i)⁰)
    (step : ∀ A : Over U, Relative S.transition A.hom.hom →
      IsIntegralPerfectoid p ((completedColimit S Γ p).obj (op A.left)))
    (A : Over U) (ha : T A.hom.hom) :
    IsIntegralPerfectoid p ((completedColimit S Γ p).obj (op A.left)) := by
  refine tower_induction S G (fun V => IsIntegralPerfectoid p
    ((completedColimit S Γ p).obj (op V.left))) step ?_ A ha
  intro I _ _ F c hc _ _ h
  have := IsCofiltered.isConnected I
  exact perfectoid_limit S Γ (c := (Over.forget U).mapCone c)
    (isLimitOfPreserves (Over.forget U.obj) hc) r hr reg h

/-- No new scalar loss at successor or limit stages. -/
theorem modExact_tower (G : FibreProducts S) (Γ : Cᵒᵖ ⥤ CommRingCat.{0})
    {U : (objects S).FullSubcategory} {p : Nat.Primes} [hp : Fact p.val.Prime] (d : Cyclo p)
    (b : 𝒪[d.C] →+* Γ.obj (op (⊤_ C))) (x : 𝒪[d.C])
    (step : ∀ A : Over U, Relative S.transition A.hom.hom →
      ∀ [∀ n : ℕ, HasProduct (copies A n)], Exact S Γ d b A x)
    (A : Over U) (ha : T A.hom.hom) [∀ n : ℕ, HasProduct (copies A n)] :
    Exact S Γ d b A x := by
  let Q (V : Over U) := ∀ [∀ n : ℕ, HasProduct (copies V n)], Exact S Γ d b V x
  suffices h : Q A from h
  refine tower_induction S G Q (fun V hv => @step V hv) ?_ A ha
  intro I _ _ F c hc h ht good
  have : ∀ (i : I) (n : ℕ), HasProduct (copies (F.obj i) n) :=
    fun i n => tower_products S G (F.obj i).hom (h i) n
  intro hprod
  exact modExact_limit S Γ d b G hc h ht x (fun i => good i)

end Towers

section Analytic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (d : Cyclo p) {X : AdicSpace.{0}}

/-- Use strongly noetherian affinoid presentations here. General admissible
Tate presentations are treated by the initial covering condition. -/
@[expose] def perfectoidCharts (hX : X.IsLocallyNoetherianAnalytic) (l : ℕ) [Fact l.Prime] :
    Set (AnalyticProEtale X hX) :=
  letI := AnalyticEtale.finiteLimits hX
  {U | U ∈ charts (ProEtale.analyticData X hX) (affinoids X) ∧
    IsIntegralPerfectoid l (analyticPlusRing hX l U)}

/-- The geometric test on a single finite étale surjective pullback. -/
@[expose] def StepPerfectoid (hX : X.IsLocallyNoetherianAnalytic) (l : ℕ) [Fact l.Prime] : Prop :=
  ∀ U ∈ perfectoidCharts hX l, ∀ A : Over U,
    Relative (ProEtale.analyticData X hX).transition A.hom.hom →
    IsIntegralPerfectoid l (analyticPlusRing hX l A.left)

/-- The residue test on a single finite étale surjective pullback.
Its products exist independently of the perfectoid test. -/
@[expose] def StepExact (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Analytification.ground d.C).space) : Prop :=
  letI := AnalyticEtale.finiteLimits hX
  ∀ U ∈ perfectoidCharts hX p.val,
    ∀ (A : Over U) (ha : Relative (ProEtale.analyticData X hX).transition A.hom.hom),
    let hprod : ∀ n : ℕ, HasProduct (fun _ : Fin (n+1) => A) :=
      fun n => tower_products (ProEtale.analyticData X hX) (analyticFibreProducts X hX) A.hom
        (singleTower (ProEtale.analyticData X hX) ha) n
    ∀ x : 𝒪[d.C], ¬ IsUnit x →
      @Exact _ _ (AnalyticEtale.finiteLimits hX) (ProEtale.analyticData X hX) (analyticPlus X) U
        p hp d (analyticScalars d (geometricScalars d u) hX) A hprod x

include d in
/-- Present the tower above an affinoid stage and use the completed
Frobenius criterion over the fixed target. -/
theorem charts_stable (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Analytification.ground d.C).space) (step : StepPerfectoid hX p.val) :
    TowerStable (ProEtale.analyticData X hX) (perfectoidCharts hX p.val) := by
  let _ := AnalyticEtale.finiteLimits hX
  intro U V f hf hu
  constructor
  · obtain ⟨I, _, _, A, hA, h⟩ := hu.1
    let i : I := Classical.choice IsCofiltered.nonempty
    have M := analytic_charts X hX
    obtain ⟨J, _, _, W, hW, hw⟩ :=
      over_leg (ProEtale.analyticData X hX) (analyticGeometry X hX) M.laws f hf A hA i
    refine ⟨J, inferInstance, inferInstance, W, hW, fun j => ?_⟩
    obtain ⟨g, hg, _⟩ := hw j
    exact M.transition g hg (h i)
  · have : IsAbsolutelyIntegrallyClosed 𝒪[d.C] :=
      .of_isIntegrallyClosed_of_isAlgClosed d.C
    obtain ⟨a, ha⟩ := IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq (p.val : 𝒪[d.C]) hp.out.pos
    let b := analyticScalars d (geometricScalars d u) hX
    have he : (b a) ^ p.val = p.val := by rw [← map_pow, ha, map_natCast]
    exact perfectoid_tower (ProEtale.analyticData X hX) (analyticFibreProducts X hX)
      (analyticPlus X) _ he (analytic_regular d u) (step U hu) (Over.mk f) hf

/-- The actual singleton Cartan cover of any small tower is almost exact. -/
theorem tower_exact (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Analytification.ground d.C).space)
    (stable : TowerStable (ProEtale.analyticData X hX) (perfectoidCharts hX p.val))
    (step : StepExact d hX u) {U V : AnalyticProEtale X hX}
    (hu : U ∈ perfectoidCharts hX p.val) (t : V ⟶ U)
    (ht : FiniteEtaleTower (ProEtale.analyticData X hX) t.hom) :
    letI := AnalyticEtale.finiteLimits hX
    towerCartan (ProEtale.analyticData X hX) (analyticFibreProducts X hX) stable hu t ht ∈
      exactCovers d hX u (perfectoidCharts hX p.val) U := by
  let _ := AnalyticEtale.finiteLimits hX
  intro x hx
  exact @modExact_tower _ _ (AnalyticEtale.finiteLimits hX) (ProEtale.analyticData X hX)
    (analyticFibreProducts X hX) (analyticPlus X) U p hp d
    (analyticScalars d (geometricScalars d u) hX) x
    (fun A ha _ => step U hu A ha x hx) (Over.mk t) ht
    (tower_products (ProEtale.analyticData X hX) (analyticFibreProducts X hX) t ht)

/-- Combining the finite-stage test and the two single-step tests gives
the Čech criterion on the strongly noetherian chart collection. -/
theorem data_of_steps (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Analytification.ground d.C).space)
    (preserve : StepPerfectoid hX p.val) (step : StepExact d hX u)
    (finite : AffinoidStageTest d hX u (perfectoidCharts hX p.val)) :
    PerfectoidCechData d hX u (perfectoidCharts hX p.val) := by
  let _ := AnalyticEtale.finiteLimits hX
  have stable : TowerStable (ProEtale.analyticData X hX) (perfectoidCharts hX p.val) :=
    charts_stable d hX u preserve
  refine ⟨fun _ h => h.2,
    reached_of_separate (ProEtale.analyticData X hX) (analyticFibreProducts X hX) ?_ ?_⟩
  · exact relative_of_stage _ (analyticGeometry X hX) (analytic_charts X hX) finite
  rintro U hU R ⟨V, t, hr, ht⟩
  exact reached_tower (ProEtale.analyticData X hX) (analyticFibreProducts X hX) stable hU t ht
    (tower_exact d hX u stable step hU t ht) hr

/-- Direct cover variant of the stage and tower criterion. The only tower
inputs are single relative steps over the indicated charts. -/
theorem obligation_of_steps (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Analytification.ground d.C).space)
    (preserve : StepPerfectoid hX p.val) (step : StepExact d hX u)
    (finite : AffinoidStageTest d hX u (perfectoidCharts hX p.val))
    (first : ∀ Y, AdmissibleAffinoidPerfectoid hX p.val Y →
      Y ∈ perfectoidCharts hX p.val ∨ ∃ E : CartanCover (ProEtale.analyticTopology X hX)
        (perfectoidCharts hX p.val) Y, E ∈ exactCovers d hX u (perfectoidCharts hX p.val) Y) :
    PerfectoidCechObligation d hX u :=
  obligation_of_initial_covers d hX u (data_of_steps d hX u preserve step finite) first

end Analytic

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerGeometry
