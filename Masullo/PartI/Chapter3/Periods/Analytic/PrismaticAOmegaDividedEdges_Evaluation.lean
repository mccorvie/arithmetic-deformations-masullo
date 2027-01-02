module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDividedEdges_Adjacent
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredGeometric
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralLift_Linear

/-!
# The labelled evaluation is divisible

Paper: Complete I.3.5.3.1, pp. 102–103. On the entire normalized stabilized nerve the q-PD interval argument gives one factor of μ per ordinary vertex beyond the first. The proof retains the comparison for every stabilization.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled

open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open Ideal KummerTorus EtaleKummerTower EnlargedKummer PeriodChart
open Masullo.Foundations.ChartSite AlgebraicTopology NormalizedLimit
open IntegralQPeriod GlobalComparison IntegralSource FixedCech
open scoped NormedField Valued Simplicial TensorProduct

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (units c F))]
attribute [local instance] coordinateNonunit integralPerfectoid nComplete nerve_nonunit perfectoid_nerve
  frameNerve_nonunit framePower_perfectoid wNerve rNerve labelledBase
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "V" => units c F
local notation "W₀" => Ainf c
local notation "Qb" => QBase.period c
local notation "PC" => coefficients (diagram c F)
local notation "PM" => levelModules (coefficients (diagram c F))
local notation "CC" => continuousCochains c b V
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat W₀ : Type 1)
local notation "FPC" => coefficients (FrameNerve.diagram c F)
variable (D : Stabilized F)
local notation "P₀" => present c D.q E (JacksonLog.fibre E)
variable [d : SmallEnvelopes (.period c) E (present c D.q E (JacksonLog.fibre E))]
local notation "SM" => smallNerve Qb E P₀
local notation "M" => levelModules (smallNerve Qb E P₀)
local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)
local notation "Gₛ" => gamma q (VerySmallFrame.d F + Finset.card (VerySmallFrame.units F)) 𝒪[Cyclo.C c]
local notation "Hₛ" k:max => (Fin k → Gₛ)
local notation "P₂" => plus c b V
local notation "T" => Completed c b V
local notation "W" => WittVector q (PreTilt T q)
local notation "LC" k:max => LocallyConstant (Hₛ k) ↥P₂
local notation "N" k:max => PComp(q, LC k)
local notation "YV" k:max => WittVector q (PreTilt (N k) q)
local notation "ι" => towerScalars c b V

theorem ordinary_point (k : ℕ) (x : (normComplex M).X k) (g : Hₛ k) :
    (show C(Hₛ k, W) from ((ordinary c F D).f k).hom x) g =
      EtaleKummerTower.periodMap q (Starred.point c b V g)
        ((evaluate c F D (d.env ⦋k⦌)).hom.map.right.hom.toRingHom x.val) := by
  let v : YV k := ((comparison c F D).app ⦋k⦌).hom x.val
  refine (congrArg (fun a : C(Hₛ k, W) => a g) (complex_value c F k v)).trans ?_
  exact point_witt c b V v g

theorem ordinary_power (k : ℕ) (x : (normComplex M).X k) (g : Hₛ k) :
    ι μ ^ k ∣ (show C(Hₛ k, W) from ((ordinary c F D).f k).hom x) g := by
  cases k with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n =>
    have hx : QInterval.normalized (s := d) (n := n) (((inclusion M).f (n+1)).hom x) :=
      (mem_cosimplicialNormSubmodule_succ M n _).mp
        (show (((inclusion M).f (n+1)).hom x) ∈ cosimplicialNormSubmodule M (n+1) from
          Subtype.property x)
    have hp := QInterval.power hx (nerve_regular c F (n+1)) (lifts c F D ⦋n+1⦌)
      (lifts_adjacent c F D) (evaluate c F D (d.env ⦋n+1⦌))
      (fun i j => evaluate_X c F D (d.env ⦋n+1⦌) i j)
    have hq := map_dvd (EtaleKummerTower.periodMap q (Starred.point c b V g)) hp
    erw [map_pow, nerve_param_point c F (n+1) g] at hq
    erw [ordinary_point c F D]
    exact hq

theorem ordinary_factors (k : ℕ) :
    IntegralLift.Factors (μ ^ k) ((ordinary c F D).f k) := by
  intro x
  obtain ⟨y,hy⟩ := QInterval.continuous_division c b V _ k (ordinary_power c F D k x)
  refine ⟨y, ContinuousMap.ext fun g => ?_⟩
  change _ = ι (μ ^ k) * y g
  rw [map_pow]
  exact hy g

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
