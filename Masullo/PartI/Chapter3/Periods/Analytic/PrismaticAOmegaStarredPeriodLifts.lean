module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredPowerModel
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredPeriodLabels

/-!
# The chosen rank-one lifts over all vertices of the labelled test

Paper: Complete, I.3.5.3.1, p. 102. Lift each generator of the specified
regular period presentation at each vertex. The evaluation is compatible
with all simplex operators.
-/

public section
noncomputable section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open FixedCech IntegralQPeriod IntegralSource Selection
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => ProEtale.analyticData X hn
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "V" => units c F
local notation "B" => Completed c b U
local notation "P" => plus c b U
local notation "Qb" => QBase.period c
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)
local notation "G" => gamma q (VerySmallFrame.d F) 𝒪[Cyclo.C c]
local notation "Gₛ" => gamma q (VerySmallFrame.d F + Finset.card (VerySmallFrame.units F)) 𝒪[Cyclo.C c]
local notation "H" k:max => (Fin k → G)
local notation "Hₛ" k:max => (Fin k → Gₛ)
local notation "Γ" => analyticPlus X
local notation "I" => integralPresheaf S Γ
local notation "Y" k:max => GlobalComparison.frameFibrePowers c F k
attribute [local instance] labelledLimits
local notation "Dₖ" k:max => Functor.obj I (op (PowerPresentation.Z (Y k)))
local notation "Cₖ" k:max => Functor.obj (completedColimit S Γ q) (op (PowerPresentation.Z (Y k)))
local notation "π" => fromSmall c F
local notation "pr" => project c (Fin.castAdd (Finset.card F.units) :
  Fin (VerySmallFrame.d F) → Fin (VerySmallFrame.d F + Finset.card F.units))
local notation "P₂" => plus c b V
local notation "T" => Completed c b V
local notation "LC" k:max => LocallyConstant (Hₛ k) ↥P₂
local notation "N" k:max => PComp(q, LC k)


variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (units c F))]
attribute [local instance] coordinateNonunit integralPerfectoid nComplete nerve_nonunit perfectoid_nerve
  frameNerve_nonunit framePower_perfectoid

local notation "Tₖ" k:max => WittVector q (PreTilt (Cₖ k : CommRingCat) q)
local notation "YV" k:max => WittVector q (PreTilt (N k) q)
local notation "Tests" => Functor.Elements (CategoryTheory.Functor.obj (qPoints Qb) (op E))
local notation "sc" k:max => RingHom.comp (model c F k) (algebraMap (QBase.V (QBase.period c)) Model)
local notation "sc₁" k:max => RingHom.comp (FrameNerve.model c F k)
  (algebraMap (QBase.V (QBase.period c)) Model)

open scoped TensorProduct Simplicial
variable (D : Stabilized F) {k n : ℕ}
local notation "nL" => VerySmallFrame.d F + Finset.card (VerySmallFrame.units F)
local notation "φ" => JacksonLog.fibre E
local notation "P₀" => present c D.q E φ
local notation "L₀" => periodLabel D.q E φ
local notation "W" => WittVector q (PreTilt T q)

/-- Evaluate a stabilized generator at the specified vertex. -/
def generator (i : Fin (k+1)) (j : Fin ((nL)+D.e)) : YV k :=
  periodMap q (Starred.vertexMap c b V i) (D.value c j)

theorem generator_point (i : Fin (k+1)) (j : Fin ((nL)+D.e)) (g : Hₛ k) :
    periodMap q (Starred.point c b V g) (generator c F D i j) =
      AOmega.wittAction c b V (Fin.partialProd g i) (D.value c j) :=
  vertex_period c b V i g _

theorem generator_delta (i : Fin (k+1)) (j : Fin ((nL)+D.e)) :
    DeltaRing.delta q (generator c F D i j) = 0 :=
  ((isDeltaMap_wittVector (periodMap q (Starred.vertexMap c b V i))).map_delta _).symm.trans
    ((congrArg _ (D.value_delta c j)).trans (map_zero _))

theorem generator_reduce (i : Fin (k+1)) (j : Fin ((nL)+D.e)) :
    WittVector.fontaineTheta (N k) q (generator c F D i j) =
      model c F k ((P₀).coord Qb E j) := by
  refine (periodMap_theta (Starred.vertexMap c b V i) (D.value c j)).trans ?_
  refine (congrArg (Starred.vertexMap c b V i) (D.value_reduce c j)).trans ?_
  refine (vertex_input c F i (L₀ j)).trans ?_
  exact congrArg (model c F k) (present_coord c D.q E φ j).symm

theorem generator_operator (σ : Fin (k+1) → Fin (n+1)) (i : Fin (k+1)) (j : Fin ((nL)+D.e)) :
    (arrow c F σ).hom.map.right.hom.toRingHom (generator c F D i j) =
      generator c F D (σ i) j := by
  refine (arrow_apply c F σ _).trans ?_
  exact period_comp (r := q) _ _ _ (operator_vertex c b V σ i) (D.value c j)

/-- All blocks lift the same point of the given model. -/
@[expose] def lifts (m : SimplexCategory) : QLifts Qb E P₀ m (point c F m.len) where
  x i j := generator c F D i j
  delta i j := generator_delta c F D i j
  reduce i j := (wittPoint_reduce c (sc m.len) (reg_nerve c b V m.len)
    (model c F m.len) (fun _ => rfl) _ _).mpr (generator_reduce c F D i j)

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
