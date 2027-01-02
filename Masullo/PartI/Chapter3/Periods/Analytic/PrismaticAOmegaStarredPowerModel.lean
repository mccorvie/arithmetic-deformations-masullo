module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredPowerTests
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralSource_Values
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredVertexMap

/-!
# Coordinates of the labelled test over the geometric model

Paper: Complete, I.3.5.3.1, p. 102. The reduction of a vertex
over a function of the original algebra is the model's structural map.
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

open JacksonLog
variable {k : ℕ}

theorem point_pull (g : Hₛ k) :
    (Starred.point c b V g).comp (pull c F k) =
      (π).completed.comp (FrameNerve.atEdge c F (pr ∘ g)) := by
  apply EtaleKummerTower.completion_ext q (A := (Dₖ k : CommRingCat))
  intro x
  refine (congrArg (Starred.point c b V g) (pull_of c F k x)).trans ?_
  refine (point_of c b V g (integral c F k x)).trans ?_
  refine (congrArg (finish c b V) (integral_apply c F k x g)).trans ?_
  exact ((congrArg (π).completed (FrameNerve.atEdge_of c F (pr ∘ g) x)).trans
    ((π).completed_finish _)).symm


theorem model_input (a : E.obj) (g : Hₛ k) :
    Starred.point c b V g (model c F k (integralInput Qb E a)) = baseValue c F a := by
  refine (DFunLike.congr_fun (point_pull c F g)
    (FrameNerve.model c F k (integralInput Qb E a))).trans ?_
  rw [RingHom.comp_apply, FrameNerve.atEdge_model, ← formalEquiv_functions,
    RingEquiv.symm_apply_apply, ← toCompleted_base c b U 0]
  exact fromSmall_level c F a

theorem vertex_input (i : Fin (k+1)) (a : E.obj) :
    Starred.vertexMap c b V i (baseValue c F a) = model c F k (integralInput Qb E a) := by
  apply point_ext c b V
  intro g
  rw [point_vertexMap, baseValue_fixed, model_input]

theorem point_restrict (g : Hₛ k) (x : Tₖ k) :
    periodMap q (Starred.point c b V g) ((move c F k).hom.map.right.hom.toRingHom x) =
      liftWitt c F (frameNerveWitt c E F k x (pr ∘ g)) := by
  erw [move_apply, FrameNerve.atEdge_witt, ← liftWitt_period]
  refine (period_comp (r := q) _ _ _ (point_pull c F g) x).trans ?_
  exact (period_comp (r := q) _ _ _ rfl x).symm

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
