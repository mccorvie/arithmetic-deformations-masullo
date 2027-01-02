module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaLabelledChange_Coordinates
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredPowerTests
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredPowerModel

/-!
# Changing the tower of the labelled nerve

Paper: Complete I.3.5.3.1, pp. 102–103. Each point of the enlarged group gives a morphism of the pointed tests over the same completed model.
-/

public section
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
local notation "b" => coeff c F
local notation "V" => units c F
local notation "Qb" => QBase.period c
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)
local notation "Gₛ" => gamma q (VerySmallFrame.d F + Finset.card (VerySmallFrame.units F)) 𝒪[Cyclo.C c]
local notation "Hₛ" k:max => (Fin k → Gₛ)
local notation "P₂" => plus c b V
local notation "T" => Completed c b V
local notation "LC" k:max => LocallyConstant (Hₛ k) ↥P₂
local notation "N" k:max => PComp(q, LC k)


variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (units c F))]
attribute [local instance] coordinateNonunit integralPerfectoid nComplete nerve_nonunit perfectoid_nerve
  frameNerve_nonunit framePower_perfectoid
local notation "YV" k:max => WittVector q (PreTilt (N k) q)
local notation "Tests" => Functor.Elements (CategoryTheory.Functor.obj (qPoints Qb) (op E))
local notation "sc" k:max => RingHom.comp (model c F k) (algebraMap (QBase.V (QBase.period c)) Model)

open scoped TensorProduct Simplicial
local notation "nL" => VerySmallFrame.d F + Finset.card (VerySmallFrame.units F)
local notation "W₀" => WittVector q (PreTilt O q)
local notation "W" => WittVector q (PreTilt T q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)
attribute [local instance] wNerve rNerve

open GlobalComparison
variable (s : Set.Ici (F.completedUnits (.period c)))
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
local notation "Z" => periodUnits c F s
local notation "G₃" => gamma q s.val.card O
local notation "K₃" => kummerRepresentation c b Z
local notation "W₃" => WittVector q (PreTilt (Completed c b Z) q)
local notation "τ" => project c (location c F s)
local notation "pr" => project c (Fin.castAdd (Finset.card F.units) :
  Fin (VerySmallFrame.d F) → Fin (VerySmallFrame.d F + Finset.card F.units))

attribute [local instance] evaluationPerfectoid
variable {k : ℕ}

/-- Evaluate on the restricted tuple, then pass to the larger tower. -/
def edgeL (g : Fin k → G₃) : N k →+* Completed c b Z :=
  (toLarger c F s).completed.comp (Starred.point c b V (τ ∘ g))

theorem edgeL_model (g : Fin k → G₃) (z : Model) :
    edgeL c F s g (model c F k z) = modelToTower c F s z := by
  have e : pr ∘ (τ ∘ g) = project c (frameSlots c F s) ∘ g :=
    funext fun i => project_comp c F s (g i)
  refine (congrArg (toLarger c F s).completed (DFunLike.congr_fun
    (point_pull c F (τ ∘ g)) (FrameNerve.model c F k z))).trans ?_
  rw [RingHom.comp_apply, e, ← TowerMap.completed_comp, reindexing,
    ← RingHom.comp_apply, ← FrameNerve.pull_edge, RingHom.comp_apply,
    FrameNerve.pull_model, edge_model]

/-- Evaluation in the enlarged tower, as a morphism of pointed tests. -/
def toEdge (g : Fin k → G₃) : point c F k ⟶ normalizedPoint c F s :=
  wittPointMap c (sc k) (reg_nerve c b V k) (model c F k)
    (modelScalars c F s) (completedRegular c b Z) (modelToTower c F s)
    (fun _ => rfl) (fun _ => rfl) (edgeL c F s g) (edgeL_model c F s g)

theorem toEdge_period (g : Fin k → G₃) (x : YV k) :
    (toEdge c F s g).hom.map.right.hom.toRingHom x =
      EtaleKummerTower.periodMap q (edgeL c F s g) x :=
  wittPointMap_apply c (sc k) (reg_nerve c b V k) (model c F k)
    (modelScalars c F s) (completedRegular c b Z) (modelToTower c F s)
    (fun _ => rfl) (fun _ => rfl) (edgeL c F s g) (edgeL_model c F s g) x

theorem edgeL_period (g : Fin k → G₃) :
    EtaleKummerTower.periodMap q (edgeL c F s g) =
      (largerWitt c F s).comp (EtaleKummerTower.periodMap q (Starred.point c b V (τ ∘ g))) := by
  rw [largerWitt_period]
  exact EtaleKummerTower.periodMap_comp (toLarger c F s).completed (Starred.point c b V (τ ∘ g))

theorem toEdge_apply (g : Fin k → G₃) (x : YV k) :
    (toEdge c F s g).hom.map.right.hom.toRingHom x =
      largerWitt c F s (EtaleKummerTower.periodMap q (Starred.point c b V (τ ∘ g)) x) :=
  (toEdge_period c F s g x).trans (DFunLike.congr_fun (edgeL_period c F s g) x)

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
