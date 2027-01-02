module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredFrameValue
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredOperators
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralSource_Tables

/-!
# From the geometric powers of the frame to the labelled tower

Paper: Complete, I.3.5.3.1, p. 102. Pull back by restricting the tuples
of deck transformations and extending the integral coefficient ring.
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
local instance labelledLimits : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn
local notation "Dₖ" k:max => Functor.obj I (op (PowerPresentation.Z (Y k)))
local notation "Cₖ" k:max => Functor.obj (completedColimit S Γ q) (op (PowerPresentation.Z (Y k)))
local notation "π" => fromSmall c F
local notation "pr" => project c (Fin.castAdd (Finset.card F.units) :
  Fin (VerySmallFrame.d F) → Fin (VerySmallFrame.d F + Finset.card F.units))
local notation "P₂" => plus c b V
local notation "T" => Completed c b V
local notation "LC" k:max => LocallyConstant (Hₛ k) ↥P₂
local notation "N" k:max => PComp(q, LC k)

theorem fromSmall_eq :
    fromSmall c F = EnlargedKummer.reindex c b U V _ (units_left c F) := by
  apply TowerMap.ext_roots
  intro n i
  rw [fromSmall_root, reindex_root]

private def tupleProjection (k : ℕ) : C(Hₛ k, H k) where
  toFun g := pr ∘ g
  continuous_toFun := by
    have h : Continuous pr := by
      apply continuous_induced_rng.mpr
      refine continuous_pi fun n => continuous_pi fun i => ?_
      simp only [Function.comp_def, project_apply]
      exact (continuous_apply (Fin.castAdd (Finset.card (VerySmallFrame.units F)) i)).comp
        ((continuous_apply n).comp continuous_subtypeVal)
    exact continuous_pi fun i => h.comp (continuous_apply i)

/-- Reindex each tuple and pull back its coefficients. -/
def integral (k : ℕ) : (Dₖ k : CommRingCat) →+* LC k :=
  (LocallyConstant.mapRingHom (π).onPlus).comp
    ((LocallyConstant.comapRingHom (tupleProjection c F k)).comp
      (frameNerveIntegral c E F k).toRingHom)

theorem integral_apply (k : ℕ) (x : (Dₖ k : CommRingCat)) (y : Hₛ k) :
    integral c F k x y = (π).onPlus (frameNerveIntegral c E F k x (pr ∘ y)) := by rfl

variable {k n : ℕ}

theorem integral_natural (σ : Fin (k+1) → Fin (n+1)) :
    (integral c F n).comp (FrameNerve.select c F σ) =
      (integralReparam c b V (start σ) (edges σ)).comp (integral c F k) := by
  apply RingHom.ext
  intro x
  apply LocallyConstant.ext
  intro y
  have h (i : Fin (k+1)) :
      Fin.partialProd (pr ∘ y) (σ i) =
        pr (start σ y) * Fin.partialProd (pr ∘ edges σ y) i := by
    rw [← map_vertex, ← map_vertex, ← map_mul, ← vertices σ y]
  rw [RingHom.comp_apply, RingHom.comp_apply, integral_apply, integralReparam_apply, integral_apply]
  refine (congrArg (π).onPlus
    (frameNerveIntegral_select c E F σ x (pr ∘ edges σ y) (pr ∘ y) (pr (start σ y)) h)).trans ?_
  rw [fromSmall_eq, plusAction_reindex]

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
