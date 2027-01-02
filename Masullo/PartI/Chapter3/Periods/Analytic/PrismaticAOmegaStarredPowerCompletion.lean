module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredPower
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralSource_Completed

/-!
# Completion and the lift of the geometric powers

Paper: Complete, I.3.5.3.1, p. 102. The map into completed functions on
the labelled tower respects all operators and the structural point.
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


/-- Geometric pullback to the completed ring of locally constant functions. -/
def pull (k : ℕ) : (Cₖ k : CommRingCat) →+* N k :=
  (KummerTorus.extend q (integral c F k).toIntAlgHom).toRingHom

theorem pull_of (k : ℕ) (x : (Dₖ k : CommRingCat)) :
    pull c F k (algebraMap (Dₖ k : CommRingCat) PComp(q, (Dₖ k : CommRingCat)) x) =
      algebraMap (LC k) (N k) (integral c F k x) :=
  KummerTorus.extend_of q (integral c F k).toIntAlgHom x

variable {k n : ℕ}

theorem pull_natural (σ : Fin (k+1) → Fin (n+1)) :
    (pull c F n).comp (FrameNerve.choose c F σ) =
      (operator c b V σ).comp (pull c F k) := by
  have : IsAdicComplete (Ideal.span {(q : N n)}) (N n) := KummerTorus.complete q (LC n)
  apply EtaleKummerTower.completion_ext q (A := (Dₖ k : CommRingCat))
  intro x
  refine (congrArg (pull c F n) (FrameNerve.choose_of c F σ x)).trans ?_
  refine (pull_of c F n (FrameNerve.select c F σ x)).trans ?_
  refine (congrArg (algebraMap (LC n) (N n)) (DFunLike.congr_fun (integral_natural c F σ) x)).trans ?_
  refine Eq.trans ?_ (congrArg (operator c b V σ) (pull_of c F k x)).symm
  exact (KummerTorus.extend_of q
    (integralReparam c b V (start σ) (edges σ)).toIntAlgHom (integral c F k x)).symm

/-- The structural point induced by the original integral model. -/
@[expose] def model (k : ℕ) : Model →+* N k :=
  (pull c F k).comp (FrameNerve.model c F k)

theorem operator_model (σ : Fin (k+1) → Fin (n+1)) (x : Model) :
    operator c b V σ (model c F k x) = model c F n x := by
  refine (DFunLike.congr_fun (pull_natural c F σ) (FrameNerve.model c F k x)).symm.trans ?_
  exact congrArg (pull c F n) (FrameNerve.choose_model c F σ x)

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Labelled
