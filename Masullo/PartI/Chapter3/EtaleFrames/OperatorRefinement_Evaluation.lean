module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameCechMap_Nerve
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Cech
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Geometry

/-!
# Evaluation on every enlargement

Paper: Complete I.3.5.3.1, pp. 102–103. The evaluation assertion of tilted acyclicity identifies continuous cochains and the actual Witt Čech complex before décalage, with the prescribed constants.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PeriodCech

open CategoryTheory CategoryTheory.Limits Opposite ProEtale GlobalComparison FixedCech
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

attribute [local instance 2000] frameSheafify frameGrothendieck

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => ProEtale.analyticData X hn
local notation "b" => coeff c F
local notation "U" => periodUnits c F s
local notation "B" => Completed c b U

local instance markedEvaluationPowerLimits : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn
local notation "G" => gamma q s.val.card 𝒪[Cyclo.C c]
local notation "H" k:max => (Fin k → G)
local notation "Γ" => analyticPlus X
local notation "I" => integralPresheaf S Γ
local notation "Z" k:max => periodFibrePowers c F s k

local notation "Dₖ" k:max => Functor.obj I (op (PowerPresentation.Z (Z k)))
local notation "Cₖ" k:max => Functor.obj (completedColimit S Γ q) (op (PowerPresentation.Z (Z k)))

variable [hnp : Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

attribute [local instance] periodNerve_nonunit

local notation "Tₖ" k:max => WittVector q (PreTilt (Cₖ k : CommRingCat) q)
local notation "W" => WittVector q (PreTilt B q)

local instance weakTowerEvaluation : TopologicalSpace W := weakTopology c b U
local instance ringTowerEvaluation : IsTopologicalRing W := topologicalWitt c b U


open TiltedCech Masullo.ADI.Scholze

theorem enlarged_evaluation (h : AdmissibleTiltedAcyclicity c hn (FixedCech.affineGenericBase c E)) (k : ℕ) :
    Function.Bijective (cochainEvaluation c F s k) := by
  have he := h.evaluation (Z k).Z (periodFibrePowers_admissible c F s k)
    (periodNerve_nonunit c F s k).out
  rw [cochainEvaluation_eq]
  have hw : Function.Bijective
      (@wittEvaluation _ _ _ S p hp Γ (op (Z k).Z) (Cₖ k : CommRingCat) _
        (periodNerve_nonunit c F s k) (completionMod q (Dₖ k : CommRingCat))) := by
    rw [@wittEvaluation_eq _ _ _ S p hp Γ (op (Z k).Z) (Cₖ k : CommRingCat) _
      (periodNerve_nonunit c F s k) (completionMod q (Dₖ k : CommRingCat))]
    exact ⟨WittVector.map_injective _ he.1, WittVector.map_surjective _ he.2⟩
  exact hw.comp (periodNerveWitt c F s k).symm.bijective

theorem enlarged_iso (h : AdmissibleTiltedAcyclicity c hn (FixedCech.affineGenericBase c E))
    (h₀ : PreservesConstants c F s) : IsIso (toWittCech c F s h₀) := by
  have hi (k : ℕ) : IsIso ((toWittCech c F s h₀).f k) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    have he : ((toWittCech c F s h₀).f k).hom.toFun =
        (cochainEvaluation c F s k) ∘ ULift.down := by
      funext x
      exact toWittCech_apply c F s h₀ k x.down
    exact (show Function.Bijective ((toWittCech c F s h₀).f k).hom.toFun by
      rw [he]
      exact (enlarged_evaluation c F s h k).comp Equiv.ulift.bijective)
  exact HomologicalComplex.Hom.isIso_of_components _

end Masullo.Foundations.PrismaticSite.AOmega.PeriodCech
