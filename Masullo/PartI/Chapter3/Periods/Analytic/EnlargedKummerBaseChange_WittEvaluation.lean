module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_CompletedPowers
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_IntegralIdentity
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_WittSections
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalModelMorphisms

/-!
# Witt sections of the geometric Kummer powers

Paper: Complete I.3.5.3.1–2, pp. 102–104. Pulling sections along the analytic comparison gives
the map on the rings used for the changing Kummer tests.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open scoped NormedField Valued nonZeroDivisors Classical

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

open Masullo.Foundations.ChartSite

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E E' E'' : smoothZ.FullSubcategory} (f : E ⟶ E') (g : E' ⟶ E'')
  (F : VerySmallFrame E.obj) (G : VerySmallFrame E'.obj) (H : VerySmallFrame E''.obj)
  (s : Set.Ici (F.completedUnits (.period c))) (t : Set.Ici (G.completedUnits (.period c)))
  (v : Set.Ici (H.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "Qb" => QBase.period c
local notation "R" => qTarget Qb
local notation "A₀" => Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)
local notation "B₀" => Stage(q, c, VerySmallFrame.d G, VerySmallFrame.torus G, 0)
local notation "C₀" => Stage(q, c, VerySmallFrame.d H, VerySmallFrame.torus H, 0)
local notation "b" => EnlargedKummer.coeff c F
local notation "b'" => EnlargedKummer.coeff c G
local notation "b''" => EnlargedKummer.coeff c H
local notation "U" => periodUnits c F s
local notation "V" => periodUnits c G t
local notation "W" => periodUnits c H v



local notation "Xₛ" => affineGeneric c E
local notation "Xₜ" => affineGeneric c E'
local notation "hₛ" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "hₜ" => affineGeneric_isLocallyNoetherianAnalytic c E'
local notation "m" => affineGenericMap c f
local notation "φ" => affineGeneric.affineMap c f
local notation "bc" => AnalyticEtale.baseChange m hₜ
local notation "Mₛ" n:max => periodModel c F s n
local notation "Mₜ" n:max => periodModel c G t n

open DirectComparison.BasePowers
attribute [local instance] analyticPowerLimits analyticPowerPreserves

local notation "Z" k:max => periodFibrePowers c F s k
local notation "Z'" k:max => periodFibrePowers c G t k
local notation "Wₛ" k:max => PowerPresentation.W (Z k)
local notation "Wₜ" k:max => PowerPresentation.W (Z' k)
local notation "pc" => proChange m hₛ hₜ
local notation "Yₛ" k:max n:max => Functor.obj (Stages.F (Wₛ k)) (op n)
local notation "Yₜ" k:max n:max => Functor.obj (Stages.F (Wₜ k)) (op n)
local notation "aₛ" => AnalyticEtale.toAdic Xₛ
local notation "aₜ" => AnalyticEtale.toAdic Xₜ
local notation "aΓ" => analyticPlus Xₛ
local notation "aΓ'" => analyticPlus Xₜ


attribute [local instance] fibreTarget

local notation "Sₛ" => ProEtale.analyticData Xₛ hₛ
local notation "Sₜ" => ProEtale.analyticData Xₜ hₜ
local notation "Iₛ" => integralPresheaf Sₛ aΓ
local notation "Iₜ" => integralPresheaf Sₜ aΓ'
local notation "Lₛ" k:max => Functor.obj Iₛ (op (PowerPresentation.Z (Z k)))
local notation "Lₜ" k:max => Functor.obj Iₜ (op (PowerPresentation.Z (Z' k)))
local notation "πₛ" k:max n:max => sectionLeg (S := Sₛ) (Y := PowerPresentation.Z (Z k)) (Wₛ k) aΓ n
local notation "πₜ" k:max n:max => sectionLeg (S := Sₜ) (Y := PowerPresentation.Z (Z' k)) (Wₜ k) aΓ' n

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
  [Fact ¬IsUnit (p.val : Completed c (coeff c G) (periodUnits c G t))]

attribute [local instance] periodNerve_nonunit

local notation "Bₛ" k:max => Functor.obj (completedColimit Sₛ aΓ q) (op (PowerPresentation.Z (Z k)))
local notation "Bₜ" k:max => Functor.obj (completedColimit Sₜ aΓ' q) (op (PowerPresentation.Z (Z' k)))
local notation "W₁" => wittSheaf q (tiltedSheaf Sₛ aΓ q)
local notation "W₂" => wittSheaf q (tiltedSheaf Sₜ aΓ' q)
local notation "Ψ" k:max => @wittEvaluation _ _ _ Sₛ p hp aΓ (op (PowerPresentation.Z (Z k)))
  (Bₛ k : CommRingCat) _ (periodNerve_nonunit c F s k) (completionMod q (Lₛ k : CommRingCat))
local notation "Ψ'" k:max => @wittEvaluation _ _ _ Sₜ p hp aΓ' (op (PowerPresentation.Z (Z' k)))
  (Bₜ k : CommRingCat) _ (periodNerve_nonunit c G t k) (completionMod q (Lₜ k : CommRingCat))

/-- Evaluate the actual map of Witt sheaves on the diagram of powers. -/
@[expose] def analyticWittPower (h : Carries c f F G s t) (k : ℕ) :
    (W₁).obj.obj (op (Z k).Z) ⟶ (W₂).obj.obj (op (Z' k).Z) :=
  (wittChange m hₛ hₜ q).hom.app (op (Z k).Z) ≫
    (W₂).obj.map (analyticPower c f F G s t h k).op

theorem witt_identification (h : Carries c f F G s t) (k : ℕ) (x : WittVector q (PreTilt (Bₛ k : CommRingCat) q)) :
    (analyticWittPower c f F G s t h k).hom ((Ψ k) x) =
      (Ψ' k) (WittVector.map (PreTilt.map q (changeCompleted c f F G s t h k)) x) := by
  have hm (z : ModP (Bₛ k : CommRingCat) q) :
      completionMod q (Lₜ k : CommRingCat) (ModP.map q (changeCompleted c f F G s t h k) z) =
        ModP.map q (analyticIntegral c f F G s t h k).hom (completionMod q (Lₛ k : CommRingCat) z) := by
    rw [integral_identification_hom]
    exact completionMod_natural q (CommRingCat.ofHom (changeIntegral c f F G s t h k)) z
  exact @wittEvaluation_change _ _ m p hp (Bₛ k : CommRingCat) (Bₜ k : CommRingCat)
    _ _ (periodNerve_nonunit c F s k) (periodNerve_nonunit c G t k)
    hₛ hₜ _ (op (Z k).Z) (op (Z' k).Z) (analyticPower c f F G s t h k).op
    (completionMod q (Lₛ k : CommRingCat)) (completionMod q (Lₜ k : CommRingCat))
    (changeCompleted c f F G s t h k) hm x

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
