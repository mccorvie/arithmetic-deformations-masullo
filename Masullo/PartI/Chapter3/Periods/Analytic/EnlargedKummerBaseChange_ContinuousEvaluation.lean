module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_WittEvaluation
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Sheaf
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_CochainEvaluation

/-!
# Continuous evaluation under a change of Kummer chart

Paper: Complete I.3.5.3.1–2, pp. 102–104. The two Witt identifications transport the change of
analytic sections to the explicit map of continuous cochains.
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

local notation "Gₛ" => gamma q (Finset.card (Subtype.val s)) O
local notation "Gₜ" => gamma q (Finset.card (Subtype.val t)) O
local notation "Tₛ" k:max => WittVector q (PreTilt (Bₛ k : CommRingCat) q)
local notation "Tₜ" k:max => WittVector q (PreTilt (Bₜ k : CommRingCat) q)
local notation "Dₛ" => WittVector q (PreTilt (Completed c b U) q)
local notation "Dₜ" => WittVector q (PreTilt (Completed c b' V) q)
local notation "Kₛ" => continuousCochains c b U
local notation "Kₜ" => continuousCochains c b' V

local instance weakSourceChange : TopologicalSpace Dₛ := weakTopology c b U
local instance ringSourceChange : IsTopologicalRing Dₛ := topologicalWitt c b U
local instance weakTargetChange : TopologicalSpace Dₜ := weakTopology c b' V
local instance ringTargetChange : IsTopologicalRing Dₜ := topologicalWitt c b' V

theorem continuous_transport (h : Carries c f F G s t) (k : ℕ) (x : Tₛ k) :
    ((chartCochains c f F G s t h).f k).hom (periodNerveWitt c F s k x) =
      periodNerveWitt c G t k (WittVector.map (PreTilt.map q (changeCompleted c f F G s t h k)) x) := by
  rw [chartCochains_eq]
  apply ContinuousMap.ext
  intro g
  refine (Change.cochains_apply (chartChange c f F G s t h) k (periodNerveWitt c F s k x) g).trans ?_
  erw [identified c F s, identified c G t, edgeValues_apply, edgeValues_apply,
    edgeMap_apply, edgeMap_apply, Change.witt]
  have : Fact ¬IsUnit (p.val : (Bₛ k : CommRingCat)) := periodNerve_nonunit c F s k
  have : Fact ¬IsUnit (p.val : (Bₜ k : CommRingCat)) := periodNerve_nonunit c G t k
  refine (period_comp (r := q) _ _ _ (changeCompleted_edge c f F G s t h g).symm x).trans ?_
  rw [← periodMap_eq_map]
  exact (period_comp (r := q) _ _ _ rfl x).symm

theorem continuous_evaluation_change (h : Carries c f F G s t) (k : ℕ) (x : (Kₛ).X k) :
    cochainEvaluation c G t k (((chartCochains c f F G s t h).f k).hom x) =
      (analyticWittPower c f F G s t h k).hom (cochainEvaluation c F s k x) := by
  obtain ⟨y, rfl⟩ := (periodNerveWitt c F s k).surjective x
  have he : (periodNerveWitt c G t k).symm
      (((chartCochains c f F G s t h).f k).hom (periodNerveWitt c F s k y)) =
        WittVector.map (PreTilt.map q (changeCompleted c f F G s t h k)) y :=
    (periodNerveWitt c G t k).symm_apply_eq.mpr (continuous_transport c f F G s t h k y)
  have he' : cochainEvaluation c F s k (periodNerveWitt c F s k y) = (Ψ k) y := by
    rw [cochainEvaluation_eq]
    exact congrArg (Ψ k) ((periodNerveWitt c F s k).symm_apply_apply y)
  rw [cochainEvaluation_eq, he']
  exact (congrArg (Ψ' k) he).trans (witt_identification c f F G s t h k y).symm

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
