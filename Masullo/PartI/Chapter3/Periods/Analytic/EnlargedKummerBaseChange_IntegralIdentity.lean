module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_SectionEvaluation
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_TensorPullback

/-!
# Integral identification on the actual geometric powers

Paper: Complete I.3.5.3.1–2, pp. 102–104. The integral presheaf pullback is the ring map used
for the finite-level Kummer action. Equality holds on arbitrary sections.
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

theorem integral_identification (h : Carries c f F G s t) (k : ℕ) (x : (Iₛ).obj (op (Z k).Z)) :
    analyticIntegral c f F G s t h k x = changeIntegral c f F G s t h k x := by
  obtain ⟨n, y, rfl⟩ := integral_surj c F s k x
  have e := ConcreteCategory.congr_hom (analyticIntegral_leg c f F G s t h k n) y
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at e
  apply (periodNerveIntegral c G t k).injective
  apply LocallyConstant.ext
  intro g
  erw [e, changeIntegral_apply]
  apply Subtype.ext
  refine (period_tensor_eval c G t k n _ g).trans ?_
  refine (actual_tensor c f F G s t h k n y g).trans ?_
  refine (congrArg (chartChange c f F G s t h).generic (period_tensor_eval c F s k n y ((project c (chartChange c f F G s t h).index) ∘ g)).symm).trans ?_
  exact ((chartChange c f F G s t h).onPlus_val _).symm

theorem integral_identification_hom (h : Carries c f F G s t) (k : ℕ) :
    analyticIntegral c f F G s t h k = CommRingCat.ofHom (changeIntegral c f F G s t h k) :=
  CommRingCat.hom_ext (RingHom.ext (integral_identification c f F G s t h k))

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
