module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_ContinuousEvaluation
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_CechMap
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameCechMap_Completion
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Cech

/-!
# The varying-frame Witt Čech square

Paper: Complete I.3.5.3.1–2, pp. 102–104. The square uses the actual change of analytic
space and the actual module map, prior to décalage or localization.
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


open GlobalComparison FixedCech AlgebraicTopology Masullo.ADI.Scholze ConstantsArrow
open ConstantsAssembly DirectComparison.Refinement
open Masullo.Foundations.ChartSite.NormalizedLimit
open scoped Simplicial

attribute [local instance 2000] frameSheafify frameGrothendieck

local notation "Jₛ" => ProEtale.analyticTopology Xₛ hₛ
local notation "Jₜ" => ProEtale.analyticTopology Xₜ hₜ
local notation "a₀" => affineGenericScalars c E
local notation "a₁" => affineGenericScalars c E'
local notation "M₁" => analyticPeriodModule c a₀ hₛ
local notation "M₂" => analyticPeriodModule c a₁ hₜ
local notation "AR" => (ULift (Ainf c) : Type 1)
local notation "L" => largeMod (Ainf c)
local notation "wc" => wittModuleChange c m hₛ hₜ a₀ a₁ (affineGenericScalars_natural c f)

/-- The geometric map of Čech complexes before derived completion. -/
@[expose] def wittCechChange (h : Carries c f F G s t) : PeriodCech.wittCech c F s ⟶ PeriodCech.wittCech c G t :=
  changeCech Jₛ Jₜ AR pc (analyticDiagram c f F G s t h) (M := M₁) (N := M₂) wc

theorem wittCechChange_apply (h : Carries c f F G s t) (k : ℕ) (x : (W₁).obj.obj (op (Z k).Z)) :
    ((wittCechChange c f F G s t h).f k).hom x = (analyticWittPower c f F G s t h k).hom x := by
  rw [wittCechChange, changeCech_f]
  exact congrArg (((W₂).obj.map (analyticPower c f F G s t h k).op).hom)
    (wittModuleChange_apply c m hₛ hₜ a₀ a₁ (affineGenericScalars_natural c f)
      (op (Z k).Z) x)

/-- The enlarged Kummer comparison is natural on the nose as a map of the
underived integral complexes of Witt modules over the period ring. -/
theorem toWittCech_change (h : Carries c f F G s t) (h₁ : PeriodCech.PreservesConstants c F s)
    (h₂ : PeriodCech.PreservesConstants c G t) :
    ((L).mapHomologicalComplex (.up ℕ)).map (chartCochains c f F G s t h) ≫
        PeriodCech.toWittCech c G t h₂ =
      PeriodCech.toWittCech c F s h₁ ≫ wittCechChange c f F G s t h := by
  refine HomologicalComplex.hom_ext _ _ fun k => ModuleCat.hom_ext (LinearMap.ext ?_)
  rintro ⟨x⟩
  change ((PeriodCech.toWittCech c G t h₂).f k).hom
      (ULift.up (((chartCochains c f F G s t h).f k).hom x)) =
    ((wittCechChange c f F G s t h).f k).hom (((PeriodCech.toWittCech c F s h₁).f k).hom (ULift.up x))
  erw [PeriodCech.toWittCech_apply, PeriodCech.toWittCech_apply, wittCechChange_apply]
  exact continuous_evaluation_change c f F G s t h k x

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
