module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_WittPullback
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_TensorPoints
public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Actual

/-!
# Base change of the points in a tensor chart

Paper: Complete I.3.5.3.1–2, pp. 102–104. The adic pullback acts on every Kummer tensor by the
prescribed ring map on coordinates and the prescribed reindexing on edges.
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


local notation "Qₛ" k:max n:max => periodTensorChart c F s k n
local notation "Qₜ" k:max n:max => periodTensorChart c G t k n
local notation "Hₜ" k:max => (Fin k → gamma q t.val.card 𝒪[Cyclo.C c])

theorem actual_tensor (h : Carries c f F G s t) (k n : ℕ) (x : (aΓ).obj (op (Yₛ k n))) (g : Hₜ k) :
    tensorPoint c b' V n g ((Qₜ k n).sections (adicPlus.map (actMap c f F G s t h k n).op x)).val =
      (chartChange c f F G s t h).generic
        (tensorPoint c b U n ((project c (chartChange c f F G s t h).index) ∘ g) ((Qₛ k n).sections x).val) := by
  have eq := ProductCoordinates.sections_across (Qₛ k n) (Qₜ k n) (actMap c f F G s t h k n) x
  erw [eq]
  refine tensorPoint_across (chartChange c f F G s t h) k n _ ?_ _ _
  exact ProductCoordinates.across_leg (Qₛ k n) (Qₜ k n) (actMap c f F G s t h k n)
    φ ((chartChange c f F G s t h).atK n) (periodMap_across c f F G s t h n) (actMap_leg c f F G s t h k n)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
