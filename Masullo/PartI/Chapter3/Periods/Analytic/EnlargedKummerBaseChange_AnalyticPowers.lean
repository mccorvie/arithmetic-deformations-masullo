module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_AnalyticTower
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_ProChange
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalSpecializationAOmega_BaseChange
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Nerve

/-!
# The base change on the actual pro-étale diagrams

Paper: Complete I.3.5.3.1–2, pp. 102–104. Assemble the maps on analytic charts into a transformation on the
whole Čech nerve over the changed base.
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

local instance analyticLimits : HasFiniteLimits (AnalyticEtale Xₛ) :=
  AnalyticEtale.finiteLimits hₛ

local notation "Z" k:max => periodFibrePowers c F s k
local notation "Z'" k:max => periodFibrePowers c G t k
local notation "pc" => proChange m hₛ hₜ

/-- The map to the pullback of each pro-étale power. -/
@[expose] def analyticPower (h : Carries c f F G s t) (k : ℕ) :
    (Z' k).Z ⟶ (pc).obj (Z k).Z := by
  letI := AnalyticEtale.baseChange_preservesFiniteLimits m hₛ hₜ
  exact ObjectProperty.homMk
    (geometric bc (analyticTower c f F G s t h) (Z k) (Z' k))

theorem analyticPower_select (h : Carries c f F G s t) (k l : ℕ) (σ : Fin (k+1) → Fin (l+1)) :
    ((Z' k).select (Z' l) σ) ≫ analyticPower c f F G s t h k =
      analyticPower c f F G s t h l ≫ (pc).map ((Z k).select (Z l) σ) := by
  letI := AnalyticEtale.baseChange_preservesFiniteLimits m hₛ hₜ
  apply ObjectProperty.hom_ext
  exact geometric_select bc (analyticTower c f F G s t h) (Z k) (Z' k) (Z l) (Z' l) σ

/-- Pull back the entire diagram before applying any coefficient sheaf. -/
@[expose] def analyticDiagram (h : Carries c f F G s t) :
    TiltedCech.periodDiagram c F s ⋙ (pc).op ⟶ TiltedCech.periodDiagram c G t where
  app i := (analyticPower c f F G s t h i.len).op
  naturality i j g := by
    apply Quiver.Hom.unop_inj
    exact (analyticPower_select c f F G s t h i.len j.len g.toOrderHom).symm


end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
