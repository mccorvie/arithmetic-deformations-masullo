module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_FiniteCharts
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_Charts
public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Kummer

/-!
# Realizing the change of finite Kummer towers

Paper: Complete I.3.5.3.1–2, pp. 102–104. The morphisms on the generic
fibre rings define maps of the analytic étale towers over the two
chosen smooth models.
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

open affineGeneric

theorem periodMap_across (h : Carries c f F G s t) (n : ℕ) :
    ((chartChange c f F G s t h).atK n).comp (ProEtale.periodMap c F s n) =
      (ProEtale.periodMap c G t n).comp (φ).toRingHom := by
  apply generic_ext q
  intro x
  apply ProEtale.intoK_injective c b' V n
  have e : formalChange c f F G ((EnlargedKummer.formalEquiv c F).symm x) =
      (EnlargedKummer.formalEquiv c G).symm (modelMap c f x) := by
    apply (EnlargedKummer.formalEquiv c G).injective
    rw [formalChange_apply, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    rfl
  erw [RingHom.comp_apply, ← Change.generic_intoK, periodMap_model, Change.generic_base,
    chartChange_over, e, RingHom.comp_apply]
  exact (congrArg (EnlargedKummer.intoK c b' V n)
    (congrArg (ProEtale.periodMap c G t n) (affineMap_apply c f x))).trans
      (periodMap_model c G t n (modelMap c f x)) |>.symm

/-- Change of the tower in the actual small analytic étale category. -/
@[expose] def analyticTower (h : Carries c f F G s t) :
    periodTower c G t ⟶ periodTower c F s ⋙ bc where
  app i := FiniteModel.acrossArrow (Mₛ i.unop) (Mₜ i.unop) φ ((chartChange c f F G s t h).atK i.unop) hₜ
    (periodMap_across c f F G s t h i.unop)
  naturality i j w :=
    FiniteModel.acrossArrow_square (Mₛ j.unop) (Mₜ j.unop) φ ((chartChange c f F G s t h).atK j.unop)
      hₜ (Mₛ i.unop) (Mₜ i.unop) ((chartChange c f F G s t h).atK i.unop)
      (transitionK c b U j.unop i.unop (leOfHom w.unop))
      (transitionK c b' V j.unop i.unop (leOfHom w.unop))
      (periodMap_across c f F G s t h _) (periodMap_across c f F G s t h _)
      (periodMap_transition c F s _) (periodMap_transition c G t _)
      (RingHom.ext fun x => ((chartChange c f F G s t h).atK_transition (leOfHom w.unop) x).symm)

theorem analyticTower_proj (h : Carries c f F G s t) (n : ℕ) :
    (AnalyticEtale.toAdic Xₜ).map ((analyticTower c f F G s t h).app (op n)) ≫
        AnalyticEtale.proj m hₜ (Mₛ n).obj =
      FiniteModel.across (Mₛ n) (Mₜ n) φ ((chartChange c f F G s t h).atK n) (periodMap_across c f F G s t h n) :=
  FiniteModel.acrossArrow_proj _ _ _ _ _ _

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
