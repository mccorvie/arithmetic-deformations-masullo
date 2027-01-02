module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_Enlargement
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_Cochains

/-!
# The resulting pullbacks between very small charts

Paper: Complete I.3.5.3.1–2, pp. 102–104. The pullback on cochains
agrees with the original enlargement map for one chart and has
strictly commuting squares for all further enlargements.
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


variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
  [Fact ¬IsUnit (p.val : Completed c (coeff c G) (periodUnits c G t))]
  [Fact ¬IsUnit (p.val : Completed c (coeff c H) (periodUnits c H v))]

/-- The cochain map over the given smooth ring map. -/
def chartCochains (h : Carries c f F G s t) :
    continuousCochains c b U ⟶ continuousCochains c b' V :=
  (chartChange c f F G s t h).cochains

theorem chartCochains_eq (h : Carries c f F G s t) :
    chartCochains c f F G s t h = (chartChange c f F G s t h).cochains := by rfl

theorem chartCochains_id : chartCochains c (𝟙 E) F F s s (Carries.refl c F s) = 𝟙 _ := by
  rw [chartCochains, chartChange_id, Change.cochains_id]

theorem chartCochains_comp (h : Carries c f F G s t) (k : Carries c g G H t v) :
    chartCochains c f F G s t h ≫ chartCochains c g G H t v k =
      chartCochains c (f ≫ g) F H s v (Carries.trans c f g F G H s t v h k) := by
  rw [chartCochains, chartCochains, Change.cochains_comp, chartCochains, chartChange_comp]

variable (s' : Set.Ici (F.completedUnits (.period c))) (t' : Set.Ici (G.completedUnits (.period c)))
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s'))]
  [Fact ¬IsUnit (p.val : Completed c (coeff c G) (periodUnits c G t'))]

theorem chartCochains_inclusion (hs : s ≤ s') (P : WittFormulas c F) :
    chartCochains c (𝟙 E) F F s s' (Carries.inclusion c F s s' hs) =
      enlargeCochains c F P s s' hs := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext
    (LinearMap.ext fun x => ContinuousMap.ext fun u => ?_)
  refine (Change.cochains_apply
    (chartChange c (𝟙 E) F F s s' (Carries.inclusion c F s s' hs)) n x u).trans ?_
  refine Eq.trans ?_ (enlargeCochains_apply c F P s s' hs n x u).symm
  have h : (chartChange c (𝟙 E) F F s s' (Carries.inclusion c F s s' hs)).index =
      slots (s := s.val) (t := s'.val) hs := funext (chartChange_inclusion_index c F s s' hs)
  rw [Change.witt, chartChange_inclusion_completed, h, P.enlarge]

theorem chartCochains_square (hs : s ≤ s') (ht : t ≤ t')
    (h : Carries c f F G s t) (h' : Carries c f F G s' t')
    (P : WittFormulas c F) (P' : WittFormulas c G) :
    enlargeCochains c F P s s' hs ≫ chartCochains c f F G s' t' h' =
      chartCochains c f F G s t h ≫ enlargeCochains c G P' t t' ht := by
  rw [← chartCochains_inclusion, ← chartCochains_inclusion, chartCochains_comp, chartCochains_comp]
  congr 1

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
