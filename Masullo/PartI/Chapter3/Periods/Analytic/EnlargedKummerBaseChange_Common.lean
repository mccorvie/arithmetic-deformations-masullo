module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_Restriction
public import Masullo.PartI.Chapter3.Periods.Analytic.IntegralQSiteToPeriodNerve_Nonunit

/-!
# The common-enlargement formula for every smooth ring homomorphism

Paper: Complete I.3.5.3.1–2, pp. 102–104. As soon as the target model
is nonzero, all needed tests exist. The identity is for the two
canonical restrictions from the whole q-site, before décalage.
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


attribute [local instance] modelNonunit
local notation "W₀" => WittVector q (PreTilt O q)
local notation "J" => common c f F G s t
local notation "e" => carries_common c f F G s t
local notation "Cₛ" => Completed c b U

open NormalizedLimit

include f G t in
/-- The target alone ensures nondegeneracy of the source tower. -/
theorem nonunit_of_target [Nontrivial ((qTarget (.period c)).obj E')] :
    Fact ¬IsUnit (p.val : Cₛ) :=
  (chartChange c f F G s J e).source_nonunit

/-- The common list works without an image hypothesis on the map.
In particular there is no assumption of surjectivity, injectivity,
or any chosen map between the respective Witt trivializations. -/
theorem directContinuous_common [Nontrivial ((qTarget (.period c)).obj E')] :
    letI := nonunit_of_target c f F G s t
    directContinuous c F s ≫ (liftComplex W₀).map (chartCochains c f F G s J e) =
      (qSections Qb).map f ≫ directContinuous c G J := by
  letI := nonunit_of_target c f F G s t
  exact directContinuous_change c f F G s J e

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
