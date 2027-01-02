module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralPower_Actions
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaInterval_Normalized
public import Masullo.PartI.Chapter3.Periods.Analytic.IntegralQSiteToPeriodNerve_Cochains

/-!
# Divisibility on actual Witt evaluations

Paper: Complete I.3.5.3.1, p. 102 and BS Theorem 17.2, p. 119. Each list of Kummer translations
gives an interval application. In degree m, the image of a normalized element belongs to the mth
power of μ.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.QInterval

open CategoryTheory Opposite Ideal KummerTorus EtaleKummerTower EnlargedKummer TauCeti
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)

open IntegralQPeriod PeriodChart Masullo.Foundations.ChartSite
variable [PeriodPair c] {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

local notation "b" => EnlargedKummer.coeff c F
local notation "U" => periodUnits c F s
local notation "B" => Completed c b U
local notation "Qb" => QBase.period c
local notation "G" => gamma q s.val.card 𝒪[Cyclo.C c]
local notation "W" => WittVector q (PreTilt B q)
local notation "P" => framePolynomial (QBase.period c) F
local notation "D" => normalizedPoint c F s
local notation "ι" => towerScalars c b U

theorem witt_param : param (D).obj = ι μ := by
  change periodMap q (modelScalars c F s) (WittVector.teichmuller q c.ε) - 1 = ι μ
  rw [modelScalars_eq, towerScalars_eq, map_sub, map_one]

theorem witt_regular : IsRegular (param (D).obj) := by
  rw [witt_param]
  exact isRegular_iff_mem_nonZeroDivisors.mpr (towerMu_regular c b U)

variable [d : SmallEnvelopes (.period c) E (framePolynomial (.period c) F)]
  {n : ℕ}
local notation "V" => d.env (SimplexCategory.mk (n+1))

theorem witt_power {x : (V).test.obj.U.right.obj.carrier}
    (hx : normalized x) (g : Fin (n+2) → G) :
    ι μ ^ (n+1) ∣ (smallWitt c F s V g).hom.map.right.hom.toRingHom x := by
  let l : QLifts Qb E P (SimplexCategory.mk (n+1)) D :=
    (laurentLifts c F s (m := SimplexCategory.mk (n+1)) g).forget
      (completedPresentation Qb F s) (SimplexCategory.mk (n+1))
  have ha : ∀ i : Fin (n+1), adjacent l i := by
    intro i j
    rw [witt_param]
    exact action_congruent c b U (g i.succ) (g i.castSucc) (integralSlot Qb F s j)
  have hf : represents l (smallWitt c F s V g) := fun i j => smallWitt_X c F s V g i j
  rw [← witt_param c F s]
  exact power hx (witt_regular c F s) l ha (smallWitt c F s V g) hf

end Masullo.Foundations.PrismaticSite.AOmega.QInterval
