module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralPower_Normalized
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralLift_Naturality
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralLift_Positive
public import Masullo.PartI.Chapter3.Periods.Analytic.ContinuousKoszulComparison_Tower

/-!
# The integral Kummer lift on complexes

Paper: Complete I.3.5.3.1, p. 102 and BS Theorem 17.2, p. 119. The lift is canonical as a chain
map and evaluates to the exact normalized comparison after multiplication by the termwise
powers.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralLift

open CategoryTheory Opposite Ideal KummerTorus EtaleKummerTower EnlargedKummer TauCeti
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)

open CategoryTheory.Limits Masullo.ADI.Scholze IntegralQPeriod
open PeriodChart Masullo.Foundations.ChartSite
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
local notation "ι" => towerScalars c b U

open scoped Simplicial
open NormalizedLimit
variable [d : SmallEnvelopes (.period c) E (framePolynomial (.period c) F)]
local notation "V" n:max => (d.env ⦋n⦌)
local notation "M" => levelModules (smallNerve Qb E P)
local notation "CC" => continuousCochains c b U
local notation "H" k:max => (Fin k → G)

attribute [local instance] HasDerivedCategory.standard

local notation "e" => ComplexShape.embeddingUpNat

/-- The normalized comparison before division, extended by zero. -/
@[expose] def underlying :
    (normComplex M).extend e ⟶ (CC).extend e :=
  HomologicalComplex.extendMap (inclusion M ≫ evaluationComplex c F s) e

theorem underlying_data : Data μ (underlying c F s) :=
  of_nonnegative (inclusion M ≫ evaluationComplex c F s)
    (fun i => (towerTerms_regular c b U i).2) (QInterval.evaluation_divisible c F s)

/-- The canonical normalized cochain map to décalage on the given Kummer tower. -/
@[expose] def kummer :
    (normComplex M).extend e ⟶ etaObj (R := W₀) μ ((CC).extend e) :=
  (underlying_data c F s).lift

theorem kummer_realizes : Realizes μ (kummer c F s) (underlying c F s) :=
  (underlying_data c F s).realizes

theorem kummer_unique (g : (normComplex M).extend e ⟶ etaObj (R := W₀) μ ((CC).extend e))
    (hg : Realizes μ g (underlying c F s)) : g = kummer c F s :=
  unique (underlying_data c F s).regular hg (kummer_realizes c F s)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralLift
