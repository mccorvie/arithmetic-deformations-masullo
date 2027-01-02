module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralLift_Localized

/-!
# Normalization of the integral comparison to continuous décalage

Paper: Complete I.3.5.3.1, p. 102 and BS Theorem 17.2, p. 119. Removing décalage recovers the
specified direct restriction to Kummer cochains on the whole nerve.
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

open InvertMu GlobalComparison DirectComparison
local notation "loc" => invertMu (periodMu c)
local notation "η" => largeModuleLEta (Ainf c) (ULift.down (periodMu c))

theorem remove_continuous :
    (loc).map (toContinuousEta c F s) ≫
      (removeEta (periodMu c)).hom.app ((liftComplex W₀).obj CC) =
    (loc).map (directContinuous c F s) := by
  unfold toContinuousEta
  erw [direct_eq, (loc).map_comp, (loc).map_comp (toNormalized c F),
    Category.assoc, remove_lift (underlying_data c F s)]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.IntegralLift
