module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodBarSite_Models
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaAffineIntegral_Envelopes

/-!
# The map to formal AΩ

Paper: Complete I.3.5.3.1, pp. 102–103. Compatibility of the span with the specified change of site and the recorded integral arrow on each nonempty chart.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage.Residue

open CategoryTheory Limits HomologicalComplex AlgebraicTopology
open Masullo.ADII.Scholze Masullo.Foundations
open PrismaticSite PrismaticSite.AOmega PrismaticSite.EnlargedKummer
open IntegralQPeriod PeriodChart Masullo.Foundations.ChartSite
open TauCeti TauCeti.Perfectoid BEPeriods
open scoped NormedField Valued nonZeroDivisors Simplicial

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [pp : PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

local notation "Qb" => QBase.period c
local notation "W" => Ainf c
local notation "RW" => CommRingCat.of (Ainf c)
local notation "P" => framePolynomial (QBase.period c) F
local notation "N" => smallNerve (QBase.period c) E (framePolynomial (QBase.period c) F)
local notation "M" => levelModules N
local notation "b" => EnlargedKummer.coeff c F
local notation "U" => periodUnits c F s
local notation "PC" => @IntegralQPeriod.coefficients p _ c pp E (tests c F s)
local notation "PM" => levelModules (@IntegralQPeriod.coefficients p _ c pp E (tests c F s))
local notation "CC" => continuousCochains c b U
local notation "μ" => BEPeriods.parameter c

variable [d : SmallEnvelopes (.period c) E (framePolynomial (.period c) F)]

open Masullo.Foundations.ChartSite.NormalizedLimit

local notation "W₀" => WittVector (p : ℕ) (PreTilt 𝒪[Cyclo.C c] (p : ℕ))
local notation "μ₀" => (WittVector.teichmuller (p : ℕ) (Cyclo.ε c) - 1)
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat W₀ : Type 1)
local notation "cmp" => IntegralQPeriod.comparison c F s

open Masullo.ADI.Scholze
local notation "e" => ComplexShape.embeddingUpNat
local notation "Xₙ" => HomologicalComplex.extend (NormalizedLimit.normComplex M) e
local notation "Yₙ" => HomologicalComplex.extend (CC) e

open DerivedCategory GlobalComparison
attribute [local instance] HasDerivedCategory.standard
local notation "η" => largeModuleLEta W₀ μ₀

open InvertMu DirectComparison
local notation "D" => smoothModel c E

/-- Postcompose the integral span with the two geometric arrows of
the comparison to formal AΩ. -/
@[expose] def formalRoof :
    (qSections Qb).obj E ⟶ formalSections c (D) :=
  continuousRoof c F s ≫ (η).map (periodCechToModel c F s) ≫
    proEtaleToFormalSections c (D)

theorem formalRoof_eq :
    formalRoof c F s = IntegralLift.toFormal c F s := by
  unfold formalRoof
  rw [continuousRoof_eq]
  rfl

theorem formalRoof_chartMap [Nontrivial ((qTarget (.period c)).obj E)] :
    formalRoof c F s = IntegralLift.chartMap c F :=
  (formalRoof_eq c F s).trans (IntegralLift.chartMap_envelopes c F s).symm

/-- Compatibility with the direct continuous comparison after inverting μ. -/
theorem formalRoof_normalized :
    (invertMu (periodMu c)).map (formalRoof c F s) ≫ (formalToProEtaleLocalized c E).hom =
      (invertMu (periodMu c)).map (directContinuous c F s ≫ periodCechToModel c F s) := by
  rw [formalRoof_eq]
  exact IntegralLift.normalized c F s

end Masullo.Complete.EInfinity.BEDecalage.Residue
