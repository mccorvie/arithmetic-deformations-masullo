module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodBarSite_Models
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodBarSite_Detection

/-!
# Checking the algebra leg on continuous cochains

Paper: Complete I.3.5.3.1, pp. 102–103. The tested map now starts on actual q-crystalline cohomology and uses the functorial décalage in the universe of the analytic site.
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

private theorem test_through {C : Type*} [Category* C] {X Y Z T : C}
    (a : X ⟶ Y) (u : Y ⟶ Z) (v : Z ≅ T) (h : IsIso a) :
    IsIso (a ≫ u ≫ v.hom) ↔ IsIso u :=
  (isIso_comp_left_iff a _).trans (isIso_comp_right_iff u v.hom)

theorem powerLift_iff_continuous :
    QuasiIso (powerLift c F s).map ↔ IsIso (IntegralLift.toContinuousEta c F s) := by
  refine (powerLift_iff c F s).trans ?_
  refine (liftDetects (IntegralLift.kummer c F s)).symm.trans ?_
  exact (test_through (IntegralLift.toNormalized c F) _
    (IntegralLift.raisePair μ₀ (Yₙ)) (IntegralLift.toNormalized_isIso c F)).symm

end Masullo.Complete.EInfinity.BEDecalage.Residue
