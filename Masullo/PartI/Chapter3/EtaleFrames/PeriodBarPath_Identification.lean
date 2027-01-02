module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodBarPath_Kummer
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodBarPath_Roof

/-!
# The arrow of the integral Kummer span

Paper: Complete I.3.5.3.1, pp. 102–103. The cochain comparison criterion is exactly the criterion for inverting the second leg of the strict algebra span.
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

open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

/-- Actual strict algebra span after forgetting to the derived category. -/
@[expose] def periodRoof :
    Q.obj (envelopeBE c F).X ⟶ Q.obj (etaObj μ (powerBE c F s).X) :=
  roof (powerForget c F s).map (powerLift c F s).map (powerForget_quasiIso c F s)

theorem powerPath_eta_quasiIso :
    QuasiIso ((etaComplex (R := W₀) μ₀).map (powerPath c F s)) :=
  eta_quasiIso μ₀ (powerPath c F s) (powerPath_quasiIso c F s)

theorem periodRoof_kummer :
    Q.map (envelopePath c F) ≫ periodRoof c F s =
      Q.map (IntegralLift.kummer c F s) ≫
        Q.map ((etaComplex (R := W₀) μ₀).map (powerPath c F s)) :=
  roof_commutes _ _ (powerForget_quasiIso c F s) _ _ _ (kummer_triangle c F s)

theorem powerLift_iff :
    QuasiIso (powerLift c F s).map ↔ QuasiIso (IntegralLift.kummer c F s) :=
  roof_iff _ _ (powerForget_quasiIso c F s) _ _ _ (kummer_triangle c F s)
    (envelopePath_quasiIso c F) (powerPath_eta_quasiIso c F s)

end Masullo.Complete.EInfinity.BEDecalage.Residue
