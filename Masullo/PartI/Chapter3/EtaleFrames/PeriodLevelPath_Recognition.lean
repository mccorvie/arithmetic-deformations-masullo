module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelPath_Period
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelPath_Descent
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodBarSite_Arrow

/-!
# Recognition of the named integral Kummer comparison

Paper: Complete I.3.5.3.1, pp. 102–103. The singleton span recovers the already normalized comparison on the prescribed complexes.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Levels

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

open BEDecalage.Residue Masullo.ADII.Higher

local notation "Rel" => RelativeAlgebra.functor (Ainf c)

open Masullo.ADI.Scholze DerivedCategory
attribute [local instance] HasDerivedCategory.standard
local notation "pt" => FintypeCat.of (Fin 1)

local notation "e" => ComplexShape.embeddingUpNat
local notation "Xₙ" => HomologicalComplex.extend (NormalizedLimit.normComplex M) e
local notation "Yₙ" => HomologicalComplex.extend (CC) e

/-- The positive span, compared to the original period complexes. -/
@[expose] def transport :
    Q.obj (envelopeBE c F).X ⟶ Q.obj (etaObj μ (powerBE c F s).X) := by
  have := (isIso_Q_map_iff_quasiIso _ _).mpr (smallPath_quasiIso c F)
  exact inv (Q.map (smallPath c F)) ≫ levelRoof c F s ≫ Q.map (dividedPath c F s)

theorem transport_eq : transport c F s = periodRoof c F s :=
  conjugate _ _ _ _ (smallPath_quasiIso c F) (levelRoof_square c F s)

theorem toDivided_iff :
    QuasiIso ((toDivided c F s).app pt) ↔ QuasiIso (powerLift c F s).map := by
  refine (roof_iso_iff _ _ (toEnvelope_quasiIso c F s pt ⟨0⟩)).symm.trans ?_
  exact (iso_iff_square _ _ _ _ (smallPath_quasiIso c F) (dividedPath_quasiIso c F s)
    (levelRoof_square c F s)).trans
      (roof_iso_iff _ _ (powerForget_quasiIso c F s))

theorem transport_kummer :
    readArrow (envelopePath c F) (transport c F s)
      ((etaComplex (R := W₀) μ₀).map (powerPath c F s)) (powerPath_eta_quasiIso c F s) =
        Q.map (IntegralLift.kummer c F s) := by
  rw [transport_eq]
  exact normalizedRoof_eq c F s

end Masullo.Complete.EInfinity.Levels
