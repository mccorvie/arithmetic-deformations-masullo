module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelSpan_Squares
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelSpan_Positive
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelEta_Weights
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodIntegral_Kummer

/-!
# Positive algebras on the actual period test

Paper: Complete I.3.5.3.1, pp. 102–103. Use the Witt coefficients of the chosen test ring and the small envelope.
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

/-- Evaluation on the actual test, as a map of positive commutative algebras. -/
@[expose] def evaluation :
    (Rel).obj (N) ⟶ (Rel).obj (PC) := (Rel).map (cmp)

theorem power_ready : Ready (R := RW) μ ((Rel).obj (PC)) :=
  relative_ready μ (PC) (power_regular c F s)

theorem power_positive : (source (R := RW) μ (evaluation c F s)).Positive :=
  relative_positive μ (cmp) (fun k _ => power_divisible c F s k)

theorem power_incl_quasiIso (I : FintypeCat.{0}) (hI : Nonempty I) :
    QuasiIso ((source (R := RW) μ (evaluation c F s)).incl I) :=
  relative_incl_quasiIso μ (cmp) (fun k _ => power_divisible c F s k) I hI

end Masullo.Complete.EInfinity.Levels
