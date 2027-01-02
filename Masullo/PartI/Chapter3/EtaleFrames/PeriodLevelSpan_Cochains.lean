module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelSpan_Power

/-!
# The two strict legs of the integral comparison

Paper: Complete I.3.5.3.1, pp. 102–103. The left leg is an equivalence on every nonempty level, including the singleton chosen by the book.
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

/-- The actual integral inverse image as a positive injection algebra. -/
@[expose] def domain : ChainAlgebra RW :=
  integral (R := RW) μ (evaluation c F s) (power_positive c F s)

/-- The divided target as a positive injection algebra. -/
@[expose] def codomain : ChainAlgebra RW :=
  eta (R := RW) μ (power_ready c F s)

/-- The left leg at the level of strict algebras. -/
@[expose] def toEnvelope : domain c F s ⟶ (Rel).obj (N) :=
  forget (R := RW) μ (evaluation c F s) (power_positive c F s)

/-- The right leg at the level of strict algebras. -/
@[expose] def toDivided : domain c F s ⟶ codomain c F s :=
  lift (R := RW) μ (evaluation c F s) (power_positive c F s) (power_ready c F s)

theorem toEnvelope_quasiIso (I : FintypeCat.{0}) (hI : Nonempty I) :
    QuasiIso ((toEnvelope c F s).app I) := power_incl_quasiIso c F s I hI

theorem recover :
    toDivided c F s ≫ etaInclusion (R := RW) μ (power_ready c F s) =
      toEnvelope c F s ≫ evaluation c F s := rfl

end Masullo.Complete.EInfinity.Levels
