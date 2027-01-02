module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelPath_Kummer
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelSpan_Cochains

/-!
# The derived integral comparison using the positive algebras

Paper: Complete I.3.5.3.1, pp. 102–103. Compare at the actual envelope and the Witt coefficients on a framed chart.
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

/-- The singleton roof on the actual positive algebras. -/
@[expose] def levelRoof :
    Q.obj (((Rel).obj (N)).level pt) ⟶ Q.obj ((codomain c F s).level pt) :=
  roof ((toEnvelope c F s).app pt) ((toDivided c F s).app pt)
    (toEnvelope_quasiIso c F s pt ⟨0⟩)

/-- The path to the divided Witt bar complex. -/
@[expose] def dividedPath :
    (codomain c F s).level pt ⟶ etaObj μ (powerBE c F s).X :=
  targetPath (R := RW) μ (power_ready c F s)

theorem dividedPath_quasiIso : QuasiIso (dividedPath c F s) :=
  targetPath_quasiIso (R := RW) μ (power_ready c F s)

/-- The path to the envelope bar complex. -/
@[expose] def smallPath : ((Rel).obj (N)).level pt ⟶ (envelopeBE c F).X :=
  RealizationBE.singleton ((Rel).obj (N))

theorem smallPath_quasiIso : QuasiIso (smallPath c F) :=
  RealizationBE.singleton_quasiIso ((Rel).obj (N))

theorem levelRoof_square :
    Q.map (smallPath c F) ≫ periodRoof c F s =
      levelRoof c F s ≫ Q.map (dividedPath c F s) :=
  roof_bar (R := RW) μ (evaluation c F s) (power_positive c F s)
    (power_ready c F s) (powerBE_regular c F s) (relative_nonnegative (N) pt)
    (powerForget_quasiIso c F s) (toEnvelope_quasiIso c F s pt ⟨0⟩)

end Masullo.Complete.EInfinity.Levels
