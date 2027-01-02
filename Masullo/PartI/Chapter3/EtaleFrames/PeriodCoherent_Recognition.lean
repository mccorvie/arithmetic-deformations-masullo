module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodCoherent_Frame

/-!
# Recognition of the actual Kummer arrow

Paper: Complete I.3.5.3.1, pp. 102–103. After forgetting the algebra structure, the chosen frame edge recovers the original map with its normalization.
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
open SSet SSet.HomotopyCategory
open OperatorSingleton

/-- Forget the chosen frame edge and use the two specified underlying complexes. -/
@[expose] def underlyingPeriod :
    Q.obj (((Rel).obj (N)).level pt) ⟶ Q.obj ((codomain c F s).level pt) :=
  AlgebraRoof.readMap (R := RW) (A := (Rel).obj (N)) (B := codomain c F s)
    (homMk (periodEdge c F s))

theorem underlyingPeriod_eq :
    underlyingPeriod c F s = levelRoof c F s := by
  erw [underlyingPeriod, periodEdge_class c F s]
  exact AlgebraRoof.read_span (toEnvelope c F s) (toDivided c F s)
    (toEnvelope_quasiIso c F s pt ⟨0⟩)

/-- Forget the edge and pass to the integral bar presentations of the source and target. -/
@[expose] def periodRead :
    Q.obj (envelopeBE c F).X ⟶ Q.obj (etaObj μ (powerBE c F s).X) := by
  have := (isIso_Q_map_iff_quasiIso _ _).mpr (smallPath_quasiIso c F)
  exact inv (Q.map (smallPath c F)) ≫ underlyingPeriod c F s ≫ Q.map (dividedPath c F s)

theorem periodRead_eq :
    periodRead c F s = transport c F s := by
  rw [periodRead, underlyingPeriod_eq]
  rfl

theorem periodRead_kummer :
    readArrow (envelopePath c F) (periodRead c F s)
      ((etaComplex (R := W₀) μ₀).map (powerPath c F s)) (powerPath_eta_quasiIso c F s) =
        Q.map (IntegralLift.kummer c F s) := by
  rw [periodRead_eq]
  exact transport_kummer c F s

end Masullo.Complete.EInfinity.Levels
